import Tls.Client
import Tls.Server
import Tls.PeerTrust.Signature
import HaclStar.Hex

open Tls TLS13.X509

private def check (value : Bool) (label : String) : IO Unit :=
  unless value do throw (IO.userError label)

@[nospecialize] private def result [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def need (value : Option α) : IO α :=
  match value with
  | some value => pure value
  | none => throw (IO.userError "missing RSA test value")

private def bytes (size : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate size value⟩

private def fixed (size value : Nat) : IO ByteArray := result (RSA.i2osp value size)

private def unsigned (value : ByteArray) : ByteArray :=
  if value[0]? == some 0 then value.extract 1 value.size else value

/-- This fixture reader uses only generic PEM/DER framing, never the application's
private-key parser. The committed key fields are used directly, without repair. -/
private def readKey (directory : System.FilePath) (name : String) : IO HaclStar.RSA.Key := do
  let blocks ← result (PEM.decode (← IO.FS.readFile (directory/(name++"-pkcs1.key"))))
  let block ← need blocks[0]?
  check (block.label == "RSA PRIVATE KEY") "fixture must be PKCS1"
  let outer ← result (DER.decode block.der)
  let fields ← result (DER.decodeAll outer.contents)
  check (fields.size ≥ 9) "fixture key field count"
  let field (i : Nat) : IO ByteArray := do
    let item ← need fields[i]?
    check (item.tag == DER.Tag.integer) "fixture key integer"
    return unsigned item.contents
  let version ← field 0
  let n ← field 1
  let e ← field 2
  let d ← field 3
  let crt ← if RSA.os2ip version == 0 then do
      let p ← field 4
      let q ← field 5
      let dp ← field 6
      let dq ← field 7
      let qInv ← field 8
      pure (some ({ p, q, dp, dq, qInv } : HaclStar.RSA.CRT))
    else pure none
  return { n, e, d, crt }

private def publicKey (key : HaclStar.RSA.Key) : RSAPublicKey :=
  { modulus := RSA.os2ip key.n, exponent := RSA.os2ip key.e }

private def schemes : List Signing.Scheme := [.rsaPssRsaeSha256, .rsaPssRsaeSha384, .rsaPssRsaeSha512]

private def entropy (key : HaclStar.RSA.Key) (salt : UInt8 := 0x5a) : IO Signing.Entropy := do
  return { nonce := some (bytes 64 salt), blind := some (← fixed key.n.size 2) }

private def rawCases (key : HaclStar.RSA.Key) : IO Unit := do
  let input ← fixed key.n.size 42
  let blind ← fixed key.n.size 2
  let actual ← need (HaclStar.RSA.privateOp key input blind)
  check (actual.size == key.n.size && RSA.modPow (RSA.os2ip actual) (RSA.os2ip key.e)
    (RSA.os2ip key.n) == 42) "raw RSA public equation/width"
  let alternative ← need (HaclStar.RSA.privateOp key input (← fixed key.n.size 3))
  check (alternative == actual) "blinding changed RSA result"
  let raw ← need (HaclStar.RSA.privateOp { key with crt := none } input blind)
  check (raw == actual) "CRT and stored-exponent operation disagree"
  for bad in [bytes key.n.size 0, ← fixed key.n.size 1, key.n,
      blind.extract 0 (blind.size-1), blind.push 0] do
    check ((HaclStar.RSA.privateOp key input bad).isNone) "invalid blind admitted"
  for bad in [key.n, input.extract 0 (input.size-1), input.push 0] do
    check ((HaclStar.RSA.privateOp key bad blind).isNone) "invalid representative admitted"
  check ((HaclStar.RSA.privateOp { key with n := bytes 1026 1 } input blind).isNone)
    "native modulus bound bypassed"
  let wrongD ← fixed key.n.size (RSA.os2ip key.n-2)
  if let some crt := key.crt then
    let retained ← need (HaclStar.RSA.privateOp { key with d := wrongD } input blind)
    check (retained == actual) "CRT path used stored d"
    for bad in [{ crt with dp := ⟨#[1]⟩ }, { crt with dq := ⟨#[1]⟩ },
        { crt with qInv := ⟨#[1]⟩ }] do
      check ((HaclStar.RSA.privateOp { key with crt := some bad } input blind).isNone)
        "faulty CRT rescued with stored d"
  check ((HaclStar.RSA.privateOp { key with d := wrongD, crt := none } input blind).isNone)
    "bad raw private exponent published unchecked"

private def verifyPSS (key : RSAPublicKey) (allowWeakRSA : Bool) (scheme : Signing.Scheme)
    (message signature : ByteArray) : Bool :=
  if allowWeakRSA then
    scheme.rsaHash?.any fun hash =>
      RSA.verifyPeerPSS key hash (hash.digest message) signature (allowWeakRSA := true)
  else Signature.verify scheme.signatureScheme (.rsa key) message signature

private def signingCases (key : HaclStar.RSA.Key) (allowWeakRSA : Bool := false) : IO Unit := do
  for scheme in schemes do
    let hash ← need scheme.rsaHash?
    if (Signing.Key.rsa key).supports scheme then
      let message := "TLS RSA sign-path test content".toUTF8
      let supplied ← entropy key
      let signature ← result (Signing.sign (.rsa key) scheme message supplied allowWeakRSA)
      let verify := verifyPSS (publicKey key) allowWeakRSA scheme
      check (verify message signature) "RSA-PSS signed content did not verify"
      check (!verify (message.push 1) signature) "RSA-PSS changed message verified"
      check (!verify message (signature.set! 0 (signature[0]! ^^^ 1))) "RSA-PSS changed signature verified"
      if allowWeakRSA then
        check (!(Signing.signRaw (.rsa key) scheme message supplied).isOk &&
          !(Signing.sign (.rsa key) scheme message supplied).isOk) "weak RSA signed by default"
        check (!Signature.verify scheme.signatureScheme (.rsa (publicKey key)) message signature &&
          !RSA.verifyPeerPSS (publicKey key) hash (hash.digest message) signature)
          "weak RSA-PSS verified by default"
        let receive := fun weak => PeerCertificate.verifyPrepared (.rsaPSS hash) (.rsa (publicKey key))
          (hash.digest message) signature (allowWeakRSA := weak)
        check (!receive false && receive true) "weak peer CertificateVerify policy"
      let different ← result (Signing.sign (.rsa key) scheme message (← entropy key 0x6b) allowWeakRSA)
      check (different != signature) "RSA-PSS salt did not affect signature"
      let encoded ← result (RSA.encodePSS hash (hash.digest message) (bytes hash.length 0x5a)
        (Signing.rsaBits key-1))
      check (RSA.modPow (RSA.os2ip signature) (RSA.os2ip key.e) (RSA.os2ip key.n) == RSA.os2ip encoded)
        "RSA-PSS signature did not retain encoded message"
      for invalid in [({ blind := supplied.blind } : Signing.Entropy),
          { supplied with nonce := some (bytes 63 1) },
          { supplied with nonce := some (bytes 65 1) }, { supplied with blind := none }] do
        check (!(Signing.sign (.rsa key) scheme message invalid allowWeakRSA).isOk)
          "missing/wrong entropy accepted"

/-- These signatures were produced by pinned OpenSSL, independently of both
our PSS encoder and our native raw private operation. -/
private def independentCases (directory : System.FilePath) (key : HaclStar.RSA.Key)
    (fixtureName : String := "rsa2048") (allowWeakRSA : Bool := false) : IO Unit := do
  let message ← IO.FS.readBinFile (directory/"rsa-pss-message.bin")
  let verify := verifyPSS (publicKey key) allowWeakRSA
  for (name,scheme) in [("sha256",(Signature.CertificateVerifyScheme.rsaPssRsaeSha256)),
      ("sha384",.rsaPssRsaeSha384),("sha512",.rsaPssRsaeSha512)] do
    if !(Signing.Key.rsa key).supports scheme then continue
    let signature ← IO.FS.readBinFile (directory/s!"{fixtureName}-pss-{name}.sig")
    check (verify scheme message signature) s!"independent OpenSSL {name} vector rejected"
    for bad in [signature.extract 0 (signature.size-1), signature.push 0,
        signature.set! (signature.size-1) (signature[signature.size-1]! ^^^ 1)] do
      check (!verify scheme message bad) s!"independent {name} malformed signature accepted"
    for other in schemes do
      if other != scheme then
        check (!verify other message signature) "RSA-PSS accepted a different hash"
    let hash ← need scheme.rsaHash?
    let representative := RSA.modPow (RSA.os2ip signature) (RSA.os2ip key.e) (RSA.os2ip key.n)
    let encoded ← fixed (Signing.pssEncodedBytes (Signing.rsaBits key)) representative
    for saltLength in [hash.length-1,hash.length+1] do
      let wrongSalt : Signature.Scheme := match hash with
        | .sha256 => .rsaPSSSha256 saltLength
        | .sha384 => .rsaPSSSha384 saltLength
        | .sha512 => .rsaPSSSha512 saltLength
      check (!RSA.emsaPSS hash (hash.digest message) encoded (Signing.rsaBits key - 1) saltLength &&
        !Signature.verify wrongSalt (.rsa (publicKey key)) message signature)
        "RSA-PSS accepted a different salt length"

/-- Loading compares the modulus only, as Go does. That admission rule must
not be confused with successful peer verification under the leaf exponent. -/
private def modulusCompatibility (directory : System.FilePath)
    (key : HaclStar.RSA.Key) (certificate : ByteArray) : IO Unit := do
  let leaf ← result (Certificate.decode certificate)
  let spki := leaf.tbsCertificate.subjectPublicKeyInfo
  let ordinary := publicKey key
  check ((Signing.Key.rsa key).compatible spki) "fixture RSA key/certificate incompatible"
  check (ordinary.exponent != 3) "wrong-exponent fixture must differ"
  let wrongExponent := { ordinary with exponent := 3 }
  let sameModulus := { spki with key := .rsa wrongExponent }
  check ((Signing.Key.rsa key).compatible sameModulus)
    "RSA compatibility unexpectedly compared leaf exponent"
  let wrongModulus := { spki with key := .rsa { ordinary with modulus := ordinary.modulus+2 } }
  check (!(Signing.Key.rsa key).compatible wrongModulus) "RSA compatibility ignored leaf modulus"
  let message ← IO.FS.readBinFile (directory/"rsa-pss-message.bin")
  let signature ← IO.FS.readBinFile (directory/"rsa2048-pss-sha256.sig")
  check (Signature.verify (.rsaPSSSha256 32) (.rsa ordinary) message signature)
    "independent signature must verify with matching exponent"
  check (!Signature.verify (.rsaPSSSha256 32) (.rsa wrongExponent) message signature)
    "modulus-only admission bypassed actual signature verification"

private def legacyCertificateCase (der : ByteArray) : IO Unit := do
  let certificate ← result (Certificate.decodePeer der)
  let .rsa key := certificate.tbsCertificate.subjectPublicKeyInfo.key
    | throw (IO.userError "expected RSA certificate")
  let message := certificate.tbsCertificate.encoded
  let signature := certificate.signature
  let digest := HaclStar.sha256 message
  check (key.modulus.log2 + 1 == 1024 && !RSA.verify key .pkcs1v15Sha256 message signature &&
    !RSA.verifyPeerPKCS1 key .sha256 digest signature &&
    !(PeerTrust.Signature.verify certificate certificate).isOk)
    "1024-bit PKCS#1 signature accepted by default"
  check (RSA.verifyPeerPKCS1 key .sha256 digest signature (allowWeakRSA := true) &&
    (PeerTrust.Signature.verify certificate certificate (allowWeakRSA := true)).isOk)
    "legacy 1024-bit PKCS#1 fixture rejected with explicit opt-in"

private def capacityCases : IO Unit := do
  check (Signing.pssEncodedBytes 0 == 0) "invalid zero-size RSA modulus"
  for scheme in schemes do
    let hash ← need scheme.rsaHash?
    let required := hash.length * 2 + 2
    let digest := bytes hash.length 0x5a
    -- With one bit beyond an octet boundary the top bit is reserved for PSS.
    -- With two bits the extra octet becomes usable.
    for extra in [1,2,8] do
      let bits := (required - 1) * 8 + extra
      let n ← fixed required (2^(bits-1) + 1)
      let key := Signing.Key.rsa {n, e := ⟨#[3]⟩, d := ⟨#[1]⟩}
      let fits := extra != 1
      check (key.supports scheme == fits && Signing.smallRSA key scheme == !fits &&
        (RSA.encodePSS hash digest digest (bits - 1)).isOk == fits)
        s!"inconsistent PSS capacity at {bits} bits for hash width {hash.length}"

private def serverConfig (certificate : ByteArray) (key : HaclStar.RSA.Key)
    (suite : CipherSuite) : IO Server.Config := do
  let supplied ← entropy key
  return {
    serverRandom := bytes 32 0x33
    x25519Private := bytes 32 0x44
    certificateChain := #[certificate]
    signingKey := .rsa key
    signingEntropy := supplied
    cipherSuites := [suite] }

/-- Issue a request-only ticket with a legacy RSA leaf and offer its valid
binder again after changing only the server's RSA policy. -/
private def legacyTicketCase (config : Server.Config) (der : ByteArray) : IO Unit := do
  let suite := CipherSuite.chacha20Poly1305Sha256
  let leaf ← result (Certificate.decodePeer der)
  let now := (leaf.tbsCertificate.validity.notBefore.unixSeconds + 1) * 1000000000
  let label := "legacy ticket".toUTF8
  let provider : SessionTicket.Config := {
    timeNanoseconds := now, ageAdd := bytes 4 0
    «seal» := fun session => if session.peerCertificates == #[der] then some label else none
    «open» := fun _ => none }
  let issuer := Server.start {config with
    requestClientCertificate := true, allowWeakRSA := true
    ticketConfig := some provider}
  let tickets ← need (Server.ticketStateWithIdentity issuer {certificates := #[der]}).ticketConfig
  let master := bytes 32 0x61
  let transcript := "legacy handshake".toUTF8
  let finished := bytes 32 0x62
  let issued ← need (SessionTicket.issue tickets suite master transcript finished)
  let ticket ← result (Handshake.parseNewSessionTicket issued)
  let session ← need (SessionTicket.issueSession tickets suite master transcript finished)
  let saved := {session with peerCertificates := #[der]}
  let restored := {tickets with «open» := fun value => if value == label then some saved else none}
  let truncated := "resumption ClientHello".toUTF8
  let offer : SessionTicket.Offer := {
    modes := ByteArray.mk #[1], truncated
    identities := #[{label := ticket.ticket, obfuscatedAge := 0}]
    binders := #[SessionTicket.binder suite.hash saved.secret truncated] }
  for allowWeakRSA in [false, true] do
    let state := Server.start {config with
      requestClientCertificate := true, allowWeakRSA
      ticketConfig := some restored}
    let current := Server.requestedTicketConfig state.requestClientCertificate (← need state.ticketConfig)
    let .ok selected := SessionTicket.select current suite offer .empty
      | throw (IO.userError "valid legacy ticket binder rejected")
    check (selected.map (·.session) == if allowWeakRSA then some saved else none)
      "1024-bit client ticket restoration ignored current RSA policy"

private def legacyHandshakeCase (directory : System.FilePath) : IO Unit := do
  let chain ← result (PEM.decodeCertificates (← IO.FS.readFile (directory/"rsa1024.crt")))
  let certificate ← need chain[0]?
  legacyCertificateCase certificate
  let config ← serverConfig certificate (← readKey directory "rsa1024") .chacha20Poly1305Sha256
  legacyTicketCase config certificate
  let initial ← result (Client.start {
    clientRandom := bytes 32 0x11, x25519Private := bytes 32 0x22 })
  match Server.feed (Server.start config) initial.wireBytes with
  | .error .signingFailed => pure ()
  | _ => throw (IO.userError "expected a default 1024-bit RSA server signing failure")
  let flight ← result (Server.feed (Server.start {config with allowWeakRSA := true}) initial.wireBytes)
  match Client.feed initial.state flight.wireBytes with
  | .error .certificateVerifyFailed => pure ()
  | _ => throw (IO.userError "client did not reject a 1024-bit server CertificateVerify")

/-- Reorder only the existing three RSA-PSS offers; preserve the encoded length
and update the test client's exact transcript before any server bytes arrive. -/
private def offerFirst (initial : Client.Output) (scheme : Signing.Scheme) : IO Client.Output := do
  let (_,records) ← result (({} : Record.Decoder).feed initial.wireBytes)
  check (records.size == 1 && schemes.contains scheme) "RSA offer fixture shape"
  let record ← need records[0]?
  let pattern := HaclStar.Hex.decode! "080408050806"
  let order := (scheme :: schemes.filter (· != scheme)).foldl
    (fun bytes next => Handshake.appendUInt16 bytes next.code) ByteArray.empty
  let mut body := record.fragment
  let mut count := 0
  for i in [:body.size] do
    if body.extract i (i+pattern.size) == pattern then
      body := body.extract 0 i ++ order ++ body.extract (i+pattern.size) body.size
      count := count+1
  check (count == 1) "ClientHello test signature offer location"
  let wire ← result (Record.encodePlaintext .handshake body)
  return { initial with state := { initial.state with transcript := body }, wireBytes := wire }

private def tamperedCertificateVerify (initial : Client.Output) (flight : Server.Output)
    (scheme : Signing.Scheme) : IO Unit := do
  let (_,records) ← result (({} : Record.Decoder).feed flight.wireBytes)
  let first ← need records[0]?
  let header ← result (Record.encodePlaintext .handshake first.fragment)
  let client ← result (Client.feed initial.state header)
  let keys ← need client.state.readKeys?
  let encrypted ← need (records.find? fun record => record.contentType == .applicationData)
  let (_,clear) ← result (Record.«open» keys encrypted)
  let mut rest := clear.fragment
  let mut replaced := ByteArray.empty
  let mut found := false
  for _ in [:8] do
    if rest.isEmpty then break
    let (message,tail) ← result (Handshake.decodeOne rest)
    rest := tail
    if message.msgType == Handshake.certificateVerifyType then
      let verify ← result (Handshake.parseCertificateVerify message)
      check (verify.algorithm == scheme.code) "wire CertificateVerify selected different scheme"
      let bad := verify.signature.set! 0 (verify.signature[0]! ^^^ 1)
      replaced := replaced ++ (← result (Handshake.encodeCertificateVerify verify.algorithm bad)).encoded
      found := true
    else replaced := replaced ++ message.encoded
  check (found && rest.isEmpty) "CertificateVerify not found"
  let (_,wire) ← result (Record.«seal» keys .handshake replaced)
  match Client.feed client.state wire with
  | .error .certificateVerifyFailed => pure ()
  | _ => throw (IO.userError "authenticated malformed RSA CertificateVerify accepted")

private def handshakeCase (certificate : ByteArray) (key : HaclStar.RSA.Key)
    (suite : CipherSuite) (scheme : Signing.Scheme) : IO Unit := do
  let initial ← result (Client.start {
    clientRandom := bytes 32 0x11, x25519Private := bytes 32 0x22, cipherSuites := #[suite] })
  let initial ← offerFirst initial scheme
  let flight ← result (Server.feed (Server.start (← serverConfig certificate key suite)) initial.wireBytes)
  check (flight.state.signatureSchemeSelected == some scheme && flight.state.signingKey.isNone &&
    flight.state.signingEntropy.nonce.isNone && flight.state.signingEntropy.blind.isNone)
    "successful RSA flight retained private signing material or changed scheme"
  tamperedCertificateVerify initial flight scheme
  let finished ← result (Client.feed initial.state flight.wireBytes)
  let connected ← result (Server.feed flight.state finished.wireBytes)
  check (connected.state.connected && finished.state.connected) "RSA handshake incomplete"
  let sent ← result (Client.sealApplication finished.state "RSA request".toUTF8)
  let read ← result (Server.feed connected.state sent.wireBytes)
  check (read.plaintext == "RSA request".toUTF8) "RSA application request changed"
  let reply ← result (Server.sealApplication read.state "RSA response".toUTF8)
  let received ← result (Client.feed sent.state reply.wireBytes)
  check (received.plaintext == "RSA response".toUTF8) "RSA application response changed"
  let old ← need received.state.writeKeys?
  let update ← result (Handshake.encodeKeyUpdate .updateRequested)
  let (advanced,wire) ← result (Record.«seal» old .handshake update.encoded)
  let next ← result advanced.update
  let updatedServer ← result (Server.feed reply.state wire)
  let updatedClient ← result (Client.feed { received.state with writeKeys? := some next }
    updatedServer.wireBytes)
  let final ← result (Client.sealApplication updatedClient.state "updated RSA".toUTF8)
  let delivered ← result (Server.feed updatedServer.state final.wireBytes)
  check (delivered.plaintext == "updated RSA".toUTF8 && delivered.state.signingKey.isNone &&
    delivered.state.signingEntropy.blind.isNone) "RSA KeyUpdate failed or restored signing secret"

def main (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "RSA fixture certificate path required")
  let directory := (System.FilePath.mk path).parent.getD "."
  let key ← readKey directory "rsa2048"
  rawCases key
  signingCases key
  independentCases directory key
  let chain ← result (PEM.decodeCertificates (← IO.FS.readFile (directory/"rsa2048.crt")))
  let certificate ← need chain[0]?
  modulusCompatibility directory key certificate
  for suite in CipherSuite.all do
    for scheme in schemes do handshakeCase certificate key suite scheme
  let multiprime ← readKey directory "rsa-multiprime"
  rawCases multiprime
  signingCases multiprime
  legacyHandshakeCase directory
  capacityCases
  for name in ["rsa1024","rsa1025"] do
    let key ← readKey directory name
    rawCases key
    signingCases key (allowWeakRSA := true)
    if name == "rsa1025" then independentCases directory key name (allowWeakRSA := true)
  for (name,fits) in [("rsa512",false),("rsa521",false),("rsa528",true)] do
    let key ← readKey directory name
    check (((Signing.Key.rsa key).supports .rsaPssRsaeSha256) == fits)
      "RSA-PSS selection byte-bound differs"
    let signed := Signing.sign (.rsa key) .rsaPssRsaeSha256 "weak test".toUTF8 (← entropy key)
      (allowWeakRSA := true)
    check (signed.isOk == fits) "RSA-PSS non-byte modulus encoding boundary"
    check (!(Signing.sign (.rsa key) .rsaPssRsaeSha256 "weak test".toUTF8 (← entropy key)).isOk)
      "weak RSA accepted without explicit policy"
  IO.println "RSA: independent PSS vectors, raw CRT/fault/blinding bounds, raw-D multiprime, non-byte moduli, all nine handshakes, authenticated signature tampering and KeyUpdate passed"
