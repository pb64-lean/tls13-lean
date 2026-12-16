module

import all Tls.Signing
import Tls.Client
import Tls.Server
import HaclStar.Hex

open Tls

private def check (value : Bool) (label : String) : IO Unit :=
  unless value do throw (IO.userError label)

@[nospecialize] private def result [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def bytes (size : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate size value⟩

private def scalar (value : UInt8) : ByteArray := (bytes 31 0).push value

private def need (value : Option α) : IO α :=
  match value with
  | some value => pure value
  | none => throw (IO.userError "missing test value")

/-- Start directly at RFC 6979 step h so we can force s = 0 for the first
candidate. With d = 1, z = q - r cancels r*d. Both hashes here produce a
full-width candidate in one block. Compute the retry independently. -/
private def zeroSRetry : IO Unit := do
  for curve in [HaclStar.ECDSA.Curve.p256, .p384] do
    let hmac := if curve == .p256 then HaclStar.hmacSha256 else HaclStar.hmacSha384
    let width := curve.scalarBytes
    let key := (bytes (width - 1) 0).push 1
    let k := bytes width 0
    let first := hmac k (bytes width 1)
    let point ← need (HaclStar.ECDSA.publicKey curve first)
    let r := TLS13.X509.RSA.os2ip (point.extract 1 (width + 1)) % curve.order
    let digest ← result (TLS13.X509.RSA.i2osp (curve.order - r) width)
    let sign := if curve == .p256 then HaclStar.ECDSA.signHandshakeDigest curve key digest
      else HaclStar.ECDSA.signDigest curve key digest
    check (r != 0 && (sign first).isNone) "expected a zero-s signature"
    let nextK := hmac k (first.push 0)
    let nextV := hmac nextK first
    let second := hmac nextK nextV
    let signed ← need (Signing.rfc6979Loop curve key digest k (bytes width 1))
    check (signed.nonce == second && sign second == some signed.raw)
      s!"{curve.name} failed to advance K and V after a zero-s signature"

private def derCases : IO Unit := do
  let small ← result (Signing.encodeP256Signature (scalar 1 ++ scalar 128))
  check (small == HaclStar.Hex.decode! "300702010102020080") "minimal DER scalar/sign padding"
  let high := (bytes 32 0).set! 0 0x80
  let large ← result (Signing.encodeP256Signature (high ++ high))
  check (large.size == 72) "largest DER signature width"
  check (large.extract 0 5 == HaclStar.Hex.decode! "3046022100") "positive high-bit INTEGER"
  let (r, s) ← result (TLS13.X509.Signature.parseECDSAP256Signature large)
  check (r == high && s == high) "DER roundtrip changed scalar"
  let order := HaclStar.Hex.decode! "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551"
  for invalid in [bytes 64 0, order ++ scalar 1, scalar 1 ++ order, bytes 63 1, bytes 65 1] do
    check (!(Signing.encodeP256Signature invalid).isOk) "invalid native signature admitted"
  let publicKey ← need (HaclStar.P256.publicKey (scalar 1))
  for nonce in [some .empty, some (bytes 31 1), some (bytes 32 0), some order] do
    check (!(Signing.sign (.p256 (scalar 1)) .ecdsaSecp256r1Sha256 "content".toUTF8 { nonce }).isOk) "invalid nonce admitted"
  for hash in [TLS13.KeySchedule.Hash.sha256, .sha384] do
    let content ← result (TLS13.X509.Signature.serverCertificateVerifyContent
      (hash.digest "transcript".toUTF8) hash)
    let signature ← result (Signing.sign (.p256 (scalar 1)) .ecdsaSecp256r1Sha256 content { nonce := some (scalar 2) })
    check (TLS13.X509.Signature.verify .ecdsaP256Sha256 (.p256 publicKey) content signature)
      "selected-hash CertificateVerify signature did not verify"
    check (!TLS13.X509.Signature.verify .ecdsaP256Sha256 (.p256 publicKey) "wrong".toUTF8 signature)
      "signature verified changed content"

private def serverConfig (certificate : ByteArray) (suite : CipherSuite) : Server.Config := {
  serverRandom := bytes 32 0x33
  x25519Private := bytes 32 0x44
  certificateChain := #[certificate]
  signingKey := .p256 (scalar 1)
  signingEntropy := { nonce := some (scalar 2) }
  cipherSuites := [suite] }

/-- Re-authenticate a deliberately changed CertificateVerify with the known
test handshake keys: rejection must come from the signature check, not AEAD. -/
private def changedSignature (initial : Client.Output) (flight : Server.Output) : IO Unit := do
  let (_, records) ← result (({} : Record.Decoder).feed flight.wireBytes)
  let first ← need records[0]?
  let header ← result (Record.encodePlaintext .handshake first.fragment)
  let client ← result (Client.feed initial.state header)
  let keys ← need client.state.readKeys?
  let encrypted ← need (records.find? fun record => record.contentType == .applicationData)
  let (_, clear) ← result (Record.«open» keys encrypted)
  let mut rest := clear.fragment
  let mut replaced := ByteArray.empty
  let mut found := false
  for _ in [:8] do
    if rest.isEmpty then break
    let (message, tail) ← result (Handshake.decodeOne rest)
    rest := tail
    if message.msgType == Handshake.certificateVerifyType then
      let verify ← result (Handshake.parseCertificateVerify message)
      check (verify.algorithm == (0x0403 : UInt16)) "wrong wire signature scheme"
      let bad := verify.signature.set! (verify.signature.size - 1)
        (verify.signature[verify.signature.size - 1]! ^^^ 1)
      replaced := replaced ++ (← result (Handshake.encodeCertificateVerify verify.algorithm bad)).encoded
      found := true
    else replaced := replaced ++ message.encoded
  check (found && rest.isEmpty) "test failed to locate CertificateVerify"
  let (_, wire) ← result (Record.«seal» keys .handshake replaced)
  match Client.feed client.state wire with
  | .error .certificateVerifyFailed => pure ()
  | _ => throw (IO.userError "authenticated invalid CertificateVerify was accepted")

private def fullHandshake (certificate : ByteArray) (suite : CipherSuite) : IO Unit := do
  let config : Client.Config := {
    clientRandom := bytes 32 0x11
    x25519Private := bytes 32 0x22
    cipherSuites := #[suite] }
  let initial ← result (Client.start config)
  let server := Server.start (serverConfig certificate suite)
  for nonce in [some (bytes 32 0), some (bytes 31 1)] do
    match Server.feed { server with signingEntropy := { nonce } } initial.wireBytes with
    | .error (.invalidConfig _) => pure ()
    | _ => throw (IO.userError "server accepted invalid signing nonce")
  let deterministic ← result (Server.feed { server with signingEntropy := {} } initial.wireBytes)
  let verified ← result (Client.feed initial.state deterministic.wireBytes)
  check verified.state.connected "P-256 deterministic signature did not verify"
  let flight ← result (Server.feed server initial.wireBytes)
  check (flight.state.signingEntropy.nonce.isNone && flight.state.signingKey.isNone)
    "signed flight retained signing secret/nonce"
  check (flight.state.suite == suite) "server changed selected cipher"
  changedSignature initial flight
  let finished ← result (Client.feed initial.state flight.wireBytes)
  let connected ← result (Server.feed flight.state finished.wireBytes)
  check (connected.state.connected && finished.state.connected) "P-256 handshake incomplete"
  let sent ← result (Client.sealApplication finished.state "P-256 authenticated request".toUTF8)
  let read ← result (Server.feed connected.state sent.wireBytes)
  check (read.plaintext == "P-256 authenticated request".toUTF8) "client data changed"
  let reply ← result (Server.sealApplication read.state "P-256 authenticated response".toUTF8)
  let received ← result (Client.feed sent.state reply.wireBytes)
  check (received.plaintext == "P-256 authenticated response".toUTF8) "server data changed"
  let old ← need received.state.writeKeys?
  let update ← result (Handshake.encodeKeyUpdate .updateRequested)
  let (advanced, wire) ← result (Record.«seal» old .handshake update.encoded)
  let next ← result advanced.update
  let updatedServer ← result (Server.feed reply.state wire)
  let updatedClient ← result (Client.feed { received.state with writeKeys? := some next }
    updatedServer.wireBytes)
  let final ← result (Client.sealApplication updatedClient.state "updated".toUTF8)
  let delivered ← result (Server.feed updatedServer.state final.wireBytes)
  check (delivered.plaintext == "updated".toUTF8 && delivered.state.signingEntropy.nonce.isNone)
    "KeyUpdate changed authentication state"

private def u16 (value : UInt16) : ByteArray :=
  Handshake.appendUInt16 ByteArray.empty value

private def extension (kind : UInt16) (body : ByteArray) : Except String ByteArray := do
  return u16 kind ++ (← Handshake.encodeVector16 body)

private def rawHello (suite : CipherSuite) (algorithms : Option (List UInt16))
    (share : Option ByteArray) (offerGroups : Bool := true)
    (extra : ByteArray := .empty) : Except String Handshake.Message := do
  let versions ← extension Handshake.supportedVersionsExtension
    (← Handshake.encodeVector8 (u16 Handshake.tls13Version))
  let groups ← extension Handshake.supportedGroupsExtension
    (← Handshake.encodeVector16 (u16 Handshake.x25519Group))
  let entries ← match share with
    | none => pure ByteArray.empty
    | some share => pure (u16 Handshake.x25519Group ++ (← Handshake.encodeVector16 share))
  let keyShare ← extension Handshake.keyShareExtension (← Handshake.encodeVector16 entries)
  let signatures ← match algorithms with
    | none => pure ByteArray.empty
    | some values => do
      let vector ← Handshake.encodeVector16 (Handshake.uint16ListBytes values)
      extension Handshake.signatureAlgorithmsExtension vector
  let body := u16 Handshake.legacyTls12Version ++ bytes 32 0x11 ++
    (← Handshake.encodeVector8 ByteArray.empty) ++
    (← Handshake.encodeVector16 (u16 suite.code)) ++
    (← Handshake.encodeVector8 (ByteArray.empty.push 0)) ++
    (← Handshake.encodeVector16 (versions ++ (if offerGroups then groups ++ keyShare else .empty) ++
      signatures ++ extra))
  Handshake.frame Handshake.clientHelloType body

private def expectMissing (state : Server.State) (wire : ByteArray) (required : UInt16) : IO Unit := do
  let .error error@(.missingRequiredExtension kind) := Server.feed state wire
    | throw (IO.userError s!"expected missing extension {required} before group selection")
  check (kind == required && error.fatalAlertDescription? == some 109)
    "wrong mandatory ClientHello extension alert"

private def retryCases (certificate : ByteArray) (suite : CipherSuite) : IO Unit := do
  let config := serverConfig certificate suite
  let strict := Server.start config
  let compat := Server.start {config with compatProfile := .go124}
  let share := HaclStar.X25519.base (bytes 32 0x22)
  let missing ← result (rawHello suite (some [0x0403]) none false)
  let missingWire ← result (Record.encodePlaintext .handshake missing.encoded)
  expectMissing strict missingWire Handshake.supportedGroupsExtension
  let .error .noSupportedGroup := Server.feed compat missingWire
    | throw (IO.userError "Go profile changed selection without groups or key_share")
  for algorithms in [none, some [Handshake.ed25519], some [0x0503], some [0x0403]] do
    let first ← result (rawHello suite algorithms none)
    let firstWire ← result (Record.encodePlaintext .handshake first.encoded)
    if algorithms.isNone then
      expectMissing strict firstWire Handshake.signatureAlgorithmsExtension
    let retry ← result (Server.feed (if algorithms.isNone then compat else strict) firstWire)
    check (retry.state.phase == .waitingSecondClientHello &&
      retry.state.signingEntropy.nonce == config.signingEntropy.nonce && (match retry.state.signingKey with | some (.p256 key) => key == scalar 1 | _ => false))
      "HRR consumed signing material or rejected signature offer too early"
    let second ← result (rawHello suite algorithms (some share))
    let wire ← result (Record.encodePlaintext .handshake second.encoded)
    match algorithms, Server.feed retry.state wire with
    | none, .error (.missingRequiredExtension kind) =>
      check (kind == Handshake.signatureAlgorithmsExtension) "wrong missing-extension precedence"
    | some values, .ok complete =>
      check (values == [0x0403] && complete.state.phase == .waitingClientFinished && complete.state.signingEntropy.nonce.isNone)
        "successful retry did not consume signing nonce"
    | some _, .error .noSupportedSignatureScheme => pure ()
    | _, _ => throw (IO.userError "signature offer/HRR ordering mismatch")
  let invalid ← result (rawHello suite none (some (bytes 32 0)))
  let invalidWire ← result (Record.encodePlaintext .handshake invalid.encoded)
  expectMissing strict invalidWire Handshake.signatureAlgorithmsExtension
  match Server.feed compat invalidWire with
  | .error .keyExchangeFailed => pure ()
  | _ => throw (IO.userError "missing signature extension masked invalid key share")

private def request (offers : List UInt16) (extra : ByteArray) : Except String Handshake.Message := do
  let signatures ← extension 13 (← Handshake.encodeVector16 (Handshake.uint16ListBytes offers))
  Handshake.frame Handshake.certificateRequestType
    (ByteArray.mk #[0] ++ (← Handshake.encodeVector16 (signatures ++ extra)))

/-- Both senders use the same leaf key for CertificateVerify and a different
key for its X.509 signature. The last transmitted cert can be an intermediate,
so omitting the root must not exempt that intermediate's signature. -/
private def certificateOffers (path : String) (selfSigned : ByteArray) : IO Unit := do
  let directory := (System.FilePath.mk path).parent.getD "."
  let bundle ← result (TLS13.X509.PEM.decodeCertificates
    (← IO.FS.readFile (directory / "signature-schemes.pem")))
  let [leaf, legacy, pss, intermediate, root, sha256, sha384, p384, rollover] := bundle.toList
    | throw (IO.userError "wrong signature scheme fixtures")
  let anchor ← result (Identity.decodeCertificate root)
  let trustStore : TLS13.X509.Chain.TrustStore := ⟨#[anchor]⟩
  let now := (← result (Identity.decodeCertificate pss)).tbsCertificate.validity.notBefore.unixSeconds + 60
  let suite := CipherSuite.aes128GcmSha256
  let share := some (HaclStar.X25519.base (bytes 32 0x22))
  let chain := #[leaf, intermediate]
  let config := {serverConfig leaf suite with certificateChain := chain}
  let startClient := fun certs => do
    let identity ← result (Identity.createWithKey certs (.p256 (scalar 1)) .clientAuth now true)
    result (Client.start {
      clientRandom := bytes 32 0x11, x25519Private := bytes 32 0x22, cipherSuites := #[suite]
      identity := some identity, peerAuth := some {trustStore, now, hostname := "localhost"}})
  let certExtension := fun schemes => do
    let bytes ← Handshake.encodeVector16 (Handshake.uint16ListBytes schemes)
    extension 50 bytes
  let cv := [Handshake.ecdsaSecp256r1Sha256]
  let certs := [0x7a7a, Handshake.rsaPkcs1Sha256, Handshake.ed25519]
  let extra ← result (certExtension certs)
  let hello ← result (rawHello suite (some cv) share true extra)
  let parsed ← result (Server.decodeClientHello hello)
  let parsedReq ← result (Handshake.parseCertificateRequest (← result (request cv extra)))
  check ((← result parsed.signatureAlgorithmsCert) == some certs.toArray &&
    parsedReq.signatureAlgorithmsCert == some certs.toArray &&
    parsed.signatureAlgorithms == cv.toArray && parsedReq.signatureAlgorithms == cv.toArray)
    "certificate and CertificateVerify offers were conflated or lost unknown values"

  -- A complete authenticated handshake in each case. The server requests
  -- a client certificate but does not advertise SHA-1 in its extension 50.
  let server := Server.start {config with clientAuth := some {trustStore, now, required := false}}
  let flight ← result (Server.feed server (← result (Record.encodePlaintext .handshake hello.encoded)))
  for (clientLeaf, selected) in [(leaf, true), (pss, true), (legacy, false)] do
    let client ← startClient #[clientLeaf, intermediate]
    let response ← result (Client.feed {client.state with transcript := hello.encoded} flight.wireBytes)
    let done ← result (Server.feed flight.state response.wireBytes)
    check (done.state.connected && response.state.connected &&
      response.state.verifiedPeerChain?.isSome && done.state.verifiedPeerChain?.isSome == selected)
      "wrong client chain selected in authenticated handshake"

  -- Vary peer offers independently in protected CertificateRequest messages
  -- and ClientHellos. Start both parsers in genuine handshake epochs.
  let initial ← startClient chain
  let (_, records) ← result (({} : Record.Decoder).feed flight.wireBytes)
  let header ← result (Record.encodePlaintext .handshake records[0]!.fragment)
  let accepted ← result (Client.feed {initial.state with transcript := hello.encoded} header)
  let ee ← result Handshake.encodeEncryptedExtensions
  let keys ← need accepted.state.readKeys?
  let sendRequest := fun (state : Client.State) msg => do
    let (_, wire) ← result (Record.seal keys .handshake (ee.encoded ++ Handshake.Message.encoded msg))
    pure (Client.feed state wire)
  for malformed in [ByteArray.empty, ⟨#[0]⟩, ⟨#[0,0]⟩, ⟨#[0,1,4]⟩,
      ⟨#[0,4,4,1]⟩, ⟨#[0,2,4,1,0]⟩] do
    let bad ← result (extension 50 malformed)
    let msg ← result (rawHello suite (some cv) none true bad)
    let .error (.malformed _) := Handshake.parseClientHelloDetailed msg
      | throw (IO.userError "ClientHello accepted malformed signature_algorithms_cert")
    let wire ← result (Record.encodePlaintext .handshake msg.encoded)
    let .error s := Server.feed server wire
      | throw (IO.userError "malformed signature_algorithms_cert reached HRR")
    let .error c := ← sendRequest accepted.state (← result (request cv bad))
      | throw (IO.userError "CertificateRequest accepted malformed signature_algorithms_cert")
    check (s.fatalAlertDescription? == some 50 && c.fatalAlertDescription? == some 50)
      "malformed signature_algorithms_cert did not produce decode_error"

  -- The RSA intermediate was reissued twice by the same P-384 root.
  -- Its SHA-256 signature is valid X.509 but cannot satisfy 0x0403, even
  -- when the root is omitted. SHA-384 needs a known P-384 issuer for 0x0503.
  let ecRoot ← result (Identity.decodeCertificate p384)
  let first ← result (Identity.decodeCertificate leaf)
  for der in [sha256, sha384] do
    let ca ← result (Identity.decodeCertificate der)
    let _ ← result (TLS13.X509.Chain.validate now first #[ca] ⟨#[ecRoot]⟩)
  let ec256 := [Handshake.rsaPkcs1Sha256, Handshake.ecdsaSecp256r1Sha256]
  let ec384 := [Handshake.rsaPkcs1Sha256, Handshake.ecdsaSecp384r1Sha384]
  for (candidate, algorithms, certAlgorithms, wanted) in [
      (#[leaf, sha256], cv, some ec256, false),
      (#[leaf, sha256], ec256, none, false),
      (#[leaf, sha256, p384], cv, some ec256, false),
      -- The P-256 rollover CA has the P-384 root's name but did not sign 8105.
      (#[leaf, sha256, rollover], cv, some ec256, false),
      (#[leaf, sha256, rollover], ec256, none, false),
      (#[leaf, sha384], cv, some ec384, false),
      (#[leaf, sha384, p384], cv, some ec384, true),
      (chain, cv, none, false),
      (chain, cv ++ certs, none, true),
      (chain, cv ++ certs, some [0x0807], false),
      (chain, cv, some [0x0401], false),
      (chain, cv, some certs, true),
      (chain, [0x0807], some (cv ++ certs), false),
      (#[legacy], cv, none, false),
      (#[legacy], cv ++ [0x0201], none, true),
      (#[legacy], cv ++ [0x0201], some certs, false),
      (#[legacy], cv, some [0x0201], true),
      (#[pss, intermediate], cv, some [0x0807,0x0809], false),
      (#[pss, intermediate], cv, some [0x0807,0x0804], true)] do
    let ext ← match certAlgorithms with
      | none => pure ByteArray.empty
      | some schemes => result (certExtension schemes)
    let msg ← result (rawHello suite (some algorithms) share true ext)
    let wire ← result (Record.encodePlaintext .handshake msg.encoded)
    match Server.feed {server with certificateChain := candidate} wire with
    | .error .noSupportedSignatureScheme => check (!wanted) "server rejected matching chain"
    | .ok _ => check wanted "server sent a disallowed chain"
    | .error err => throw (IO.userError s!"unexpected server error {err}")
    let client ← startClient candidate
    let requested ← result (← sendRequest {accepted.state with identity := client.state.identity}
      (← result (request algorithms ext)))
    check (requested.state.clientCredential?.isSome == wanted)
      "client ignored the certificate signature offer"

  -- The self-signed P-256 certificate's signature is outside this list.
  let self ← result (Identity.decodeCertificate selfSigned)
  check (Identity.chainSignaturesOffered #[self] #[0x0807] &&
    !Identity.chainSignaturesOffered #[{self with signature := .empty}] #[0x0807])
    "self-issued and self-signed certificates were conflated"
  check (Identity.chainSignaturesOffered #[self, anchor] #[0x0403] &&
    !Identity.chainSignaturesOffered #[self, {anchor with signature := .empty}] #[0x0403])
    "terminal self-issued CA was presumed to be a trust anchor"

  -- As in the X.509 scheme tests, vary only the parsed issuer's SPKI.
  -- Identical DER in a different certificate has a different cursor offset.
  let child ← result (Identity.decodeCertificate pss)
  let issuer ← result (Identity.decodeCertificate intermediate)
  let tbs := issuer.tbsCertificate
  let pssIssuer := fun parameters =>
    let algorithm := {child.signatureAlgorithm with parameters}
    let spki := {tbs.subjectPublicKeyInfo with algorithm}
    {issuer with tbsCertificate := {tbs with subjectPublicKeyInfo := spki}}
  let params ← need child.signatureAlgorithm.parameters
  let moved := {params with offset := params.offset + 1}
  for key in [pssIssuer none, pssIssuer (some moved)] do
    check (Identity.chainSignaturesOffered #[child, key] #[0x0809, 0x0807] &&
      !Identity.chainSignaturesOffered #[child, key] #[0x0804, 0x0807])
      "RSA-PSS issuer restrictions or key OID were ignored"
  check (!Identity.chainSignaturesOffered #[child] #[0x0804] &&
    Identity.chainSignaturesOffered #[child] #[0x0804, 0x0809])
    "assumed an RSA-PSS issuer's key OID despite an omitted issuer"

public def main (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "P-256 certificate path required")
  let chain ← result (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile path))
  let certificate ← need chain[0]?
  zeroSRetry
  derCases
  certificateOffers path certificate
  for suite in CipherSuite.all do
    fullHandshake certificate suite
    retryCases certificate suite
  IO.println "P-256 signing: DER, nonce boundaries, all-suite handshakes, signature tampering, HRR ordering, traffic and KeyUpdate passed"
