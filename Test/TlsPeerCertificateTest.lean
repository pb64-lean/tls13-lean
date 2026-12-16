import Tls.Server
import Tls.Client
import Tls.PeerTrust.Signature
import HaclStar.Hex

open Tls TLS13.X509

@[nospecialize] private def same [BEq α] (left right : α) : Bool := BEq.beq left right
local infix:50 (priority := high) " == " => same

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

@[nospecialize] private def get (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError error)

private def tlv (tag : UInt8) (body : ByteArray) : ByteArray :=
  let n := body.size
  let length := if n < 128 then ByteArray.mk #[UInt8.ofNat n]
    else if n < 256 then ByteArray.mk #[0x81,UInt8.ofNat n]
    else ByteArray.mk #[0x82, UInt8.ofNat (n / 256), UInt8.ofNat n]
  ByteArray.mk #[tag] ++ length ++ body

private def hex := HaclStar.Hex.decode!
private def edAlgorithm := hex "300506032b6570"
private def edKey := hex "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
private def edPublicKey (key : ByteArray) := tlv 0x30 (edAlgorithm ++ tlv 3 (hex "00" ++ key))
private def edSPKI := edPublicKey edKey
private def unknownSPKI := tlv 0x30 (hex "300506032b657f" ++ tlv 3 (ByteArray.mk #[0]))
private def name (value : String) := tlv 0x30 (tlv 0x31 (tlv 0x30 (hex "0603550403" ++ tlv 12 value.toUTF8)))
private def synthetic (spki : ByteArray := edSPKI) (subject : ByteArray := name "")
    (version : ByteArray := hex "a003020102") : ByteArray :=
  let validity := tlv 0x30 (tlv 23 "000101000000Z".toUTF8 ++ tlv 23 "010101000000Z".toUTF8)
  let tbs := tlv 0x30 (version ++ hex "020100" ++ edAlgorithm ++ name "" ++ validity ++ subject ++ spki)
  tlv 0x30 (tbs ++ edAlgorithm ++ hex "030100")

private def rsaSPKI (modulus exponent : ByteArray) : ByteArray :=
  tlv 0x30 (hex "300d06092a864886f70d0101010500" ++
    tlv 3 (ByteArray.mk #[0] ++ tlv 0x30 (tlv 2 modulus ++ tlv 2 exponent)))

private def admissionBad (identity : PeerCertificate.Identity) (maximum : Nat := 8192) : Bool :=
  match PeerCertificate.admitIdentity identity maximum with
  | .error (.badCertificate _) => true
  | _ => false

private def wireTests : IO Unit := do
  let first := ByteArray.mk #[7,8,9]
  let second := ByteArray.mk #[10]
  let identity : PeerCertificate.Identity := {
    certificates := #[first,second]
    ocspResponse := ByteArray.mk #[3,4]
    signedCertificateTimestamps := #[ByteArray.mk #[1], ByteArray.mk #[2,3]] }
  let encoded ← get (PeerCertificate.encodeListTLS13 identity)
  check ((← get (PeerCertificate.decodeListTLS13 encoded)) == identity) "ticket certificate list roundtrip"
  let tls13 ← get (Handshake.frame Handshake.certificateType (ByteArray.mk #[0] ++ encoded))
  check ((← get (PeerCertificate.decodeTLS13 tls13)) == identity) "TLS13 metadata retained"
  let tls12List ← get (Handshake.encodeVector24
    ((← get (Handshake.encodeVector24 first)) ++ (← get (Handshake.encodeVector24 second))))
  let tls12 ← get (Handshake.frame Handshake.certificateType tls12List)
  check ((← get (PeerCertificate.decodeTLS12 tls12)).certificates == #[first,second]) "TLS12 raw DER retained"
  for body in [ByteArray.empty,hex "0100",hex "0100000000"] do
    check (!(PeerCertificate.decodeTLS13 (← get (Handshake.frame 11 body))).isOk) "bad TLS13 context accepted"
  let huge := ByteArray.mk (Array.replicate (PeerCertificate.maxCertificateBody+1) 0)
  let hugeMessage ← get (Handshake.frame 11 huge)
  check (!(PeerCertificate.decodeTLS12 hugeMessage).isOk && !(PeerCertificate.decodeTLS13 hugeMessage).isOk)
    "certificate body bound bypass"
  let ocsp1 := hex "000500050100000101"
  let ocsp2 := hex "000500050100000102"
  let sct1 := hex "001200050003000104"
  let sct2 := hex "001200050003000105"
  let unknown := hex "12340001ff"
  let leafExt := ocsp1 ++ sct1 ++ unknown
  let leafEntry := (← get (Handshake.encodeVector24 first)) ++ (← get (Handshake.encodeVector16 leafExt))
  let malformedKnownNonleaf := hex "00050001ff00120000"
  let restEntry := (← get (Handshake.encodeVector24 second)) ++
    (← get (Handshake.encodeVector16 malformedKnownNonleaf))
  let decoded ← get (PeerCertificate.decodeListTLS13 (← get (Handshake.encodeVector24 (leafEntry ++ restEntry))))
  check (decoded.ocspResponse == hex "01" && decoded.signedCertificateTimestamps == #[hex "04"])
    "OCSP/SCT or nonleaf extension semantics"
  for duplicated in [ocsp1 ++ ocsp2, sct1 ++ sct2, unknown ++ unknown] do
    let entry := (← get (Handshake.encodeVector24 second)) ++ (← get (Handshake.encodeVector16 duplicated))
    for entries in [entry, leafEntry ++ entry] do
      check (!(PeerCertificate.decodeListTLS13 (← get (Handshake.encodeVector24 entries))).isOk)
        "duplicate CertificateEntry extension accepted"
  for extensions in [hex "000500050000000101",hex "0005000401000000",hex "001200020000",
      hex "0012000400020000",hex "000500060100000101ff",hex "000500"] do
    let entry := (← get (Handshake.encodeVector24 first)) ++ (← get (Handshake.encodeVector16 extensions))
    check (!(PeerCertificate.decodeListTLS13 (← get (Handshake.encodeVector24 entry))).isOk)
      "malformed leaf extension accepted"
  check (!(PeerCertificate.encodeListTLS13 {ocspResponse := first}).isOk &&
    !(PeerCertificate.encodeListTLS13 {certificates := #[first], signedCertificateTimestamps := #[.empty]}).isOk)
    "unrepresentable metadata encoded"
  let emptyVerify ← get (Handshake.frame 15 (hex "08070000"))
  let parsed ← get (Handshake.parseCertificateVerify emptyVerify)
  check (parsed.algorithm == Handshake.ed25519 && parsed.signature.isEmpty &&
    parsed.encoded == emptyVerify.encoded &&
    (← get (PeerCertificate.decodeCertificateVerify emptyVerify)) == parsed &&
    (← get (Handshake.encodeCertificateVerify parsed.algorithm parsed.signature)) == emptyVerify)
    "empty CertificateVerify signature did not round-trip through both decoders"
  for body in [hex "0807", hex "08070001", hex "0807000000"] do
    check (!(PeerCertificate.decodeCertificateVerify (← get (Handshake.frame 15 body))).isOk)
      "truncated/trailing CertificateVerify accepted"
  let empty ← get (PeerCertificate.decodeTLS13 (← get (Handshake.frame 11 (hex "00000000"))))
  check (empty.certificates.isEmpty && (PeerCertificate.admitIdentity empty).isOk) "optional empty presentation rejected"

private def offersCachedTicket (chain : Array Certificate) : IO Bool := do
  let ticket : Client.ResumptionTicket := {
    ticket := hex "01020304", psk := Record.zeroBytes 32, suite := .aes128GcmSha256
    ticketAgeAdd := 0, receivedAtNanos := 0, lifetimeSeconds := 60, peerCertificates := chain }
  let .ok hello := Client.start {
      clientRandom := Record.zeroBytes 32, x25519Private := Record.zeroBytes 32
      resumptionTicket := some ticket }
    | throw (IO.userError "client ticket setup")
  return hello.state.offeredTicket?.isSome

private def parserTests : IO Unit := do
  let emptyCN := synthetic
  let longCN := synthetic edSPKI (name (String.ofList (List.replicate 100 'x')))
  for cert in [emptyCN,longCN] do
    let parsed ← get (Certificate.decodePeer cert)
    check (parsed.encoded == cert && (PeerCertificate.admitIdentity {certificates := #[cert]}).isOk)
      "request-only parser rejected empty/long CN, zero serial, expired unsigned certificate"
    check (!(Certificate.decode cert).isOk) "strict PKIX parser was weakened"
  let arbitraryT61 := tlv 0x30 (tlv 0x31 (tlv 0x30 (hex "0603550403" ++ tlv 20 (hex "ff00"))))
  check ((Certificate.decodePeer (synthetic edSPKI arbitraryT61)).isOk)
    "T61 arbitrary bytes caused a UTF8 parser failure"
  let leaf ← get (Certificate.decodePeer emptyCN)
  let expiry := leaf.tbsCertificate.validity.notAfter.unixSeconds*1000000000
  let identity : PeerCertificate.Identity := {certificates := #[emptyCN]}
  let start := leaf.tbsCertificate.validity.notBefore.unixSeconds*1000000000
  for version in [ByteArray.empty, hex "a003020101"] do
    let old := synthetic (version := version)
    check (Certificate.decodePeer old).isOk "standalone v1/v2 parser"
    for chain in [#[old], #[emptyCN, old]] do
      check (admissionBad {certificates := chain} &&
        !PeerCertificate.restorableWithPolicy {certificates := chain} true start false 8192 &&
        !(← offersCachedTicket (← get (chain.mapM Certificate.decodePeer))))
        "pre-v3 TLS certificate admitted or restored"
  check (PeerCertificate.restorableWithPolicy identity true start false 8192 &&
    !PeerCertificate.restorableWithPolicy identity true (start-1) false 8192)
    "restoration ignored leaf notBefore"
  check (PeerCertificate.restorable identity true expiry &&
    !PeerCertificate.restorable identity true (expiry+1) &&
    !PeerCertificate.restorable identity false 0 && PeerCertificate.restorable {} false expiry)
    "restoration certificate expiry/request policy"
  check ((PeerCertificate.admitIdentity {certificates := #[emptyCN,synthetic unknownSPKI]}).isOk)
    "unknown nonleaf key rejected"
  check ((match PeerCertificate.admitIdentity {certificates := #[synthetic unknownSPKI]} with
    | .error .unsupportedCertificate => true | _ => false)) "unsupported leaf error precedence"
  check (admissionBad {certificates := #[synthetic unknownSPKI,ByteArray.empty]})
    "unsupported leaf checked before all certificates parsed"
  check (!PeerCertificate.restorable {certificates := #[emptyCN,ByteArray.empty]} true 0)
    "restoration skipped malformed nonleaf"
  for exponent in [1,2,4,65537] do
    let encoded ← get (RSA.i2osp exponent (if exponent > 255 then 3 else 1))
    let cert := synthetic (rsaSPKI (hex "0101") encoded)
    check ((PeerCertificate.admitIdentity {certificates := #[cert]}).isOk) "positive RSA exponent rejected during parsing"
  for exponent in [hex "00",hex "ff",hex "008000000000000000"] do
    check (admissionBad {certificates := #[synthetic (rsaSPKI (hex "0101") exponent)]})
      "invalid RSA exponent parsed"
  let hugeRSA := synthetic (rsaSPKI ((ByteArray.mk #[1]) ++ ByteArray.mk (Array.replicate 1024 0)) (hex "03"))
  check (admissionBad {certificates := #[emptyCN,hugeRSA]} &&
    (PeerCertificate.admitIdentity {certificates := #[emptyCN,hugeRSA]} 8193).isOk)
    "RSA maximum not checked on every presented certificate"
  let badEC := tlv 0x30 (hex "301006072a8648ce3d020106052b81040021" ++
    tlv 3 (ByteArray.mk #[0,4] ++ ByteArray.mk (Array.replicate 56 0)))
  check (admissionBad {certificates := #[emptyCN,synthetic badEC]}) "off-curve nonleaf point accepted"
  check ((PeerCertificate.admitIdentity {certificates := Array.replicate 11 emptyCN}).isOk)
    "unrelated ten-certificate limit applied to TLS"

/-- Each negative vector satisfies the unguarded Ed25519 equation with R
the identity and S = 0. Check the challenge for the precise TLS inputs and
signed TBS below so incidental changes cannot make the tests vacuous. -/
private def ed25519Tests : IO Unit := do
  let zero := Record.zeroBytes 32
  let one := zero.set! 0 1
  let minusOne := hex "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"
  let order8 := hex "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a"
  let other8 := hex "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05"
  let flip := fun (key : ByteArray) => key.set! 31 (key[31]! ^^^ 0x80)
  let seed := hex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
  let vectors := [(one, 1, "0", "0"), (minusOne, 2, "4", "0"),
    (zero, 4, "10", "0"), (flip zero, 4, "18", "0"),
    (order8, 8, "55", "3"), (flip order8, 8, "11", "1"),
    (other8, 8, "61", "3"), (flip other8, 8, "151", "6"),
    (edKey, 0, "0", "0")]
  for (key, order, transcript, cn) in vectors do
    let valid := order == 0
    let cert := synthetic (edPublicKey key)
    let issuer ← get (Certificate.decodePeer cert)
    let spki := issuer.tbsCertificate.subjectPublicKeyInfo
    let child ← get (Certificate.decodePeer (synthetic edSPKI (name cn)))
    let tbs := child.tbsCertificate.encoded
    let hash := HaclStar.sha256 transcript.toUTF8
    let client ← get (Signature.clientCertificateVerifyContent hash)
    let server ← get (Signature.serverCertificateVerifyContent hash)
    let signature := fun msg => if valid then HaclStar.Signature.ed25519Sign seed msg else one ++ zero
    check (HaclStar.Signature.admissibleEd25519Key key == valid) s!"Ed25519 key order {order}"
    for msg in [client, server, tbs] do
      if !valid then
        let digest := HaclStar.sha512 (one ++ key ++ msg)
        let challenge := RSA.os2ip (ByteArray.mk digest.data.reverse) %
          (2^252 + 27742317777372353535851937790883648493)
        check (challenge % order == 0) s!"invalid order-{order} regression vector"
      check (HaclStar.Signature.ed25519 key msg (signature msg) == valid)
        s!"Ed25519 primitive order {order}"
    check (Signature.verifyClientCertificateVerify spki hash (signature client) == valid &&
      Signature.verifyServerCertificateVerify .ed25519 spki hash (signature server) == valid &&
      PeerCertificate.verifyRequested .ed25519 spki client (signature client) == valid)
      s!"Ed25519 CertificateVerify order {order}"
    check (Signature.verifyX509 child.signatureAlgorithm spki tbs (signature tbs) == valid &&
      (PeerTrust.Signature.verify {child with signature := signature tbs} issuer).isOk == valid)
      s!"Ed25519 issuer order {order}"
    check ((PeerCertificate.admitIdentity {certificates := #[cert]}).isOk == valid)
      s!"Ed25519 admission order {order}"
    let now := issuer.tbsCertificate.validity.notBefore.unixSeconds * 1000000000
    let session : SessionTicket.Session := {
      version := 0x0304, cipherSuite := 0x1301, createdAt := SessionTicket.unixSeconds now
      secret := zero, extMasterSecret := false, peerCertificates := #[cert] }
    let ring : SessionTicket.KeyRing := {keys := #[{keyId := hex "01020304", secret := zero}]}
    let config := SessionTicket.authenticatedConfig ring ((HaclStar.sha256 cert).extract 0 12)
      (hex "05060708") now
    let some ticket := config.seal session | throw (IO.userError "ticket sealing failed")
    check ((config.open ticket).isSome &&
      ((Server.requestedTicketConfig true config).open ticket).isSome == valid &&
      (← offersCachedTicket #[issuer]) == valid)
      s!"Ed25519 ticket order {order}"
  for key in [flip one, flip minusOne] do
    check (!HaclStar.Signature.admissibleEd25519Key key) "invalid sign for x = 0"
  for i in [:19] do
    let y := minusOne.set! 0 (0xed + i.toUInt8)
    for key in [y, flip y] do
      check (!HaclStar.Signature.admissibleEd25519Key key) "Ed25519 y ≥ p"

private def signatureTests (directory : System.FilePath) : IO Unit := do
  let certs ← get (PEM.decodeCertificates (← IO.FS.readFile (directory/"p224.crt")))
  let certificate ← get (Certificate.decodePeer certs[0]!)
  let key := certificate.tbsCertificate.subjectPublicKeyInfo.key
  let message ← IO.FS.readBinFile (directory/"p224-message.bin")
  let sha1 := hex "d26f9d9034bdf93b771cefd50532e8215fe8397b"
  for (hash,label,digest) in [(RSA.PeerHash.sha1,"sha1",sha1),
      (.sha256,"sha256",HaclStar.sha256 message),(.sha384,"sha384",HaclStar.sha384 message),
      (.sha512,"sha512",HaclStar.sha512 message)] do
    let signature ← IO.FS.readBinFile (directory/("p224-"++label++".sig"))
    check (!PeerCertificate.verifyPrepared (.ecdsa hash) key digest signature &&
      PeerCertificate.verifyPrepared (.ecdsa hash) key digest signature false .go124)
      "receiving P-224 signature did not follow the selected profile"
    check (!PeerCertificate.verifyPrepared (.ecdsa hash) key (digest.push 0) signature false .go124 &&
      !PeerCertificate.verifyPrepared (.ecdsa hash) key digest (signature.push 0) false .go124)
      "ECDSA digest/DER guard bypass"
  check (PeerCertificate.offeredSchemes == #[0x0804,0x0403,0x0807,0x0805,0x0806,0x0401,0x0501,0x0601,0x0503,0x0603,0x0201,0x0203])
    "signature offer order"
  check ((PeerCertificate.scheme? 0x0809).isNone &&
    (PeerCertificate.tls13Prepared (.ecdsa .sha1) message).isNone &&
    (PeerCertificate.tls13Prepared (.rsaPKCS1 .sha256) message).isNone)
    "TLS13 signature exclusions"
  let edSig := hex ("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e0652249015" ++
    "55fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")
  check (PeerCertificate.verifyPrepared .ed25519 (.ed25519 edKey) .empty edSig &&
    !PeerCertificate.verifyPrepared .ed25519 (.ed25519 edKey) (HaclStar.sha256 .empty) edSig)
    "Ed25519 signed content was hashed"
  for bits in [512,1024,2047,2048,8192,8193] do
    let rsa : RSAPublicKey := {modulus := 2^(bits-1) + 1, exponent := 65537}
    check (RSA.validPeerKey rsa == (bits ≥ 2048 && bits ≤ 8192) &&
      RSA.validPeerKey rsa (allowWeakRSA := true) == decide (bits ≤ 8192))
      s!"RSA policy at {bits} bits"
    let modulus ← get (RSA.i2osp rsa.modulus (bits / 8 + 1))
    let leaf := synthetic (rsaSPKI modulus (hex "010001"))
    let validity := (← get (Certificate.decodePeer leaf)).tbsCertificate.validity
    let identity : PeerCertificate.Identity := {certificates := #[leaf]}
    if bits == 2048 then
      let now := validity.notBefore.unixSeconds * 1000000000
      for chain in [identity, {identity with certificates := #[synthetic, leaf]}] do
        check (PeerCertificate.restorableWithPolicy chain true now false 2048 &&
          !PeerCertificate.restorableWithPolicy chain true now false 2047)
          "ticket restoration ignored the current per-certificate RSA maximum"
    for allowWeakRSA in [false, true] do
      let restored := PeerCertificate.restorableWithRSA identity true
        (validity.notBefore.unixSeconds * 1000000000) allowWeakRSA
      check (restored == RSA.validPeerKey rsa allowWeakRSA) s!"restored RSA policy at {bits} bits"
  let weak : RSAPublicKey := {modulus := 2^1023 + 1, exponent := 65537}
  check (!RSA.validPeerKey {weak with exponent := 2} true &&
    !RSA.validPeerKey {weak with exponent := 0x80000001} true &&
    !RSA.validPeerKey {weak with modulus := 2^1023} true)
    "weak RSA policy bypassed parity or exponent guards"
  for hash in [RSA.PeerHash.sha1,.sha256,.sha384,.sha512] do
    let digest := ByteArray.mk (Array.replicate hash.length 0)
    let some block := RSA.encodePeerPKCS1 hash digest 256 | throw (IO.userError "PKCS1 encode")
    check (block.size == 256 && block.extract (256-hash.prefix.size-hash.length) 256 == hash.prefix ++ digest)
      "PKCS1 canonical DigestInfo"
    check ((RSA.encodePeerPKCS1 hash (digest.push 0) 256).isNone &&
      (RSA.encodePeerPKCS1 hash digest (hash.prefix.size+hash.length+10)).isNone)
      "PKCS1 digest/padding bound"

def main (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "P224 fixture path required")
  wireTests
  parserTests
  ed25519Tests
  signatureTests ((System.FilePath.mk path).parent.getD ".")
  IO.println "peer certificate wire metadata, parser admission, resumption and receiving signature tests passed"
