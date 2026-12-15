import Tls.Signing
import Tls.Server
import TLS13.X509.Chain
import HaclStar.Hex

open Tls TLS13.X509

@[nospecialize] private def same [BEq α] (left right : α) : Bool := BEq.beq left right
local infix:50 (priority := high) " == " => same

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

@[nospecialize] private def get [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def need (value : Option α) (label : String) : IO α :=
  match value with
  | some value => pure value
  | none => throw (IO.userError label)

private def scalar (value : UInt8) : ByteArray :=
  (ByteArray.mk (Array.replicate 27 0)).push value

private def loadPoint (directory : System.FilePath) (name : String) (value : UInt8) : IO ByteArray := do
  let blocks ← get (PEM.decode (← IO.FS.readFile (directory/name)))
  let block ← need blocks[0]? "missing SEC1 block"
  check (block.label == "EC PRIVATE KEY") "wrong SEC1 label"
  let outer ← get (DER.decode block.der)
  let fields ← get (DER.decodeAll outer.contents)
  let secret ← need fields[1]? "missing SEC1 scalar"
  check (secret.tag == DER.Tag.octetString && secret.contents == scalar value)
    "independent fixture private scalar changed"
  let pub ← need (fields.find? fun field => field.tag.tagClass == .contextSpecific &&
    field.tag.number == 1) "missing SEC1 public point"
  let bits ← get (DER.decode pub.contents)
  check (bits.tag == DER.Tag.bitString && bits.contents[0]? == some 0) "invalid SEC1 BIT STRING"
  return bits.contents.extract 1 bits.contents.size

private def allSchemes : List Signing.Scheme := [
  .ed25519, .ecdsaSecp256r1Sha256, .ecdsaSecp384r1Sha384, .ecdsaSecp521r1Sha512,
  .rsaPssRsaeSha256, .rsaPssRsaeSha384, .rsaPssRsaeSha512, .rsaPssPssSha256,
  .rsaPssPssSha384, .rsaPssPssSha512]

private def replacePoint (certificate point replacement : ByteArray) : IO ByteArray := do
  check (point.size == replacement.size && !point.isEmpty) "mutation width"
  let mut offsets : Array Nat := #[]
  for i in [:certificate.size] do
    if certificate.extract i (i+point.size) == point then offsets := offsets.push i
  check (offsets.size == 1) "expected exactly one retained public point"
  let offset ← need offsets[0]? "point offset missing"
  return certificate.extract 0 offset ++ replacement ++ certificate.extract (offset+point.size) certificate.size

/-- Sign the TLS 1.3 client CertificateVerify input for a synthetic
request-only flight using the disposable P-224 fixture key. -/
private def requestedP224 (der : ByteArray) (now : Int) : IO Unit := do
  let presented ← get (Handshake.encodeCertificate #[der])
  let state : Server.State := { Server.start default with
    phase := .waitingClientFinished, requestClientCertificate := true
    clientHandshakeSecret? := some (Record.zeroBytes 32), transcript := "test flight".toUTF8 }
  let waiting ← get (Server.acceptRequestedCertificate state presented)
  let content ← get (Signature.clientCertificateVerifyContent
    (waiting.suite.hash.digest waiting.transcript) waiting.suite.hash)
  let digest ← need (PeerCertificate.tls13Prepared (.ecdsa .sha256) content) "missing SHA-256"
  let raw ← need (HaclStar.ECDSA.signHandshakeDigest .p224 (scalar 1) digest (scalar 2))
    "P-224 test signature failed"
  let proof ← get (Handshake.encodeCertificateVerify 0x0403
    (← get (Signing.encodeECDSASignature .p224 raw)))
  let .error .clientCertificateVerifyFailed := Server.acceptRequestedCertificate waiting proof
    | throw (IO.userError "strict TLS 1.3 accepted P-224 proof of possession")
  let compat ← get (Server.acceptRequestedCertificate {waiting with compatProfile := .go124} proof)
  check compat.requestedCertificateVerified "Go profile rejected P-224 proof of possession"
  let identity : PeerCertificate.Identity := {certificates := #[der]}
  check (!PeerCertificate.restorableWithPolicy identity true now false 8192 .strict &&
    PeerCertificate.restorableWithPolicy identity true now false 8192 .go124)
    "P-224 ticket ignored current profile"

/-- Check each mismatched signature under the
permissive profile before testing the strict scheme-to-curve binding. -/
private def verifyCurves : IO Unit := do
  for curve in [HaclStar.ECDSA.Curve.p256, .p384, .p521] do
    let value := fun byte => (Record.zeroBytes (curve.scalarBytes - 1)).push byte
    let point ← need (HaclStar.ECDSA.publicKey curve (value 1)) "missing public key"
    let key : PublicKey := match curve with
      | .p224 => .p224 point
      | .p256 => .p256 point
      | .p384 => .p384 point
      | .p521 => .p521 point
    for (hash, expected) in [(RSA.PeerHash.sha256, HaclStar.ECDSA.Curve.p256),
        (.sha384, .p384), (.sha512, .p521)] do
      let digest ← need (PeerCertificate.tls13Prepared (.ecdsa hash) "test".toUTF8) "missing digest"
      let raw ← need (HaclStar.ECDSA.signHandshakeDigest curve (value 1) digest
        (value hash.length.toUInt8)) "ECDSA test signature failed"
      let sig ← get (Signing.encodeECDSASignature curve raw)
      check (PeerCertificate.verifyPrepared (.ecdsa hash) key digest sig false .go124 &&
        PeerCertificate.verifyPrepared (.ecdsa hash) key digest sig == (curve == expected))
        s!"wrong curve binding for {curve.name} and {hash.length}-byte digest"

def main (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "P224 certificate path required")
  let directory := (System.FilePath.mk path).parent.getD "."
  let certificates ← get (PEM.decodeCertificates (← IO.FS.readFile path))
  let der ← need certificates[0]? "missing certificate"
  let certificate ← get (Certificate.decode der)
  requestedP224 der (certificate.tbsCertificate.validity.notBefore.unixSeconds * 1000000000)
  verifyCurves
  let point ← loadPoint directory "p224-sec1.key" 1
  let second ← loadPoint directory "p224-mismatch-sec1.key" 2
  check (point.size == 57 && point[0]? == some 4) "P224 point width/prefix"
  check ((← need (HaclStar.ECDSA.publicKey .p224 (scalar 1)) "derive scalar1") == point &&
    (← need (HaclStar.ECDSA.publicKey .p224 (scalar 2)) "derive scalar2") == second && point != second)
    "public points disagree with independent SEC1"
  let spki := certificate.tbsCertificate.subjectPublicKeyInfo
  check (spki.key == .p224 point && spki.algorithm.oid == OID.ecPublicKey)
    "actual certificate parser did not retain P224 point"
  let parameters ← need spki.algorithm.parameters "missing EC parameters"
  check ((← get parameters.asOID) == OID.secp224r1) "wrong P224 named-curve OID"
  check ((Signing.Key.p224 (scalar 1)).compatible spki &&
    !(Signing.Key.p256 (scalar 1)).compatible spki &&
    !(Signing.Key.p384 (scalar 1)).compatible spki &&
    !(Signing.Key.p521 (scalar 1)).compatible spki)
    "certificate key-family admission differs"
  check ((Signing.Key.p224 (scalar 1)).inputValid &&
    !(Signing.Key.p224 (ByteArray.mk (Array.replicate 28 0))).inputValid &&
    !(Signing.Key.p224 ((scalar 1).push 0)).inputValid)
    "P224 private scalar admission"
  let fakeAlgorithm := {spki with algorithm := {spki.algorithm with oid := OID.ed25519}}
  check (!(Signing.Key.p224 (scalar 1)).compatible fakeAlgorithm) "P224 admitted wrong SPKI algorithm"
  check (Signature.verifyX509 certificate.signatureAlgorithm spki
    certificate.tbsCertificate.encoded certificate.signature) "independent P224 certificate signature"
  let message ← IO.FS.readBinFile (directory/"p224-message.bin")
  check (message == "ECDSA P-224 independent TLS 1.2 verifier vector".toUTF8) "vector message changed"
  for (hash,name,oid) in [
      (HaclStar.ECDSA.Hash.sha256,"sha256",OID.ecdsaWithSha256),
      (.sha384,"sha384",OID.ecdsaWithSha384),
      (.sha512,"sha512",OID.ecdsaWithSha512)] do
    let signature ← IO.FS.readBinFile (directory/("p224-"++name++".sig"))
    let (r,s) ← get (Signature.parseECDSASignature .p224 signature)
    check (r.size == 28 && s.size == 28) "P224 DER scalar width"
    check (Signature.verify (.ecdsa hash) spki.key message signature)
      "independent P224 SHA2 signature rejected"
    let algorithm : AlgorithmIdentifier := {oid,parameters := none,encoded := .empty}
    check (Signature.verifyX509 algorithm spki message signature) "P224 X509 signature dispatch"
    check (!Signature.verify (.ecdsa hash) (.p224 second) message signature &&
      !Signature.verify (.ecdsa hash) spki.key (message.push 0) signature &&
      !Signature.verify (.ecdsa hash) spki.key message (signature.push 0))
      "P224 signature accepted changed point/message/DER"
  for scheme in allSchemes do
    check (!(Signing.Key.p224 (scalar 1)).supports scheme &&
      !Signature.certificateVerifySchemeCompatible scheme spki)
      "TLS13 admitted a P224 CertificateVerify scheme"
    check (!(Signing.sign (.p224 (scalar 1)) scheme message {nonce := some (scalar 2)}).isOk)
      "TLS13 published a P224 signature"
  check ((Signing.selectScheme (.p224 (scalar 1))
    #[0x0203,0x0403,0x0503,0x0603,0x0807,0x0804,0x0805,0x0806]).isNone)
    "TLS13 selected a P224 signature"
  for invalid in [point.extract 0 56,point.push 0,point.set! 0 2,point.set! 0 0] do
    check (!(Certificate.parseECPublicKey OID.secp224r1 invalid).isOk) "invalid P224 SPKI shape accepted"
  let malformed ← replacePoint der point (point.set! 0 2)
  check (!(Certificate.decode malformed).isOk) "actual certificate decoder accepted compressed P224 point"
  let small ← get (Signing.encodeECDSASignature .p224 (scalar 1 ++ scalar 128))
  check (small == HaclStar.Hex.decode! "300702010102020080") "P224 minimal DER scalar/sign padding"
  let high ← get (RSA.i2osp (HaclStar.ECDSA.Curve.p224.order-1) 28)
  let maximum ← get (Signing.encodeECDSASignature .p224 (high++high))
  check (maximum.size == 64) "P224 maximal DER width"
  let (r,s) ← get (Signature.parseECDSASignature .p224 maximum)
  check (r == high && s == high) "P224 maximal DER roundtrip"
  let order ← get (RSA.i2osp HaclStar.ECDSA.Curve.p224.order 28)
  check (!(Signing.encodeECDSASignature .p224 (order++scalar 1)).isOk)
    "P224 out-of-range signature scalar accepted"
  IO.println "P224 certificate/SPKI, independent SHA2 signatures, DER bounds and strict/Go profile verification passed"
