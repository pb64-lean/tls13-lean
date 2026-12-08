import Tls.Signing
import TLS13.X509.PEM
import HaclStar.Hex

open Tls TLS13.X509
open HaclStar.ECDSA

/-! Committed signatures and public points were produced by pinned OpenSSL.
The test reads generic PEM/DER framing, not the application's private-key loader.
Private scalars and nonces in this file are disposable public test constants. -/

@[nospecialize] private def same [BEq α] (left right : α) : Bool := BEq.beq left right
local infix:50 (priority := high) " == " => same

private def check (value : Bool) (label : String) : IO Unit :=
  unless value do throw (IO.userError label)

@[nospecialize] private def result [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def need (value : Option α) : IO α :=
  match value with
  | some value => pure value
  | none => throw (IO.userError "missing ECDSA test value")

private def bytes (size : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate size value⟩

private def fixed (size value : Nat) : IO ByteArray := result (RSA.i2osp value size)
private def scalar (curve : Curve) (value : UInt8) : ByteArray :=
  (bytes (curve.scalarBytes-1) 0).push value

private def curves : List Curve := [.p256,.p384,.p521]
private def hashes : List Hash := [.sha256,.sha384,.sha512]
private def curveName : Curve → String | .p224 => "p224" | .p256 => "p256" | .p384 => "p384" | .p521 => "p521"
private def hashName : Hash → String | .sha256 => "sha256" | .sha384 => "sha384" | .sha512 => "sha512"
private def keyOf (curve : Curve) (scalar : ByteArray) : Signing.Key :=
  match curve with | .p224 => .p224 scalar | .p256 => .p256 scalar | .p384 => .p384 scalar | .p521 => .p521 scalar
private def pointOf (curve : Curve) (point : ByteArray) : PublicKey :=
  match curve with | .p224 => .p224 point | .p256 => .p256 point | .p384 => .p384 point | .p521 => .p521 point
private def schemeOf : Curve → Option Signing.Scheme
  | .p224 => none
  | .p256 => some .ecdsaSecp256r1Sha256
  | .p384 => some .ecdsaSecp384r1Sha384
  | .p521 => some .ecdsaSecp521r1Sha512
private def hashOID : Hash → OID
  | .sha256 => OID.ecdsaWithSha256
  | .sha384 => OID.ecdsaWithSha384
  | .sha512 => OID.ecdsaWithSha512

private def spkiOf (curve : Curve) (point : ByteArray) : SubjectPublicKeyInfo := {
  encoded := .empty
  algorithm := { oid := OID.ecPublicKey, parameters := none, encoded := .empty }
  key := pointOf curve point }

/-- The SEC1 public point is an independent expected value, not a value produced
by the native public-key operation under test. -/
private def fixturePoint (directory : System.FilePath) (name : String)
    (curve : Curve) (expectedScalar : UInt8) : IO ByteArray := do
  let blocks ← result (PEM.decode (← IO.FS.readFile (directory/name)))
  let block ← need blocks[0]?
  check (block.label == "EC PRIVATE KEY") "expected SEC1 fixture"
  let outer ← result (DER.decode block.der)
  check (outer.tag == DER.Tag.sequence) "SEC1 sequence"
  let fields ← result (DER.decodeAll outer.contents)
  let privateField ← need fields[1]?
  check (privateField.tag == DER.Tag.octetString && privateField.contents == scalar curve expectedScalar)
    "SEC1 fixture scalar changed"
  let publicField ← need (fields.find? fun field =>
    field.tag.tagClass == .contextSpecific && field.tag.number == 1)
  let bits ← result (DER.decode publicField.contents)
  check (bits.tag == DER.Tag.bitString && bits.contents[0]? == some 0) "SEC1 public BIT STRING"
  let point := bits.contents.extract 1 bits.contents.size
  check (validPointShape curve point) "SEC1 point shape"
  return point

private def fixtureName (curve : Curve) : String :=
  if curve == .p256 then "p256-vector-sec1.key" else curveName curve ++ "-sec1.key"

private def independentVectors (directory : System.FilePath) : IO Unit := do
  let message ← IO.FS.readBinFile (directory/"ecdsa-message.bin")
  check (message == "ECDSA P-384/P-521 independent TLS verifier vector".toUTF8)
    "independent message changed"
  for curve in curves do
    let point ← fixturePoint directory (fixtureName curve) curve 1
    let actual ← need (publicKey curve (scalar curve 1))
    check (actual == point) s!"{curveName curve} derived point disagrees with OpenSSL"
    let spki := spkiOf curve point
    if curve != .p256 then
      let chain ← result (PEM.decodeCertificates (← IO.FS.readFile (directory/(curveName curve++".crt"))))
      let certificate ← result (Certificate.decode (← need chain[0]?))
      let actualSPKI := certificate.tbsCertificate.subjectPublicKeyInfo
      check (actualSPKI.key == spki.key && (keyOf curve (scalar curve 1)).compatible actualSPKI)
        "certificate SPKI/independent SEC1/native scalar correspondence"
      check (Signature.verifyX509 certificate.signatureAlgorithm actualSPKI
        certificate.tbsCertificate.encoded certificate.signature) "committed self-signed certificate rejected"
    for hash in hashes do
      let signature ← IO.FS.readBinFile (directory/(curveName curve++"-"++hashName hash++".sig"))
      let (r,s) ← result (Signature.parseECDSASignature curve signature)
      check (r.size == curve.scalarBytes && s.size == curve.scalarBytes)
        "parsed scalar width"
      check (Signature.verify (.ecdsa hash) spki.key message signature)
        s!"independent {curveName curve}/{hashName hash} signature rejected"
      let algorithm : AlgorithmIdentifier := { oid := hashOID hash, parameters := none, encoded := .empty }
      check (Signature.verifyX509 algorithm spki message signature)
        "X509 curve/hash-independent signature rejected"
      let nullParameter ← result (DER.decode (HaclStar.Hex.decode! "0500"))
      check (!Signature.verifyX509 { algorithm with parameters := some nullParameter } spki message signature)
        "ECDSA signature AlgorithmIdentifier admitted parameters"
      check (!Signature.verify (.ecdsa hash) spki.key (message.push 1) signature)
        "changed ECDSA message accepted"
      for otherHash in hashes do
        if otherHash != hash then
          check (!Signature.verify (.ecdsa otherHash) spki.key message signature)
            "ECDSA accepted wrong independent digest"
      for otherCurve in curves do
        if otherCurve != curve then
          let other ← fixturePoint directory (fixtureName otherCurve) otherCurve 1
          check (!Signature.verify (.ecdsa hash) (pointOf otherCurve other) message signature)
            "ECDSA accepted another curve's point"
      for invalid in [signature.extract 0 (signature.size-1), signature.push 0,
          signature.set! (signature.size-1) (signature[signature.size-1]! ^^^ 1)] do
        check (!Signature.verify (.ecdsa hash) spki.key message invalid)
          "malformed/tampered independent signature accepted"
      check (!Signature.verify (.ecdsa hash) (pointOf curve ((bytes curve.pointBytes 0).set! 0 4))
        message signature) "off-curve point accepted"
      for otherCurve in curves do
        check (Signature.certificateVerifySchemeCompatible (← need (schemeOf otherCurve)) spki ==
          (otherCurve == curve)) "TLS scheme admitted independent X509 curve/hash pairing"

private def derCases : IO Unit := do
  for curve in curves do
    let one := scalar curve 1
    let small ← result (Signing.encodeECDSASignature curve (one ++ scalar curve 128))
    check (small == HaclStar.Hex.decode! "300702010102020080") "minimal DER/sign padding"
    let high ← fixed curve.scalarBytes (curve.order-1)
    let maximum ← result (Signing.encodeECDSASignature curve (high++high))
    check (maximum.size == curve.derBound) "maximal canonical DER width"
    let (r,s) ← result (Signature.parseECDSASignature curve maximum)
    check (r == high && s == high) "maximal DER scalar roundtrip"
    let order ← fixed curve.scalarBytes curve.order
    for invalid in [bytes (2*curve.scalarBytes) 0, order++one, one++order,
        bytes (2*curve.scalarBytes-1) 1, bytes (2*curve.scalarBytes+1) 1] do
      check (!(Signing.encodeECDSASignature curve invalid).isOk) "invalid raw scalar pair encoded"
    for hex in ["3006020100020101", "3006020180020101", "300702020001020101",
        "308106020101020101", "3080060201010201010000", "3006020101020101ff",
        "3009020101020101020101", "3006020101020201"] do
      check (!(Signature.parseECDSASignature curve (HaclStar.Hex.decode! hex)).isOk)
        "noncanonical/truncated DER accepted"
  -- INTEGER contents of 61+62 and 62+62 bytes produce SEQUENCE bodies 127/128.
  let a ← fixed 66 (256^60)
  let b ← fixed 66 (256^61)
  let short ← result (Signing.encodeECDSASignature .p521 (a++b))
  let long ← result (Signing.encodeECDSASignature .p521 (b++b))
  check (short.size == 129 && short.extract 0 2 == HaclStar.Hex.decode! "307f")
    "DER body127 must use short-form length"
  check (long.size == 131 && long.extract 0 3 == HaclStar.Hex.decode! "308180")
    "DER body128 must use one-octet long-form length"
  let nonminimal := HaclStar.Hex.decode! "30820080" ++ long.extract 3 long.size
  check (!(Signature.parseECDSASignature .p521 nonminimal).isOk) "nonminimal long-form DER accepted"

private def nativeCases (directory : System.FilePath) : IO Unit := do
  let message := "explicit caller nonce ECDSA test".toUTF8
  for curve in curves do
    let one := scalar curve 1
    let order ← fixed curve.scalarBytes curve.order
    check (validScalar curve one && validScalar curve (← fixed curve.scalarBytes (curve.order-1)))
      "valid scalar range boundary rejected"
    for invalid in [bytes curve.scalarBytes 0, order, one.extract 1 one.size, one.push 0] do
      check (!validScalar curve invalid && (publicKey curve invalid).isNone)
        "invalid public-key scalar admitted"
      if curve != .p256 then
        check ((Native.publicKey curve.tag invalid).isNone) "native public-key scalar guards bypassed"
    if curve == .p521 then
      check (!validScalar curve ((bytes 66 0).set! 0 2)) "P521 unused scalar bits accepted"
    if curve == .p256 then
      check ((signDigest curve one (Hash.sha256.digest message) one).isNone)
        "generic signer bypassed retained P256 specialization"
      continue
    let point1 ← fixturePoint directory (fixtureName curve) curve 1
    let point2 ← fixturePoint directory (curveName curve++"-mismatch-sec1.key") curve 2
    check ((← need (publicKey curve (scalar curve 2))) == point2)
      "scalar2 public point disagrees with independent SEC1"
    for hash in hashes do
      let digest := hash.digest message
      for keyValue in [(1 : UInt8),2] do
        let key := scalar curve keyValue
        let point := if keyValue == 1 then point1 else point2
        let mut previous := ByteArray.empty
        for nonceValue in [(1 : UInt8),2] do
          let nonce := scalar curve nonceValue
          let raw ← need (signDigest curve key digest nonce)
          check (raw.size == 2*curve.scalarBytes) "native signature raw width"
          check ((← need (signDigest curve key digest nonce)) == raw)
            "fixed caller nonce did not produce stable signature"
          check (previous.isEmpty || previous != raw) "nonce change did not change signature"
          previous := raw
          let r := raw.extract 0 curve.scalarBytes
          let s := raw.extract curve.scalarBytes raw.size
          check (verifyDigest curve point digest r s) "native signature failed public verification"
          check (!verifyDigest curve (if keyValue == 1 then point2 else point1) digest r s)
            "signature accepted wrong private-key correspondence"
          let encoded ← result (Signing.encodeECDSASignature curve raw)
          check (Signature.verify (.ecdsa hash) (pointOf curve point) message encoded)
            "native sign/DER/independent-hash verifier disagreement"
          for invalid in [bytes curve.scalarBytes 0, order, one.push 0] do
            check (!verifyDigest curve point digest invalid s && !verifyDigest curve point digest r invalid)
              "invalid signature scalar admitted"
      for invalid in [bytes curve.scalarBytes 0, order, one.extract 1 one.size, one.push 0] do
        check ((signDigest curve invalid digest one).isNone && (signDigest curve one digest invalid).isNone)
          "invalid private scalar/nonce admitted"
        check ((Native.signDigest curve.tag invalid digest one).isNone &&
          (Native.signDigest curve.tag one digest invalid).isNone) "native scalar guards bypassed"
    for width in [0,31,33,47,49,63,65] do
      check ((signDigest curve one (bytes width 1) one).isNone &&
        (Native.signDigest curve.tag one (bytes width 1) one).isNone) "invalid digest width admitted"
    let digest := curve.signingHash.digest message
    for invalid in [point1.extract 1 point1.size, point1.push 0, point1.set! 0 2,
        (bytes curve.pointBytes 0).set! 0 4] do
      check (!Native.verifyDigest curve.tag invalid digest one one) "native malformed point accepted"
    for transcriptHash in [TLS13.KeySchedule.Hash.sha256,.sha384] do
      let content ← result (Signature.serverCertificateVerifyContent (transcriptHash.digest message) transcriptHash)
      let scheme ← need (schemeOf curve)
      let signature ← result (Signing.sign (keyOf curve one) scheme content
        { nonce := some (scalar curve 2) })
      check (Signature.verify scheme.signatureScheme (pointOf curve point1) content signature)
        "TLS signature hash confused with selected cipher transcript hash"
  check ((Native.publicKey 255 (scalar .p384 1)).isNone &&
    (Native.signDigest 255 (scalar .p384 1) (Hash.sha384.digest message) (scalar .p384 1)).isNone &&
    !Native.verifyDigest 255 (bytes 97 4) (Hash.sha384.digest message) (scalar .p384 1) (scalar .p384 1))
    "unknown native curve tag accepted"

/-- For public d=k=1, r=Gx mod n and s=(digest+r) mod n. Supplying n-r
therefore forces zero s. The explicit-nonce primitive must fail, without an
internal retry that silently obtains different entropy. -/
private def zeroSCases (directory : System.FilePath) : IO Unit := do
  let curve := Curve.p384
  let point ← fixturePoint directory "p384-sec1.key" curve 1
  let x := RSA.os2ip (point.extract 1 (1+curve.scalarBytes))
  let r := x % curve.order
  check (0 < r && r < curve.order) "unexpected public generator coordinate"
  let digest ← fixed curve.scalarBytes (curve.order-r)
  let one := scalar curve 1
  check ((Native.signDigest curve.tag one digest one).isNone &&
    (signDigest curve one digest one).isNone) "zero-s signature retried with hidden entropy"

def main (args : List String) : IO Unit := do
  let some certificate := args.head? | throw (IO.userError "P384 certificate path required")
  let directory := (System.FilePath.mk certificate).parent.getD "."
  independentVectors directory
  derCases
  nativeCases directory
  zeroSCases directory
  IO.println "ECDSA: nine independent curve/hash vectors, strict DER boundaries, fixed nonces, native input guards and zero-s rejection passed"
