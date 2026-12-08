import Tls.Signing
import TLS13.X509.PEM
import HaclStar.ECDH
import HaclStar.Hex

open Tls TLS13.X509 HaclStar.ECDSA

/-! Independent OpenSSL points and signatures exercise the actual bounded
native P-224 adapter. All private values and nonces are public test constants.
The test-only declaration below calls the existing application TLS 1.2 export;
production TLS 1.2 admission remains in ObjectStore.TLS.TLS12.Signing. -/

private abbrev tls12SignDigest := HaclStar.ECDSA.Native.signHandshakeDigest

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
  | none => throw (IO.userError "missing P-224 test value")

private def bytes (size : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate size value⟩

private def scalar (value : Nat) : IO ByteArray := result (RSA.i2osp value 28)

private def fixturePoint (directory : System.FilePath) (name : String)
    (expectedScalar : Nat) : IO ByteArray := do
  let blocks ← result (PEM.decode (← IO.FS.readFile (directory/name)))
  check (blocks.size == 1) "P-224 expected one private-key PEM block"
  let block ← need blocks[0]?
  check (block.label == "EC PRIVATE KEY") "P-224 expected SEC1 fixture"
  let outer ← result (DER.decode block.der)
  check (outer.tag == DER.Tag.sequence) "P-224 SEC1 sequence"
  let fields ← result (DER.decodeAll outer.contents)
  let privateField ← need fields[1]?
  check (privateField.tag == DER.Tag.octetString &&
    privateField.contents == (← scalar expectedScalar)) "P-224 independent scalar"
  let publicField ← need (fields.find? fun field =>
    field.tag.tagClass == .contextSpecific && field.tag.number == 1)
  let bits ← result (DER.decode publicField.contents)
  check (bits.tag == DER.Tag.bitString && bits.contents[0]? == some 0)
    "P-224 SEC1 public BIT STRING"
  let point := bits.contents.extract 1 bits.contents.size
  check (validPointShape .p224 point) "P-224 independent point shape"
  return point

private def digestCases (directory : System.FilePath) : IO (List (String × ByteArray)) := do
  let message ← IO.FS.readBinFile (directory/"p224-message.bin")
  check (message == "ECDSA P-224 independent TLS 1.2 verifier vector".toUTF8)
    "P-224 independent message changed"
  -- Pinned OpenSSL 3.5.9 dgst -sha1 over the exact frozen bytes above.
  let sha1 := HaclStar.Hex.decode! "d26f9d9034bdf93b771cefd50532e8215fe8397b"
  return [("sha1",sha1), ("sha256",Hash.sha256.digest message),
    ("sha384",Hash.sha384.digest message), ("sha512",Hash.sha512.digest message)]

private def independentVectors (directory : System.FilePath)
    (point other : ByteArray) (digests : List (String × ByteArray)) : IO Unit := do
  let message ← IO.FS.readBinFile (directory/"p224-message.bin")
  for (name,digest) in digests do
    let signature ← IO.FS.readBinFile (directory/s!"p224-{name}.sig")
    let (r,s) ← result (Signature.parseECDSASignature .p224 signature)
    check (r.size == 28 && s.size == 28 &&
      Native.verifyDigest 3 point digest r s) s!"P-224 independent {name} vector"
    check (!Native.verifyDigest 3 other digest r s &&
      !Native.verifyDigest 3 point (digest.set! 0 (digest[0]! ^^^ 1)) r s)
      "P-224 accepted wrong public key or changed digest"
    if name == "sha1" then
      check (!verifyDigest .p224 point digest r s)
        "SHA1 escaped the unchanged SHA2 wrapper guard"
    else
      check (verifyDigest .p224 point digest r s) "P-224 SHA2 wrapper rejected independent vector"
      let hash := if name == "sha256" then Hash.sha256 else if name == "sha384" then .sha384 else .sha512
      check (Signature.verify (.ecdsa hash) (.p224 point) message signature)
        "P-224 DER/hash/native verification disagrees"
    for invalid in [signature.extract 0 (signature.size-1), signature.push 0,
        signature.set! (signature.size-1) (signature[signature.size-1]! ^^^ 1)] do
      match Signature.parseECDSASignature .p224 invalid with
      | .error _ => pure ()
      | .ok (badR,badS) =>
        check (!Native.verifyDigest 3 point digest badR badS)
          "P-224 malformed or altered signature accepted"

private def explicitNonces (point1 point2 : ByteArray)
    (digests : List (String × ByteArray)) : IO Unit := do
  let curve := Curve.p224
  for (_,digest) in digests do
    for d in [1,2] do
      let key ← scalar d
      let point := if d == 1 then point1 else point2
      for k in [1,2] do
        let nonce ← scalar k
        let raw ← need (tls12SignDigest curve.tag key digest nonce)
        check (raw.size == 56 && tls12SignDigest curve.tag key digest nonce == some raw)
          "P-224 caller-nonce stability/width"
        -- Independent frozen nonce points plus public modular arithmetic are
        -- an exact signing oracle for k=1 and k=2, including digest truncation.
        let noncePoint := if k == 1 then point1 else point2
        let expectedR := RSA.os2ip (noncePoint.extract 1 29) % curve.order
        let z := RSA.os2ip (digest.extract 0 (min 28 digest.size))
        let inverse := if k == 1 then 1 else (curve.order+1)/2
        let expectedS := ((z+expectedR*d)*inverse) % curve.order
        check (expectedR > 0 && expectedS > 0) "P-224 oracle unexpectedly zero"
        check (raw == (← scalar expectedR) ++ (← scalar expectedS))
          "P-224 signature disagrees with independent points/modular arithmetic"
        let r := raw.extract 0 28
        let s := raw.extract 28 56
        check (Native.verifyDigest 3 point digest r s)
          "P-224 explicit-nonce signature did not verify"
        let encoded ← result (Signing.encodeECDSASignature curve raw)
        let (parsedR,parsedS) ← result (Signature.parseECDSASignature curve encoded)
        check (parsedR == r && parsedS == s && encoded.size ≤ 64)
          "P-224 canonical DER output changed scalars"
        if digest.size == 20 then
          check ((signDigest curve key digest nonce).isNone &&
            (Native.signDigest curve.tag key digest nonce).isNone)
            "SHA1 bypassed the SHA2 signer guard"
        else
          check (signDigest curve key digest nonce == some raw &&
            Native.signDigest curve.tag key digest nonce == some raw)
            "P-224 SHA2/TLS12 signer disagreement"
          let changedTail := digest.set! (digest.size-1) (digest[digest.size-1]! ^^^ 1)
          check (tls12SignDigest 3 key changedTail nonce == some raw &&
            Native.verifyDigest 3 point changedTail r s)
            "P-224 digest was not truncated to its leading224bits"

private def derCases : IO Unit := do
  let curve := Curve.p224
  let one ← scalar 1
  let high ← scalar (curve.order-1)
  let order ← scalar curve.order
  let small ← result (Signing.encodeECDSASignature curve (one++(← scalar 128)))
  check (small == HaclStar.Hex.decode! "300702010102020080") "P-224 minimal DER sign padding"
  let maximum ← result (Signing.encodeECDSASignature curve (high++high))
  check (maximum.size == 64) "P-224 maximal canonical DER bound"
  let (r,s) ← result (Signature.parseECDSASignature curve maximum)
  check (r == high && s == high) "P-224 maximal DER roundtrip"
  for raw in [bytes 56 0, order++one, one++order, bytes 55 1, bytes 57 1] do
    check (!(Signing.encodeECDSASignature curve raw).isOk) "P-224 invalid scalar pair encoded"
  for hex in ["3006020100020101", "3006020180020101", "300702020001020101",
      "308106020101020101", "3080060201010201010000", "3006020101020101ff",
      "3009020101020101020101", "3006020101020201"] do
    check (!(Signature.parseECDSASignature curve (HaclStar.Hex.decode! hex)).isOk)
      "P-224 noncanonical or truncated DER accepted"

private def nativeGuards (point : ByteArray) (digest : ByteArray) : IO Unit := do
  let curve := Curve.p224
  let one ← scalar 1
  let order ← scalar curve.order
  let validRaw ← need (Native.signDigest 3 one digest one)
  let validR := validRaw.extract 0 28
  let validS := validRaw.extract 28 56
  check (Native.verifyDigest 3 point digest validR validS) "P-224 guard test baseline"
  for invalid in [bytes 28 0,order,bytes 28 255,one.extract 1 28,one.push 0,.empty] do
    check (!validScalar curve invalid && (publicKey curve invalid).isNone &&
      (Native.publicKey 3 invalid).isNone) "P-224 invalid private scalar admitted"
    check ((signDigest curve invalid digest one).isNone &&
      (signDigest curve one digest invalid).isNone &&
      (Native.signDigest 3 invalid digest one).isNone &&
      (Native.signDigest 3 one digest invalid).isNone &&
      (tls12SignDigest 3 invalid digest one).isNone &&
      (tls12SignDigest 3 one digest invalid).isNone)
      "P-224 invalid signing scalar/nonce admitted"
    check (!Native.verifyDigest 3 point digest invalid validS &&
      !Native.verifyDigest 3 point digest validR invalid) "P-224 invalid signature scalar admitted"
  let field ← scalar (2^224-2^96+1)
  let badX := (ByteArray.empty.push 4) ++ field ++ point.extract 29 57
  let badY := point.extract 0 29 ++ field
  for invalid in [point.extract 1 57,point.push 0,point.set! 0 2,point.set! 0 3,
      point.set! 0 6,point.set! 0 7,(bytes 57 0).set! 0 4,ByteArray.empty.push 0,
      badX,badY] do
    check (!Native.verifyDigest 3 invalid digest validR validS)
      "P-224 malformed/off-curve/noncanonical coordinate admitted"
  -- Any all-zero digest decodes to z=0. A verifier that merely permits the
  -- wrong length would therefore accept this known valid baseline signature.
  let zeroRaw ← need (Native.signDigest 3 one (bytes 32 0) one)
  let zeroR := zeroRaw.extract 0 28
  let zeroS := zeroRaw.extract 28 56
  check (Native.verifyDigest 3 point (bytes 32 0) zeroR zeroS)
    "P-224 zero-digest verification baseline"
  for width in [0,19,21,27,28,31,33,47,49,63,65] do
    let invalid := bytes width 0
    check ((signDigest curve one invalid one).isNone &&
      (Native.signDigest 3 one invalid one).isNone &&
      (tls12SignDigest 3 one invalid one).isNone &&
      !Native.verifyDigest 3 point invalid zeroR zeroS)
      "P-224 unsupported digest width admitted"
  for tag in [(4 : UInt8),255] do
    check ((Native.publicKey tag one).isNone &&
      (Native.signDigest tag one digest one).isNone &&
      (tls12SignDigest tag one digest one).isNone &&
      !Native.verifyDigest tag point digest validR validS)
      "unknown curve tag admitted"
  check ((HaclStar.ECDH.ecdh .p224 one point).isNone &&
    (HaclStar.ECDH.Native.ecdh 3 one point).isNone)
    "certificate-only P-224 became an exchange group"
  let r := RSA.os2ip (point.extract 1 29) % curve.order
  let zeroS := (← scalar (curve.order-r)) ++ bytes 4 0
  check ((Native.signDigest 3 one zeroS one).isNone &&
    (signDigest curve one zeroS one).isNone &&
    (tls12SignDigest 3 one zeroS one).isNone)
    "zero-s signing retried with hidden entropy"

def main (args : List String) : IO Unit := do
  let some certificate := args.head? | throw (IO.userError "P-224 certificate fixture path required")
  let directory := (System.FilePath.mk certificate).parent.getD "."
  check (Curve.p256.tag == 0 && Curve.p384.tag == 1 && Curve.p521.tag == 2 &&
    Curve.p224.tag == 3 && Curve.p224.bits == 224 && Curve.p224.scalarBytes == 28 &&
    Curve.p224.pointBytes == 57 && Curve.p224.derBound == 64) "EC curve ABI/shape regression"
  let point1 ← fixturePoint directory "p224-sec1.key" 1
  let point2 ← fixturePoint directory "p224-mismatch-sec1.key" 2
  check (publicKey .p224 (← scalar 1) == some point1 &&
    publicKey .p224 (← scalar 2) == some point2) "P-224 independent public derivation"
  let high ← scalar (Curve.p224.order-1)
  check (validScalar .p224 high && (publicKey .p224 high).isSome)
    "P-224 order-minus-one scalar rejected"
  let digests ← digestCases directory
  independentVectors directory point1 point2 digests
  explicitNonces point1 point2 digests
  derCases
  nativeGuards point1 (Hash.sha256.digest "P-224 boundary vectors".toUTF8)
  IO.println "P-224: independent four-hash signatures, public points, exact nonce arithmetic, DER/native guards, truncation, zero-s and ECDH rejection passed"
