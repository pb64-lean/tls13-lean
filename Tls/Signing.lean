module

public import HaclStar.P256
public import HaclStar.Signature
public import HaclStar.RSA
public import HaclStar.ECDSA
public import HaclStar.Hmac
public import TLS13.X509.Signature

set_option backward.do.legacy true

public section

namespace Tls.Signing

/-- Local CertificateVerify key types. The algorithm's signature hash is
independent of the negotiated TLS transcript hash. -/
inductive Key where
  | ed25519 (seed : ByteArray)
  | p224 (scalar : ByteArray)
  | p256 (scalar : ByteArray)
  | p384 (scalar : ByteArray)
  | p521 (scalar : ByteArray)
  | rsa (material : HaclStar.RSA.Key)
  deriving Inhabited

structure Entropy where
  /-- ECDSA uses RFC 6979 by default. An override must be fresh for each
  signing operation. For RSA-PSS this field holds the 64-byte salt pool. -/
  nonce : Option ByteArray := none
  blind : Option ByteArray := none
  deriving Inhabited

abbrev Scheme := TLS13.X509.Signature.CertificateVerifyScheme

def Key.name : Key → String
  | .ed25519 _ => "Ed25519"
  | .p224 _ => "P-224"
  | .p256 _ => "P-256"
  | .p384 _ => "P-384"
  | .p521 _ => "P-521"
  | .rsa _ => "RSA"

def Key.inputValid : Key → Bool
  | .ed25519 seed | .p256 seed => seed.size == 32
  | .p224 scalar => HaclStar.ECDSA.validScalar .p224 scalar
  | .p384 scalar => HaclStar.ECDSA.validScalar .p384 scalar
  | .p521 scalar => HaclStar.ECDSA.validScalar .p521 scalar
  | .rsa key => 0 < key.n.size && key.n.size ≤ HaclStar.RSA.maxBytes &&
      0 < key.e.size && key.e.size ≤ 4 && 0 < key.d.size && key.d.size ≤ key.n.size

def Key.signatureBound : Key → Nat
  | .ed25519 _ => 64
  | .p224 _ => 64
  | .p256 _ => 72
  | .p384 _ => 104
  | .p521 _ => 139
  | .rsa key => key.n.size

private def rsaAllows (material : HaclStar.RSA.Key) (scheme : Scheme) : Bool :=
  scheme.rsaHash?.any fun hash => material.pssDigestBytes?.all (· == hash.length)

def Key.compatible (key : Key)
    (spki : TLS13.X509.SubjectPublicKeyInfo) : Bool :=
  match key with
  | .ed25519 _ => TLS13.X509.Signature.certificateVerifySchemeCompatible .ed25519 spki
  | .p224 _ => spki.algorithm.oid == TLS13.X509.OID.ecPublicKey &&
      (spki.key matches .p224 _)
  | .p256 _ => TLS13.X509.Signature.certificateVerifySchemeCompatible .ecdsaSecp256r1Sha256 spki
  | .p384 _ => TLS13.X509.Signature.certificateVerifySchemeCompatible .ecdsaSecp384r1Sha384 spki
  | .p521 _ => TLS13.X509.Signature.certificateVerifySchemeCompatible .ecdsaSecp521r1Sha512 spki
  | .rsa material =>
    ([.rsaPssRsaeSha256, .rsaPssRsaeSha384, .rsaPssRsaeSha512,
      .rsaPssPssSha256, .rsaPssPssSha384, .rsaPssPssSha512] : List Scheme).any
      (fun scheme => rsaAllows material scheme &&
        TLS13.X509.Signature.certificateVerifySchemeCompatible scheme spki) &&
      match spki.key with
      -- Go tls.X509KeyPair compares only N. Admission is not evidence that a
      -- signature verifies under the leaf's independently retained exponent.
      | .rsa publicKey => publicKey.modulus == TLS13.X509.RSA.os2ip material.n
      | _ => false

def rsaBits (key : HaclStar.RSA.Key) : Nat :=
  let n := TLS13.X509.RSA.os2ip key.n
  if n == 0 then 0 else n.log2 + 1

export TLS13.X509.RSA (pssEncodedBytes)

/-- TLS PSS needs room for a digest, a digest-sized salt and two framing
octets. Scheme selection and signing failure alerts use the same test. -/
def smallRSA (key : Key) (scheme : Scheme) : Bool :=
  match key, scheme.rsaHash? with
  | .rsa material, some hash => pssEncodedBytes (rsaBits material) < hash.length * 2 + 2
  | _, _ => false

def Key.supports (key : Key) (scheme : Scheme) : Bool :=
  match key, scheme with
  | .ed25519 _, .ed25519 => true
  | .p256 _, .ecdsaSecp256r1Sha256 => true
  | .p384 _, .ecdsaSecp384r1Sha384 => true
  | .p521 _, .ecdsaSecp521r1Sha512 => true
  | .rsa material, _ => rsaAllows material scheme && !smallRSA key scheme
  | _, _ => false

def schemeOfCode? (code : UInt16) : Option Scheme :=
  let schemes : List Scheme := [
    .ed25519, .ecdsaSecp256r1Sha256, .ecdsaSecp384r1Sha384, .ecdsaSecp521r1Sha512,
    .rsaPssRsaeSha256, .rsaPssRsaeSha384, .rsaPssRsaeSha512,
    .rsaPssPssSha256, .rsaPssPssSha384, .rsaPssPssSha512]
  schemes.find? (·.code == code)

/-- Preserve peer preference while enforcing the certificate's algorithm OID
and PSS parameter restrictions, which the RSA key material alone cannot express. -/
def compatibleOffers (spki : TLS13.X509.SubjectPublicKeyInfo) (offers : Array UInt16) :
    Array UInt16 :=
  offers.filter fun code => (schemeOfCode? code).any fun scheme =>
    TLS13.X509.Signature.certificateVerifySchemeCompatible scheme spki

theorem compatibleOffers_subset {spki : TLS13.X509.SubjectPublicKeyInfo}
    {offers : Array UInt16} {code : UInt16}
    (included : (compatibleOffers spki offers).contains code = true) :
    offers.contains code = true :=
  Array.contains_iff_mem.mpr (Array.mem_filter.mp (Array.contains_iff_mem.mp included)).1

/-- The first compatible peer offer wins, independently of the TLS cipher. -/
def selectScheme (key : Key) (offers : Array UInt16) : Option Scheme :=
  offers.toList.findSome? fun code => do
    let scheme ← schemeOfCode? code
    if key.supports scheme then some scheme else none

/-- Check a signing nonce without reducing it modulo the group order. -/
def validNonce (nonce : ByteArray) : Bool :=
  nonce.size == 32 && (HaclStar.P256.publicKey nonce).isSome

private def hmac (hash : HaclStar.ECDSA.Hash) (key data : ByteArray) : Option ByteArray := do
  let tag := match hash with
    | .sha256 => HaclStar.hmacSha256 key data
    | .sha384 => HaclStar.hmacSha384 key data
    | .sha512 => HaclStar.hmacSha512 key data
  guard (tag.size == hash.length)
  return tag

/-- RFC 6979 §2.3.4. Truncate the public digest on the right before reducing
it modulo the order, then left-pad to the fixed scalar width. -/
private def bits2octets (curve : HaclStar.ECDSA.Curve) (digest : ByteArray) : Option ByteArray :=
  let z := HaclStar.ECDSA.scalarValue digest >>> (digest.size * 8 - curve.bits)
  (TLS13.X509.RSA.i2osp (z % curve.order) curve.scalarBytes).toOption

/-- Encode the leftmost qlen bits of T as a fixed-width scalar. Only P-521
has a non-octet-aligned order. Shift its first 66 bytes right by seven
bits, keeping the secret candidate out of variable-width Nat arithmetic. -/
private def candidateBytes (curve : HaclStar.ECDSA.Curve) (t : ByteArray) : ByteArray := Id.run do
  if curve != .p521 then return t.extract 0 curve.scalarBytes
  let mut out := ByteArray.emptyWithCapacity 66
  let mut prev : UInt8 := 0
  for i in [:66] do
    let b := t[i]!
    out := out.push ((prev <<< 1) ||| (b >>> 7))
    prev := b
  return out

/-- Retain the successful draw and signature together. P-256 uses the checked
digest signer here because its TLS signer takes the original message. -/
private structure DigestSignature (curve : HaclStar.ECDSA.Curve) (key digest : ByteArray) where
  nonce : ByteArray
  raw : ByteArray
  signed : (if curve = .p256 then HaclStar.ECDSA.signHandshakeDigest curve key digest nonce
            else HaclStar.ECDSA.signDigest curve key digest nonce) = some raw

/-- RFC 6979 §3.2 step h. A zero r or s makes the checked signer return
none. Advance K and V exactly as for an out-of-range candidate, and fail
closed if the primitive exhausts the retry budget. -/
private def rfc6979Loop (curve : HaclStar.ECDSA.Curve) (key digest k v : ByteArray) :
    Option (DigestSignature curve key digest) := do
  let hash := curve.signingHash
  let mut k := k
  let mut v := v
  for _ in [:128] do
    let mut t := ByteArray.empty
    for _ in [:(curve.scalarBytes + hash.length - 1) / hash.length] do
      v ← hmac hash k v
      t := t ++ v
    let nonce := candidateBytes curve t
    -- Both primitives enforce 0 < nonce < q before entering the signer.
    match signed : (if curve = .p256 then HaclStar.ECDSA.signHandshakeDigest curve key digest nonce
                    else HaclStar.ECDSA.signDigest curve key digest nonce) with
    | some raw => return ⟨nonce, raw, signed⟩
    | none => pure ()
    k ← hmac hash k (v.push 0)
    v ← hmac hash k v
  none

private def rfc6979Sign (curve : HaclStar.ECDSA.Curve) (key digest : ByteArray) :
    Option (DigestSignature curve key digest) := do
  let hash := curve.signingHash
  guard (curve != .p224 && HaclStar.ECDSA.validScalar curve key && digest.size == hash.length)
  let seed := key ++ (← bits2octets curve digest)
  let mut v : ByteArray := ⟨Array.replicate hash.length 1⟩
  let mut k : ByteArray := ⟨Array.replicate hash.length 0⟩
  for separator in [(0 : UInt8), 1] do
    k ← hmac hash k (v.push separator ++ seed)
    v ← hmac hash k v
  rfc6979Loop curve key digest k v

/-- The nonce that produced the successful RFC 6979 signature. -/
def rfc6979Nonce (curve : HaclStar.ECDSA.Curve) (privateKey digest : ByteArray) :
    Option ByteArray :=
  (rfc6979Sign curve privateKey digest).map (·.nonce)

/-- Minimal unsigned INTEGER representation with DER's positive sign padding.
The checked public encoder below rejects zero/out-of-range native scalars. -/
def rawInteger (scalar : ByteArray) : ByteArray := Id.run do
  let mut first := 0
  for i in [:scalar.size] do
    if scalar[i]! != 0 then
      first := i
      break
    first := i + 1
  let trimmed := if first == scalar.size then ByteArray.empty.push 0
    else scalar.extract first scalar.size
  let value := if trimmed[0]! ≥ 128 then (ByteArray.empty.push 0) ++ trimmed else trimmed
  return (ByteArray.empty.push 2 |>.push value.size.toUInt8) ++ value

/-- Curve-bounded signatures need at most a one-octet DER long-form length.
P-521's SEQUENCE crosses 127 bytes, while each INTEGER remains short-form. -/
def rawECDSASignature (curve : HaclStar.ECDSA.Curve) (raw : ByteArray) : ByteArray :=
  let width := curve.scalarBytes
  let body := rawInteger (raw.extract 0 width) ++ rawInteger (raw.extract width (2 * width))
  let header := if body.size < 128 then ByteArray.empty.push 0x30 |>.push body.size.toUInt8
    else ByteArray.empty.push 0x30 |>.push 0x81 |>.push body.size.toUInt8
  header ++ body

def rawP256Signature (raw : ByteArray) : ByteArray := rawECDSASignature .p256 raw

/-- Publish only exact scalar-preserving canonical DER accepted by the actual
verifier parser. Bounds cover each supported curve, including P-521 long-form. -/
def encodeECDSASignature (curve : HaclStar.ECDSA.Curve) (raw : ByteArray) : Except String ByteArray := do
  unless raw.size == 2 * curve.scalarBytes do
    throw s!"{curve.name} signature must contain {2 * curve.scalarBytes} scalar bytes"
  let encoded := rawECDSASignature curve raw
  unless encoded.size ≤ curve.derBound do
    throw s!"{curve.name} DER signature exceeds {curve.derBound} bytes"
  let (r, s) ← TLS13.X509.Signature.parseECDSASignature curve encoded
  unless r == raw.extract 0 curve.scalarBytes && s == raw.extract curve.scalarBytes (2 * curve.scalarBytes) do
    throw s!"{curve.name} DER signature changed its scalar values"
  return encoded

/-- Encode native fixed-width r||s as ECDSA-Sig-Value. The existing strict
parser validates scalar ranges and the canonical DER result before publication;
this also checks the primitive's claimed output shape at the Lean boundary. -/
def encodeP256Signature (raw : ByteArray) : Except String ByteArray :=
  encodeECDSASignature .p256 raw

def signECDSA (curve : HaclStar.ECDSA.Curve) (key content : ByteArray)
    (entropy : Entropy) : Except String ByteArray := do
  let hash := curve.signingHash
  let digest := hash.digest content
  unless digest.size == hash.length do throw s!"{curve.name} signing digest has invalid width"
  if curve = .p256 then
    let some nonce := entropy.nonce.orElse (fun _ => rfc6979Nonce curve key digest)
      | throw s!"{curve.name} deterministic nonce generation failed"
    unless HaclStar.ECDSA.validScalar curve nonce && validNonce nonce do
      throw s!"{curve.name} signing nonce is not a valid scalar"
    let some raw := HaclStar.Signature.ecdsaP256Sha256Sign key content nonce
      | throw s!"{curve.name} signing failed"
    return ← encodeECDSASignature curve raw
  match entropy.nonce with
  | some nonce =>
    unless HaclStar.ECDSA.validScalar curve nonce do
      throw s!"{curve.name} signing nonce is not a valid scalar"
    let some raw := HaclStar.ECDSA.signDigest curve key digest nonce
      | throw s!"{curve.name} signing failed"
    encodeECDSASignature curve raw
  | none =>
    let some signed := rfc6979Sign curve key digest
      | throw s!"{curve.name} deterministic signing failed"
    encodeECDSASignature curve signed.raw

/-- Sign the complete TLS CertificateVerify content. P-256 uses SHA-256
internally even when that content contains a SHA-384 transcript digest.
Private inputs are borrowed by the primitives. -/
def signRaw (key : Key) (scheme : Scheme) (content : ByteArray)
    (entropy : Entropy) (allowWeakRSA : Bool := false) : Except String ByteArray := do
  match key with
  | .p224 _ => throw "P-224 is not supported for TLS 1.3 CertificateVerify"
  | .ed25519 seed =>
    let signature := HaclStar.Signature.ed25519Sign seed content
    unless signature.size == 64 do throw "Ed25519 signing failed"
    pure signature
  | .p256 scalar => signECDSA .p256 scalar content entropy
  | .p384 scalar => signECDSA .p384 scalar content entropy
  | .p521 scalar => signECDSA .p521 scalar content entropy
  | .rsa material =>
    let bits := rsaBits material
    unless bits ≤ TLS13.X509.RSA.maxRSABits && (allowWeakRSA || bits ≥ TLS13.X509.RSA.minRSABits) do
      throw s!"RSA signing key size of {bits} bits is outside the allowed range"
    let some hash := scheme.rsaHash? | throw "RSA signing requires PSS"
    unless material.pssDigestBytes?.all (· == hash.length) do
      throw "RSA signing hash violates private key PSS restrictions"
    let some pool := entropy.nonce | throw "RSA signing requires a salt pool"
    unless pool.size == 64 do throw "RSA salt pool must contain 64 bytes"
    let some blind := entropy.blind | throw "RSA signing requires explicit blinding"
    let salt := pool.extract 0 hash.length
    let encoded ← TLS13.X509.RSA.encodePSS hash (hash.digest content) salt (bits - 1)
    let input ← TLS13.X509.RSA.i2osp (TLS13.X509.RSA.os2ip encoded) material.n.size
    let some signature := HaclStar.RSA.privateOp material input blind | throw "RSA private operation failed"
    unless signature.size == material.n.size do throw "RSA signature width mismatch"
    pure signature

/-- Checked publication keeps all supported key kinds on one actual path. -/
def sign (key : Key) (scheme : Scheme) (content : ByteArray)
    (entropy : Entropy) (allowWeakRSA : Bool := false) : Except String ByteArray := do
  unless key.inputValid do throw "TLS signing key has invalid component widths"
  unless key.supports scheme do throw "TLS signing scheme is incompatible with the key"
  let signature ← signRaw key scheme content entropy allowWeakRSA
  unless signature.size ≤ key.signatureBound do throw "TLS signature width exceeds key bound"
  return signature

end Tls.Signing
