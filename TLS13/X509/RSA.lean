module

public import HaclStar.Sha256
public import TLS13.X509.Certificate

set_option backward.do.legacy true

public section

/-!
Pure-Lean RSA signature verification and PSS encoding for SHA-256/384/512.

All operands are public, so these routines deliberately optimize for clear,
exact RFC 8017 validation rather than constant-time execution. Lean `Nat`
arithmetic uses the runtime's big-integer backend; modular exponentiation keeps
every intermediate reduced instead of constructing `signature ^ exponent`.
-/

namespace TLS13
namespace X509
namespace RSA

/-- RSA policy bounds apply to the exact bit length of the unsigned modulus. -/
def minRSABits : Nat := 2048
def maxRSABits : Nat := 8192

inductive Hash where
  | sha256 | sha384 | sha512
  deriving Repr, BEq, DecidableEq, Inhabited

def Hash.length : Hash → Nat
  | .sha256 => 32 | .sha384 => 48 | .sha512 => 64

def Hash.digest : Hash → ByteArray → ByteArray
  | .sha256 => HaclStar.sha256
  | .sha384 => HaclStar.sha384
  | .sha512 => HaclStar.sha512

inductive Scheme where
  | pkcs1v15Sha256
  | pssSha256 (saltLength : Nat)
  | pssSha384 (saltLength : Nat)
  | pssSha512 (saltLength : Nat)
  deriving Repr, BEq, DecidableEq

/-- RFC 8017 OS2IP: big-endian octets to a nonnegative integer. -/
def os2ip (bytes : ByteArray) : Nat :=
  bytes.foldl (fun value octet => value * 256 + octet.toNat) 0

/-- RFC 8017 I2OSP with an exact output length. -/
def i2osp (value size : Nat) : Except String ByteArray := do
  let mut remainder := value
  let mut output := ByteArray.mk (Array.replicate size 0)
  for offset in [0:size] do
    let index := size - offset - 1
    output := output.set! index (UInt8.ofNat (remainder % 256))
    remainder := remainder / 256
  if remainder != 0 then
    throw s!"integer does not fit in {size} octets"
  pure output

/-- Square-and-multiply modular exponentiation with reduced intermediates. -/
def modPow (base exponent modulus : Nat) : Nat := Id.run do
  if modulus == 0 then
    return 0
  let mut factor := base % modulus
  let mut power := exponent
  let mut result := 1 % modulus
  while power != 0 do
    if power % 2 == 1 then
      result := (result * factor) % modulus
    power := power >>> 1
    if power != 0 then
      factor := (factor * factor) % modulus
  return result

private def validPublicKey (key : RSAPublicKey) : Bool :=
  let modulusBits := key.modulus.log2 + 1
  minRSABits ≤ modulusBits && modulusBits ≤ maxRSABits && key.modulus % 2 == 1 &&
    key.exponent ≥ 3 && key.exponent % 2 == 1 &&
    key.exponent < key.modulus

private structure Representative where
  modulusBits : Nat
  modulusOctets : Nat
  value : Nat

/-- Apply RSAVP1 after checking the exact signature width and representative
range. -/
private def recoverRepresentative (key : RSAPublicKey) (signature : ByteArray) :
    Option Representative := do
  if !validPublicKey key then
    none
  else
    let modulusBits := key.modulus.log2 + 1
    let modulusOctets := (modulusBits + 7) / 8
    if signature.size != modulusOctets then
      none
    else
      let signatureRepresentative := os2ip signature
      if signatureRepresentative ≥ key.modulus then
        none
      else
        some {
          modulusBits
          modulusOctets
          value := modPow signatureRepresentative key.exponent key.modulus
        }

private def sha256DigestInfoPrefix : ByteArray :=
  ByteArray.mk #[
    0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01,
    0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20
  ]

/-- Construct the one canonical EMSA-PKCS1-v1_5 encoding for a SHA-256 digest.
The fixed DigestInfo includes the required NULL parameters. -/
def encodePKCS1v15Sha256 (digest : ByteArray) (encodedLength : Nat) :
    Except String ByteArray := do
  if digest.size != HaclStar.sha256DigestLen then
    throw "SHA-256 digest must contain exactly 32 bytes"
  let trailerLength := sha256DigestInfoPrefix.size + digest.size
  if encodedLength < trailerLength + 11 then
    throw "RSA modulus is too short for PKCS#1 v1.5 SHA-256"
  let paddingLength := encodedLength - trailerLength - 3
  if paddingLength < 8 then
    throw "PKCS#1 v1.5 padding must contain at least eight FF octets"
  let mut encoded := ByteArray.mk #[0x00, 0x01]
  for _ in [0:paddingLength] do
    encoded := encoded.push 0xff
  pure (((encoded.push 0x00) ++ sha256DigestInfoPrefix) ++ digest)

/-- Exact EMSA-PKCS1-v1_5 verification. No DigestInfo or padding bytes are
parsed loosely: the complete recovered block must equal the canonical block. -/
def emsaPKCS1v15Sha256 (digest encoded : ByteArray) : Bool :=
  match encodePKCS1v15Sha256 digest encoded.size with
  | .ok expected => encoded == expected
  | .error _ => false

/-- MGF1 with the same hash used for the PSS message digest. -/
def mgf1 (hash : Hash) (seed : ByteArray) (maskLength : Nat) :
    Except String ByteArray := do
  let maximumLength : Nat := 0x100000000 * hash.length
  if maskLength > maximumLength then
    throw "MGF1 mask length exceeds the four-octet counter space"
  let blockCount :=
    (maskLength + hash.length - 1) / hash.length
  let mut output := ByteArray.empty
  for counter in [0:blockCount] do
    let counterBytes ← i2osp counter 4
    let digest := hash.digest (seed ++ counterBytes)
    if digest.size != hash.length then
      throw "HACL RSA hash returned an unexpected digest length"
    output := output ++ digest
  pure (output.extract 0 maskLength)

def mgf1Sha256 := mgf1 .sha256

private def xorBytes (left right : ByteArray) : Option ByteArray := Id.run do
  if left.size != right.size then
    return none
  let mut output := ByteArray.empty
  for index in [0:left.size] do
    output := output.push (left.get! index ^^^ right.get! index)
  return some output

/-- RFC 8017 EMSA-PSS-VERIFY with the selected hash and matching MGF1.
`saltLength` is an explicit policy input; it is never inferred from the
encoded message. -/
def emsaPSS (hash : Hash)
    (digest encoded : ByteArray) (encodedBits saltLength : Nat) : Bool := Id.run do
  if digest.size != hash.length then
    return false
  let encodedLength := (encodedBits + 7) / 8
  if encoded.size != encodedLength then
    return false
  if encodedLength < hash.length + saltLength + 2 then
    return false
  if encoded.get! (encodedLength - 1) != 0xbc then
    return false

  let dataBlockLength := encodedLength - hash.length - 1
  let maskedDataBlock := encoded.extract 0 dataBlockLength
  let encodedHash :=
    encoded.extract dataBlockLength (dataBlockLength + hash.length)
  let unusedTopBits := encodedLength * 8 - encodedBits
  if unusedTopBits > 7 then
    return false
  let allowedFirstOctet := UInt8.ofNat (0xff >>> unusedTopBits)
  if maskedDataBlock.get! 0 > allowedFirstOctet then
    return false

  let some dataBlockMask :=
    (match mgf1 hash encodedHash dataBlockLength with
    | .ok mask => some mask
    | .error _ => none)
    | return false
  let some dataBlock := xorBytes maskedDataBlock dataBlockMask
    | return false
  let dataBlock :=
    dataBlock.set! 0 (dataBlock.get! 0 &&& allowedFirstOctet)
  let paddingLength :=
    encodedLength - hash.length - saltLength - 2
  for index in [0:paddingLength] do
    if dataBlock.get! index != 0 then
      return false
  if dataBlock.get! paddingLength != 0x01 then
    return false
  let salt := dataBlock.extract (paddingLength + 1) dataBlock.size
  if salt.size != saltLength then
    return false

  let eightZeros := ByteArray.mk (Array.replicate 8 0)
  let recomputedHash := hash.digest ((eightZeros ++ digest) ++ salt)
  return recomputedHash.size == hash.length &&
    recomputedHash == encodedHash

def emsaPSSSha256 := emsaPSS .sha256

/-- RFC 8017 §8.1.1 sets emBits to one less than the RSA modulus bit length. -/
def pssEncodedBytes (bits : Nat) : Nat :=
  if bits == 0 then 0 else (bits - 1 + 7) / 8

/-- TLS uses a salt of exactly the selected digest width. The final executable
verifier check makes publication conditional on the actual encoded block. -/
def encodePSS (hash : Hash) (digest salt : ByteArray) (encodedBits : Nat) :
    Except String ByteArray := do
  unless digest.size == hash.length do throw "RSA digest width mismatch"
  unless salt.size == hash.length do throw "RSA salt width mismatch"
  -- The encoder takes emBits, while scheme selection uses the modulus bit length.
  let encodedLength := pssEncodedBytes (encodedBits + 1)
  unless encodedLength ≥ hash.length * 2 + 2 do throw "RSA modulus is too short for PSS"
  let unusedTopBits := encodedLength * 8 - encodedBits
  unless unusedTopBits ≤ 7 do throw "RSA encoded bit length is invalid"
  let padding := ByteArray.mk (Array.replicate (encodedLength - hash.length * 2 - 2) 0)
  let dataBlock := padding.push 1 ++ salt
  let digestInput := ByteArray.mk (Array.replicate 8 0) ++ digest ++ salt
  let encodedHash := hash.digest digestInput
  unless encodedHash.size == hash.length do throw "RSA hash width mismatch"
  let mask ← mgf1 hash encodedHash dataBlock.size
  let some masked := xorBytes dataBlock mask | throw "RSA mask width mismatch"
  let masked := masked.set! 0 (masked.get! 0 &&& UInt8.ofNat (0xff >>> unusedTopBits))
  let encoded := (masked ++ encodedHash).push 0xbc
  unless encoded.size == encodedLength do throw "RSA encoded width mismatch"
  unless emsaPSS hash digest encoded encodedBits hash.length do
    throw "RSA PSS encoding did not verify"
  return encoded

/-- Verify an RSA signature over an already computed digest. -/
def verifyDigest
    (key : RSAPublicKey) (scheme : Scheme)
    (digest signature : ByteArray) : Bool := Id.run do
  let some representative := recoverRepresentative key signature
    | return false
  match scheme with
  | .pkcs1v15Sha256 =>
    let some encoded :=
      (match i2osp representative.value representative.modulusOctets with
      | .ok bytes => some bytes
      | .error _ => none)
      | return false
    return emsaPKCS1v15Sha256 digest encoded
  | .pssSha256 saltLength | .pssSha384 saltLength | .pssSha512 saltLength =>
    let hash := match scheme with
      | .pssSha384 _ => Hash.sha384
      | .pssSha512 _ => Hash.sha512
      | _ => Hash.sha256
    let encodedBits := representative.modulusBits - 1
    let encodedLength := (encodedBits + 7) / 8
    let some encoded :=
      (match i2osp representative.value encodedLength with
      | .ok bytes => some bytes
      | .error _ => none)
      | return false
    return emsaPSS hash digest encoded encodedBits saltLength

/-- Verify an RSA signature over `message` using its own selected hash. -/
def verify
    (key : RSAPublicKey) (scheme : Scheme)
    (message signature : ByteArray) : Bool :=
  let hash := match scheme with
    | .pssSha384 _ => Hash.sha384
    | .pssSha512 _ => Hash.sha512
    | _ => Hash.sha256
  verifyDigest key scheme (hash.digest message) signature

/-- The receiving PKCS#1 digest algorithms. SHA-1 is supplied by the caller;
this module never introduces a SHA-1 X.509 verification path. -/
inductive PeerHash where
  | sha1 | sha256 | sha384 | sha512
  deriving Repr, BEq, DecidableEq, Inhabited

def PeerHash.length : PeerHash → Nat
  | .sha1 => 20 | .sha256 => 32 | .sha384 => 48 | .sha512 => 64

def PeerHash.prefix : PeerHash → ByteArray
  | .sha1 => ByteArray.mk #[0x30,0x21,0x30,0x09,0x06,0x05,0x2b,0x0e,0x03,0x02,0x1a,0x05,0x00,0x04,0x14]
  | .sha256 => sha256DigestInfoPrefix
  | .sha384 => ByteArray.mk #[0x30,0x41,0x30,0x0d,0x06,0x09,0x60,0x86,0x48,0x01,0x65,0x03,0x04,0x02,0x02,0x05,0x00,0x04,0x30]
  | .sha512 => ByteArray.mk #[0x30,0x51,0x30,0x0d,0x06,0x09,0x60,0x86,0x48,0x01,0x65,0x03,0x04,0x02,0x03,0x05,0x00,0x04,0x40]

def encodePeerPKCS1 (hash : PeerHash) (digest : ByteArray) (size : Nat) : Option ByteArray :=
  if digest.size == hash.length && size ≥ hash.prefix.size + digest.size + 11 then
    some (ByteArray.mk #[0,1] ++
      ByteArray.mk (Array.replicate (size - hash.prefix.size - digest.size - 3) 0xff) ++
      ByteArray.mk #[0] ++ hash.prefix ++ digest)
  else none

/-- Peer verification checks the modulus and the signed 32-bit exponent
independently of parsing. Legacy compatibility relaxes only the lower bound. -/
def validPeerKey (key : RSAPublicKey) (allowWeakRSA : Bool := false) : Bool :=
  let modulusBits := key.modulus.log2 + 1
  (allowWeakRSA || minRSABits ≤ modulusBits) && modulusBits ≤ maxRSABits &&
    key.modulus > 1 && key.modulus % 2 == 1 &&
    key.exponent ≥ 3 && key.exponent % 2 == 1 && key.exponent ≤ 0x7fffffff

def verifyPeerPKCS1 (key : RSAPublicKey) (hash : PeerHash)
    (digest signature : ByteArray) (allowWeakRSA : Bool := false) : Bool :=
  if !validPeerKey key allowWeakRSA then false else
  let size := (key.modulus.log2 + 8) / 8
  if signature.size != size || os2ip signature ≥ key.modulus then false else
  match encodePeerPKCS1 hash digest size,
      i2osp (modPow (os2ip signature) key.exponent key.modulus) size with
  | some expected, .ok actual => actual == expected
  | _, _ => false

def verifyPeerPSS (key : RSAPublicKey) (hash : Hash)
    (digest signature : ByteArray) (allowWeakRSA : Bool := false) : Bool :=
  if !validPeerKey key allowWeakRSA then false else
  let bits := key.modulus.log2
  if signature.size != (bits + 8) / 8 || os2ip signature ≥ key.modulus then false else
  match i2osp (modPow (os2ip signature) key.exponent key.modulus) ((bits + 7) / 8) with
  | .ok encoded => emsaPSS hash digest encoded bits hash.length
  | .error _ => false

theorem verifyPeerPSS_guard {key : RSAPublicKey} {hash : Hash} {digest signature : ByteArray}
    {allowWeakRSA : Bool}
    (verified : verifyPeerPSS key hash digest signature allowWeakRSA = true) :
    validPeerKey key allowWeakRSA = true := by
  unfold verifyPeerPSS at verified
  split at verified
  · cases verified
  · simpa using ‹¬ (!validPeerKey key allowWeakRSA) = true›

theorem verifyPeerPSS_source {key : RSAPublicKey} {hash : Hash} {digest signature : ByteArray}
    {allowWeakRSA : Bool}
    (verified : verifyPeerPSS key hash digest signature allowWeakRSA = true) :
    ∃ encoded,
      i2osp (modPow (os2ip signature) key.exponent key.modulus) ((key.modulus.log2 + 7) / 8) = .ok encoded ∧
      emsaPSS hash digest encoded key.modulus.log2 hash.length = true := by
  unfold verifyPeerPSS at verified
  split at verified
  · cases verified
  · dsimp only at verified
    split at verified
    · cases verified
    · split at verified
      · rename_i encoded recovered
        exact ⟨encoded, recovered, verified⟩
      · cases verified

end RSA
end X509
end TLS13
