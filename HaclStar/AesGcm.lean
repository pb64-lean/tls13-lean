module

public section

namespace HaclStar.AesGcm

/-! AES-128-GCM and AES-256-GCM for TLS records. The native primitive selects
HACL*/Vale on capable x86_64 CPUs and BearSSL's constant-time portable backend
elsewhere. A sealed record carries the ciphertext followed by its 16-byte tag. -/

inductive KeySize where
  | aes128 | aes256
  deriving BEq, DecidableEq, Repr, Inhabited

def KeySize.bytes : KeySize → Nat | .aes128 => 16 | .aes256 => 32
def KeySize.id : KeySize → UInt8 | .aes128 => 0 | .aes256 => 1

inductive Error where
  | invalidParameters | inputTooLarge | nativeFailure | notAuthentic
  deriving BEq, Repr

def maxPlaintextBytes : Nat := 16640
def maxAadBytes : Nat := 65535
def tagBytes : Nat := 16

@[extern "tls13_aes_gcm_seal"]
opaque rawSeal (size : UInt8) (key nonce aad input : @& ByteArray) : ByteArray
@[extern "tls13_aes_gcm_open"]
opaque rawOpen (size : UInt8) (key nonce aad input : @& ByteArray) : Option ByteArray

/-- Raw CPU flags for AES and carry-less multiplication (bits 0 and 1),
with SSE4.1 and SSSE3 in bits 2 and 3 on x86_64. Only x86_64 Vale can
accelerate AES-GCM in this build. ARM64 uses portable BearSSL even when
AES and PMULL are present. Forced scalar builds also report raw flags. -/
@[extern "tls13_hardware_features"]
opaque hardwareFeatures : IO UInt8

def «seal» (size : KeySize) (key nonce aad plaintext : ByteArray) : Except Error ByteArray :=
  if key.size != size.bytes || nonce.size != 12 || aad.size > maxAadBytes ||
      plaintext.size > maxPlaintextBytes then .error .invalidParameters
  else
    let output := rawSeal size.id key nonce aad plaintext
    if output.size = plaintext.size + tagBytes then .ok output else .error .nativeFailure

def «open» (size : KeySize) (key nonce aad ciphertext : ByteArray) : Except Error ByteArray :=
  if key.size != size.bytes || nonce.size != 12 || aad.size > maxAadBytes ||
      ciphertext.size < tagBytes || ciphertext.size > maxPlaintextBytes + tagBytes then
    .error .invalidParameters
  else match rawOpen size.id key nonce aad ciphertext with
    | none => .error .notAuthentic
    | some output =>
      if output.size + tagBytes = ciphertext.size then .ok output else .error .nativeFailure

/-- An empty result cannot pass the TLS record layer's authenticated-output
length check. No failed native encryption is published as a record. -/
def encrypt (size : KeySize) (key nonce aad plaintext : ByteArray) : ByteArray :=
  («seal» size key nonce aad plaintext).toOption.getD ByteArray.empty

def decrypt (size : KeySize) (key nonce aad ciphertext : ByteArray) : Option ByteArray :=
  («open» size key nonce aad ciphertext).toOption

theorem seal_size {size key nonce aad plaintext output}
    (h : «seal» size key nonce aad plaintext = .ok output) :
    output.size = plaintext.size + tagBytes := by
  unfold «seal» at h
  split at h
  next => cases h
  next => dsimp only at h; split at h <;> simp_all

theorem seal_inputs {size key nonce aad plaintext output}
    (h : «seal» size key nonce aad plaintext = .ok output) :
    key.size = size.bytes ∧ nonce.size = 12 ∧ aad.size ≤ maxAadBytes ∧
      plaintext.size ≤ maxPlaintextBytes := by
  unfold «seal» at h
  split at h
  next => cases h
  next valid => simpa only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
      decide_eq_false_iff_not, Nat.not_lt, and_assoc] using valid

theorem open_size {size key nonce aad ciphertext output}
    (h : «open» size key nonce aad ciphertext = .ok output) :
    output.size + tagBytes = ciphertext.size := by
  unfold «open» at h
  split at h
  next => cases h
  next => split at h
          next => cases h
          next => split at h <;> simp_all

end HaclStar.AesGcm
