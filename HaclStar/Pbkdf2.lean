module

public section

/-!
RFC 8018 §5.2 PBKDF2-HMAC-SHA256 backed by HACL*'s verified SHA-256
implementation (with Vale SHA-NI hardware acceleration on x86_64 and automatic
portable HACL* fallback elsewhere).
-/

namespace HaclStar.Pbkdf2

/-- Deliberately redacted: errors never expose password bytes or derived key material. -/
inductive Pbkdf2Error where
  | zeroIterations
  | invalidDerivedKeyLength
  | inputTooLarge
  | derivationFailed
  deriving BEq, DecidableEq, Repr

instance : ToString Pbkdf2Error := ⟨fun err => reprStr err⟩

/-- Maximum derived key length accepted by `hmacSha256` (4096 bytes = 128 SHA-256 blocks). -/
def maxDerivedKeyLength : Nat := 4096

/-- Maximum salt byte length accepted by `hmacSha256` (leaves headroom for 64-byte ipad + 4-byte block index). -/
def maxSaltLength : Nat := (UInt32.size - 1) - 68

/-- Maximum password byte length accepted by `hmacSha256`. -/
def maxPasswordLength : Nat := UInt32.size - 1

namespace Native

/-- Raw FFI binding to HACL*-backed PBKDF2-HMAC-SHA256. Returns the empty
`ByteArray` sentinel on invalid parameters. -/
@[extern "tls13_hacl_pbkdf2_hmac_sha256"]
opaque hmacSha256 (password salt : @& ByteArray) (iterations dkLen : UInt32) : ByteArray

end Native

/-- Derive `dkLen` bytes from `password` and `salt` using RFC 8018 PBKDF2-HMAC-SHA256
with `iterations` rounds. Validates all bounds before crossing into native code and
verifies the output byte width. -/
def hmacSha256 (password salt : ByteArray) (iterations dkLen : Nat) :
    Except Pbkdf2Error ByteArray :=
  if iterations == 0 then
    .error .zeroIterations
  else if iterations > UInt32.size - 1 then
    .error .inputTooLarge
  else if dkLen == 0 || dkLen > maxDerivedKeyLength then
    .error .invalidDerivedKeyLength
  else if password.size > maxPasswordLength || salt.size > maxSaltLength then
    .error .inputTooLarge
  else
    let out := Native.hmacSha256 password salt (UInt32.ofNat iterations) (UInt32.ofNat dkLen)
    if out.size == dkLen then
      .ok out
    else
      .error .derivationFailed

theorem hmacSha256_success {password salt out : ByteArray} {iterations dkLen : Nat}
    (h : hmacSha256 password salt iterations dkLen = .ok out) :
    0 < iterations ∧
    iterations ≤ UInt32.size - 1 ∧
    0 < dkLen ∧
    dkLen ≤ maxDerivedKeyLength ∧
    password.size ≤ maxPasswordLength ∧
    salt.size ≤ maxSaltLength ∧
    out.size = dkLen ∧
    Native.hmacSha256 password salt (UInt32.ofNat iterations) (UInt32.ofNat dkLen) = out := by
  unfold hmacSha256 at h
  simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · rename_i h0 h1 h2 h3 h4
            injection h with hout
            subst hout
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h4, rfl⟩ <;> omega
          · cases h

end HaclStar.Pbkdf2
