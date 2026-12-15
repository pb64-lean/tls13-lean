module

public section

/-! A bounded raw RSA private operation using F*-verified `Hacl_Bignum64`
arithmetic. The caller supplies the blinding value and handles padding,
signature-hash selection, key validation and salt acquisition in Lean.
Private components intentionally have no `Repr` instance. -/

namespace HaclStar.RSA

/-- Existing X.509 modulus INTEGER storage limit. An unsigned positive value
can occupy all 1025 bytes; this is not an exact 8192-bit modulus restriction. -/
def maxBytes : Nat := 1025

/-- Two-prime CRT parameters, independently retained from the stored exponent.
Fields use minimal unsigned big-endian byte encodings. -/
structure CRT where
  p : ByteArray
  q : ByteArray
  dp : ByteArray
  dq : ByteArray
  qInv : ByteArray

/-- The source distinguishes two-prime CRT from its legacy raw-exponent path.
In CRT mode `d` is retained for source validation, but never used to recover a
failed CRT computation. Fields use minimal unsigned big-endian encodings. -/
structure Key where
  n : ByteArray
  e : ByteArray
  d : ByteArray
  crt : Option CRT := none
  /-- A restricted PSS key fixes the SHA-2 digest width. TLS signers enforce
  this metadata when selecting a scheme, before the raw private operation. -/
  pssDigestBytes? : Option Nat := none

namespace Native

/-- Ten borrowed byte arrays; no IO world, entropy source or retained context.
All-empty CRT fields select raw-D mode; partially empty CRT fields fail.
Every success is checked with the public exponent before publication. -/
@[extern "tls13_rsa_private"]
opaque privateOp (n e d p q dp dq qInv input blind : @& ByteArray) : Option ByteArray

end Native

/-- Apply the checked private operation to one modulus-width encoded message.
The native boundary enforces positive canonical component widths, odd modulus
and public exponent (at most 31 bits), input < n, d < n, safe CRT shapes and a
public verification of the result. This does not replace full source-compatible
key validation. `blind` must be a fresh independent uniform invertible value
1 < r < n, encoded at modulus width. Its range and invertibility are checked
again in C. Both blinded and final public images are checked before return.
No hidden random bytes are consumed. -/
def privateOp (key : Key) (input blind : ByteArray) : Option ByteArray := do
  if 0 < key.n.size ∧ key.n.size ≤ maxBytes ∧
      input.size = key.n.size ∧ blind.size = key.n.size then
    let output ← (match key.crt with
      | none => Native.privateOp key.n key.e key.d .empty .empty .empty .empty .empty input blind
      | some crt =>
        -- The all-empty native sentinel is reserved for `none`.
        if 0 < crt.p.size ∧ 0 < crt.q.size ∧ 0 < crt.dp.size ∧ 0 < crt.dq.size ∧
            0 < crt.qInv.size then
          Native.privateOp key.n key.e key.d crt.p crt.q crt.dp crt.dq crt.qInv input blind
        else none)
    if output.size = key.n.size then some output else none
  else none

/-- Native success alone is insufficient: the executable wrapper checks the
published signature width. -/
theorem privateOp_width (key : Key) (input blind output : ByteArray)
    (success : privateOp key input blind = some output) : output.size = key.n.size := by
  unfold privateOp at success
  split at success
  · obtain ⟨candidate, _, checked⟩ := Option.bind_eq_some_iff.mp success
    split at checked
    · rename_i width
      cases checked
      exact width
    · contradiction
  · contradiction

/-- No successful call can exceed the bounded modulus/input/blinding widths. -/
theorem privateOp_input_bound (key : Key) (input blind output : ByteArray)
    (success : privateOp key input blind = some output) :
    0 < key.n.size ∧ key.n.size ≤ maxBytes ∧
      input.size = key.n.size ∧ blind.size = key.n.size := by
  unfold privateOp at success
  split at success
  · assumption
  · contradiction

end HaclStar.RSA
