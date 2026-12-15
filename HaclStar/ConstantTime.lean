module

public section

/-!
Constant-time (non-short-circuiting) equality over `ByteArray` and `String`,
with machine-checked biconditional correctness theorems. Runtime timing and
compiler preservation of the full scan remain environmental boundaries.
-/

namespace HaclStar.ConstantTime

-- Index the packed bytes directly. Projecting ByteArray.data here would
-- allocate a boxed copy of the entire array on every iteration.
@[inline] private def byteOrZero (a : ByteArray) (i : Nat) : UInt8 :=
  if h : i < a.size then a[i] else 0

private def foldXor (a b : ByteArray) : Nat → UInt8 → UInt8
  | 0, acc => acc
  | n + 1, acc =>
    foldXor a b n (acc ||| (byteOrZero a n ^^^ byteOrZero b n))

private theorem foldXor_eq_zero {a b : ByteArray} (n : Nat) :
    ∀ {acc : UInt8}, foldXor a b n acc = 0 →
      acc = 0 ∧ ∀ i, i < n → byteOrZero a i = byteOrZero b i := by
  induction n with
  | zero =>
    intro acc h
    exact ⟨h, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    intro acc h
    unfold foldXor at h
    rcases ih h with ⟨hacc, hrest⟩
    rcases UInt8.or_eq_zero_iff.mp hacc with ⟨ha, hxor⟩
    refine ⟨ha, fun i hi => ?_⟩
    cases Nat.lt_succ_iff_lt_or_eq.mp hi with
    | inl hlt => exact hrest i hlt
    | inr heq => subst heq; exact UInt8.xor_eq_zero_iff.mp hxor

private theorem foldXor_self (a : ByteArray) : ∀ n, foldXor a a n 0 = 0
  | 0 => rfl
  | n + 1 => by
    unfold foldXor
    simp [foldXor_self a n]

/-- Non-short-circuiting byte array equality over `max a.size b.size` bytes. -/
def bytesEqual (a b : ByteArray) : Bool :=
  let lenDiff : UInt8 := if a.size == b.size then 0 else 1
  foldXor a b (max a.size b.size) lenDiff == 0

theorem bytesEqual_iff (a b : ByteArray) :
    bytesEqual a b = true ↔ a = b := by
  constructor
  · intro h
    unfold bytesEqual at h
    have hz : foldXor a b (max a.size b.size) (if a.size == b.size then 0 else 1) = 0 :=
      beq_iff_eq.mp h
    rcases foldXor_eq_zero (max a.size b.size) hz with ⟨hlen, hbytes⟩
    have hsz : a.size = b.size := by
      by_cases heq : a.size = b.size
      · exact heq
      · simp [heq] at hlen
    apply ByteArray.ext_getElem hsz
    intro i ha hb
    have hlt : i < max a.size b.size := Nat.lt_of_lt_of_le ha (Nat.le_max_left _ _)
    simpa only [byteOrZero, dite_eq_left ha, dite_eq_left hb] using hbytes i hlt
  · intro h
    subst h
    unfold bytesEqual
    simp [foldXor_self]

/-- Non-short-circuiting UTF-8 string equality. -/
def stringEqual (a b : String) : Bool :=
  bytesEqual a.toByteArray b.toByteArray

theorem stringEqual_iff (a b : String) :
    stringEqual a b = true ↔ a = b := by
  unfold stringEqual
  rw [bytesEqual_iff]
  exact String.toByteArray_inj

end HaclStar.ConstantTime
