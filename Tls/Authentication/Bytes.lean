module

public import Tls.Client
public import Tls.Server
import all Tls.Client
import all Tls.Server
import Init.Data.Range.Lemmas
import Init.Data.List.Monadic

set_option backward.do.legacy true

public section

namespace Tls.Authentication

private theorem differences_zero (left right : ByteArray) (indices : List Nat) (initial : UInt8) :
    indices.foldl (fun different i => different ||| (left.get! i ^^^ right.get! i)) initial = 0 ↔
      initial = 0 ∧ ∀ i ∈ indices, left.get! i = right.get! i := by
  induction indices generalizing initial with
  | nil => simp
  | cons index rest ih =>
    simp only [List.foldl_cons, ih, UInt8.or_eq_zero_iff, UInt8.xor_eq_zero_iff, List.mem_cons]
    constructor
    · rintro ⟨⟨initial, head⟩, tail⟩
      exact ⟨initial, fun i member => member.elim (fun same => same ▸ head) (tail i)⟩
    · rintro ⟨initial, values⟩
      exact ⟨⟨initial, values index (.inl rfl)⟩, fun i member => values i (.inr member)⟩

theorem client_constantTimeEq_iff (left right : ByteArray) :
    Client.constantTimeEq left right = true ↔ left = right := by
  unfold Client.constantTimeEq
  split
  · rename_i different
    simp only [Bool.false_eq_true, false_iff]
    intro same
    subst right
    simp at different
  · rename_i sameSize
    have size : left.size = right.size := by simpa using sameSize
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
    simp only [beq_iff_eq, differences_zero]
    constructor
    · intro compared
      apply ByteArray.ext
      apply Array.ext size
      intro i leftBound rightBound
      have same := compared.2 i (by simp [Std.Legacy.Range.size]; exact leftBound)
      simpa only [ByteArray.get!, getElem!_pos, leftBound, rightBound] using same
    · intro same
      subst right
      exact ⟨trivial, fun _ _ => rfl⟩

theorem server_constantTimeEq_iff (left right : ByteArray) :
    Server.constantTimeEq left right = true ↔ left = right :=
  client_constantTimeEq_iff left right

end Tls.Authentication
