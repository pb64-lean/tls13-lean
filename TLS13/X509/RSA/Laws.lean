module

public import TLS13.X509.RSA
import all TLS13.X509.RSA

set_option backward.do.legacy true

public section
namespace TLS13.X509.RSA

private theorem bind_ok {ε α β : Type} {action : Except ε α}
    {next : α → Except ε β} {returned : β}
    (success : (action >>= next) = .ok returned) :
    ∃ value, action = .ok value ∧ next value = .ok returned := by
  cases action with
  | error error => cases success
  | ok value => exact ⟨value, rfl, success⟩

private theorem guard_ok {ε α : Type} {condition : Prop} [Decidable condition]
    {error : ε} {next : PUnit → Except ε α} {returned : α}
    (success : (if condition then (pure PUnit.unit : Except ε PUnit) >>= next
      else (throw error : Except ε PUnit) >>= next) = .ok returned) :
    condition ∧ next () = .ok returned := by
  split at success
  · exact ⟨‹_›, success⟩
  · cases success

/-- Every published PSS block carries a full-width digest and salt and passes
its actual public EMSA verifier. Native hash failures are not assumed away. -/
theorem encode_checks {hash : Hash} {digest salt encoded : ByteArray} {bits : Nat}
    (success : encodePSS hash digest salt bits = .ok encoded) :
    digest.size = hash.length ∧ salt.size = hash.length ∧
      encoded.size = (bits + 7) / 8 ∧ emsaPSS hash digest encoded bits hash.length = true := by
  unfold encodePSS at success
  simp only [pure_bind] at success
  obtain ⟨digestWidth, success⟩ := guard_ok success
  obtain ⟨saltWidth, success⟩ := guard_ok success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  split at success
  case h_2 => cases success
  obtain ⟨encodedWidth, success⟩ := guard_ok success
  obtain ⟨verified, success⟩ := guard_ok success
  cases success
  exact ⟨by simpa using digestWidth, by simpa using saltWidth,
    by simpa [pssEncodedBytes] using encodedWidth, verified⟩

theorem hash_length (hash : Hash) : hash.length = 32 ∨ hash.length = 48 ∨ hash.length = 64 := by
  cases hash <;> decide

end TLS13.X509.RSA
