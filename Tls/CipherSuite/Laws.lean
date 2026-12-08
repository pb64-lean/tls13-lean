module

public import Tls.CipherSuite
import all Tls.CipherSuite

public section
namespace Tls.CipherSuite

/-! Kernel proofs about the selectors actually called by the TLS engine. These
establish code/selection/parameter invariants, not cryptographic correctness of
the opaque AEAD and hash primitives or correctness of native CPU observation. -/

theorem code_roundtrip (suite : CipherSuite) : ofCode? suite.code = some suite := by
  cases suite <;> rfl

theorem code_injective (left right : CipherSuite) (equal : left.code = right.code) :
    left = right := by
  have := congrArg ofCode? equal
  simpa only [code_roundtrip, Option.some.injEq] using this

private instance : LawfulBEq CipherSuite where
  rfl := by intro suite; cases suite <;> rfl
  eq_of_beq := by
    intro left right equal
    cases left <;> cases right <;> cases equal <;> rfl

theorem select_admissible (hardware : Bool) (supported : List CipherSuite)
    (offered : Array UInt16) (suite : CipherSuite)
    (selected : select hardware supported offered = some suite) :
    supported.contains suite = true ∧ offered.contains suite.code = true := by
  unfold select at selected
  have accepted := List.find?_some selected
  exact Bool.and_eq_true_iff.mp accepted

theorem select_supported (hardware : Bool) (supported : List CipherSuite)
    (offered : Array UInt16) (suite : CipherSuite)
    (selected : select hardware supported offered = some suite) : suite ∈ supported := by
  exact List.contains_iff_mem.mp (select_admissible hardware supported offered suite selected).1

theorem select_offered (hardware : Bool) (supported : List CipherSuite)
    (offered : Array UInt16) (suite : CipherSuite)
    (selected : select hardware supported offered = some suite) : suite.code ∈ offered := by
  exact Array.mem_of_contains_eq_true (select_admissible hardware supported offered suite selected).2

theorem keyLength_valid (suite : CipherSuite) : suite.keyLength = 16 ∨ suite.keyLength = 32 := by
  cases suite <;> simp [keyLength]

theorem hashLength_valid (suite : CipherSuite) : suite.hash.length = 32 ∨ suite.hash.length = 48 := by
  cases suite <;> simp [hash, TLS13.KeySchedule.Hash.length]

theorem parameters_exact (suite : CipherSuite) :
    (suite = .aes128GcmSha256 ∧ suite.keyLength = 16 ∧ suite.hash = .sha256) ∨
    (suite = .aes256GcmSha384 ∧ suite.keyLength = 32 ∧ suite.hash = .sha384) ∨
    (suite = .chacha20Poly1305Sha256 ∧ suite.keyLength = 32 ∧ suite.hash = .sha256) := by
  cases suite <;> simp [keyLength, hash]

theorem aesHint_known (value : UInt16) (hint : aesHint value = true) : knownCode value = true := by
  simp only [aesHint, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at hint
  rcases hint with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Tls.CipherSuite
