module

public import HaclStar.Model
import all HaclStar.Model

public section

namespace Tls.Hybrid

/-- The fixed TLS X25519MLKEM768 client contribution. The same X25519 scalar
also supplies the classical fallback offer, matching the reference client. -/
def clientShare (model : HaclStar.Model) (privateKey : ByteArray)
    (keys : HaclStar.MLKEM768.KeyPair) : ByteArray :=
  keys.publicKey ++ model.x25519Base privateKey

/-- X25519 is validated before encapsulating, as in the reference server.
All entropy is explicit; this operation never obtains process-global randomness. -/
def encapsulate (model : HaclStar.Model) (privateKey coins client : ByteArray) :
    Option (ByteArray × ByteArray) := do
  if client.size != 1216 then none else do
    let x ← model.x25519 privateKey (client.extract 1184 client.size)
    let kem ← model.mlkemEncapsulate (client.extract 0 1184) coins
    if kem.sharedSecret.size == 32 && x.size == 32 then
      pure (kem.ciphertext ++ model.x25519Base privateKey, kem.sharedSecret ++ x)
    else none

def decapsulate (model : HaclStar.Model) (privateKey kemPrivate server : ByteArray) :
    Option ByteArray := do
  if server.size != 1120 then none else do
    let x ← model.x25519 privateKey (server.extract 1088 server.size)
    let kem ← model.mlkemDecapsulate kemPrivate (server.extract 0 1088)
    if kem.size == 32 && x.size == 32 then pure (kem ++ x) else none

theorem encapsulate_source {model : HaclStar.Model} {privateKey coins client publicShare shared : ByteArray}
    (called : encapsulate model privateKey coins client = some (publicShare, shared)) :
    client.size = 1216 ∧ ∃ x kem,
      model.x25519 privateKey (client.extract 1184 client.size) = some x ∧
      model.mlkemEncapsulate (client.extract 0 1184) coins = some kem ∧
      publicShare = kem.ciphertext ++ model.x25519Base privateKey ∧
      shared = kem.sharedSecret ++ x ∧ kem.sharedSecret.size = 32 ∧ x.size = 32 := by
  unfold encapsulate at called
  split at called
  · cases called
  · rename_i width
    obtain ⟨x, exchanged, called⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨kem, encapsulated, called⟩ := Option.bind_eq_some_iff.mp called
    split at called
    · rename_i sizes
      cases called
      exact ⟨by simpa using width, x, kem, exchanged, encapsulated, rfl, rfl, by simpa using sizes⟩
    · cases called

theorem decapsulate_source {model : HaclStar.Model} {privateKey kemPrivate server shared : ByteArray}
    (called : decapsulate model privateKey kemPrivate server = some shared) :
    server.size = 1120 ∧ ∃ x kem,
      model.x25519 privateKey (server.extract 1088 server.size) = some x ∧
      model.mlkemDecapsulate kemPrivate (server.extract 0 1088) = some kem ∧
      shared = kem ++ x ∧ kem.size = 32 ∧ x.size = 32 := by
  unfold decapsulate at called
  split at called
  · cases called
  · rename_i width
    obtain ⟨x, exchanged, called⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨kem, decapsulated, called⟩ := Option.bind_eq_some_iff.mp called
    split at called
    · rename_i sizes
      cases called
      exact ⟨by simpa using width, x, kem, exchanged, decapsulated, rfl, by simpa using sizes⟩
    · cases called

/-- Both native contributions have a unique, lossless representation in the
64-byte TLS shared secret. No cryptographic assumptions enter this identity. -/
theorem combiner_injective {kem₁ x₁ kem₂ x₂ : ByteArray}
    (k₁ : kem₁.size = 32) (a₁ : x₁.size = 32)
    (k₂ : kem₂.size = 32) (a₂ : x₂.size = 32) :
    kem₁ ++ x₁ = kem₂ ++ x₂ ↔ kem₁ = kem₂ ∧ x₁ = x₂ := by
  constructor
  · intro same
    have right := congrArg (fun bytes : ByteArray => bytes.extract 32 64) same
    simp only [ByteArray.extract_append_eq_right k₁.symm (show 64 = kem₁.size + x₁.size by omega),
      ByteArray.extract_append_eq_right k₂.symm (show 64 = kem₂.size + x₂.size by omega)] at right
    exact ⟨ByteArray.append_inj_left same (k₁.trans k₂.symm), right⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A predictor for the full secret from a view (e.g. transcript and coins)
and either compromised component yields a predictor for the other component
on every successful guess, using just a fixed slice of the output. Thus each
component's conditional unpredictability suffices for the concatenation.
This reduction assumes no independence and makes no claim about HKDF. -/
theorem combiner_robustness {View : Type} (predict : View → ByteArray → ByteArray) :
    ∃ recoverKem recoverX : View → ByteArray → ByteArray,
      ∀ (view : View) (kem x : ByteArray), kem.size = 32 → x.size = 32 →
        (predict view x = kem ++ x → recoverKem view x = kem) ∧
        (predict view kem = kem ++ x → recoverX view kem = x) := by
  refine ⟨fun view x => (predict view x).extract 0 32,
          fun view kem => (predict view kem).extract 32 64, ?_⟩
  intro view kem x k a
  constructor
  · intro guessed
    simp only [guessed, ByteArray.extract_append_eq_left k.symm]
  · intro guessed
    simp only [guessed, ByteArray.extract_append_eq_right k.symm (show 64 = kem.size + x.size by omega)]

theorem encapsulate_corresponds {model : HaclStar.Model} (ffi : model.Corresponds)
    (privateKey coins client : ByteArray) :
    encapsulate model privateKey coins client = encapsulate .native privateKey coins client := by
  simp only [encapsulate, ffi.x25519, ffi.x25519Base, ffi.mlkemEncapsulate, HaclStar.Model.native]

theorem decapsulate_corresponds {model : HaclStar.Model} (ffi : model.Corresponds)
    (privateKey kemPrivate server : ByteArray) :
    decapsulate model privateKey kemPrivate server = decapsulate .native privateKey kemPrivate server := by
  simp only [decapsulate, ffi.x25519, ffi.mlkemDecapsulate, HaclStar.Model.native]

/-- A directional production call. KEM encapsulation and decapsulation remain
separate witnesses; the returned secret contains the KEM bytes before X25519. -/
def SecretResult (model : HaclStar.Model) (privateKey peer shared : ByteArray) : Prop :=
  (∃ kemPrivate, decapsulate model privateKey kemPrivate peer = some shared) ∨
    (∃ coins publicShare, encapsulate model privateKey coins peer = some (publicShare, shared))

theorem SecretResult.corresponds {model : HaclStar.Model} (ffi : model.Corresponds)
    {privateKey peer shared : ByteArray} (called : SecretResult .native privateKey peer shared) :
    SecretResult model privateKey peer shared := by
  rcases called with ⟨key, called⟩ | ⟨coins, publicShare, called⟩
  · exact .inl ⟨key, by simpa only [decapsulate_corresponds ffi] using called⟩
  · exact .inr ⟨coins, publicShare, by simpa only [encapsulate_corresponds ffi] using called⟩

end Tls.Hybrid
