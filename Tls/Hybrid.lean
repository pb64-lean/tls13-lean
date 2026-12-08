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
    pure (kem.ciphertext ++ model.x25519Base privateKey, kem.sharedSecret ++ x)

def decapsulate (model : HaclStar.Model) (privateKey kemPrivate server : ByteArray) :
    Option ByteArray := do
  if server.size != 1120 then none else do
    let x ← model.x25519 privateKey (server.extract 1088 server.size)
    let kem ← model.mlkemDecapsulate kemPrivate (server.extract 0 1088)
    pure (kem ++ x)

theorem encapsulate_source {model : HaclStar.Model} {privateKey coins client publicShare shared : ByteArray}
    (called : encapsulate model privateKey coins client = some (publicShare, shared)) :
    client.size = 1216 ∧ ∃ x kem,
      model.x25519 privateKey (client.extract 1184 client.size) = some x ∧
      model.mlkemEncapsulate (client.extract 0 1184) coins = some kem ∧
      publicShare = kem.ciphertext ++ model.x25519Base privateKey ∧ shared = kem.sharedSecret ++ x := by
  unfold encapsulate at called
  split at called
  · cases called
  · rename_i width
    obtain ⟨x, exchanged, called⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨kem, encapsulated, called⟩ := Option.bind_eq_some_iff.mp called
    cases called
    exact ⟨by simpa using width, x, kem, exchanged, encapsulated, rfl, rfl⟩

theorem decapsulate_source {model : HaclStar.Model} {privateKey kemPrivate server shared : ByteArray}
    (called : decapsulate model privateKey kemPrivate server = some shared) :
    server.size = 1120 ∧ ∃ x kem,
      model.x25519 privateKey (server.extract 1088 server.size) = some x ∧
      model.mlkemDecapsulate kemPrivate (server.extract 0 1088) = some kem ∧ shared = kem ++ x := by
  unfold decapsulate at called
  split at called
  · cases called
  · rename_i width
    obtain ⟨x, exchanged, called⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨kem, decapsulated, called⟩ := Option.bind_eq_some_iff.mp called
    cases called
    exact ⟨by simpa using width, x, kem, exchanged, decapsulated, rfl⟩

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
