module

public import Tls.Client.Laws
import all Tls.Client
import all Tls.Client.Laws
import all Tls.Handshake

public section

namespace Tls.Client

/-- The exact encoded ClientHello and ephemeral public shares produced by
start. The private scalars retained for ECDHE come from the same configuration. -/
structure HelloSource (config : Config) (initial : Output) where
  hello : Handshake.Message
  p256Public : Option ByteArray
  encoded : Handshake.encodeClientHello {
    random := config.clientRandom
    x25519PublicKey := HaclStar.X25519.base config.x25519Private
    p256PublicKey := p256Public
    serverName := config.serverName
    legacySessionId := config.legacySessionId
    alpnProtocols := config.alpnProtocols } = .ok hello
  transcript : initial.state.transcript = hello.encoded
  x25519Private : initial.state.x25519Private = config.x25519Private
  p256Private : initial.state.p256Private = config.p256Private
  p256Absent : config.p256Private = none → p256Public = none
  p256Selected : ∀ privateKey, config.p256Private = some privateKey →
    HaclStar.P256.publicKey privateKey = p256Public

theorem start_hello_source {config : Config} {initial : Output}
    (accepted : start config = .ok initial) : Nonempty (HelloSource config initial) := by
  cases selected : config.p256Private with
  | none =>
      unfold start at accepted
      simp only [selected, pure_bind] at accepted
      obtain ⟨_, _, accepted⟩ := except_bind_ok_inv accepted
      obtain ⟨_, accepted⟩ := unless_ok accepted
      obtain ⟨_, accepted⟩ := unless_ok accepted
      split at accepted
      · cases accepted
      · obtain ⟨_, accepted⟩ := unless_ok accepted
        obtain ⟨hello, encoded, accepted⟩ := except_bind_ok_inv accepted
        obtain ⟨_, _, accepted⟩ := except_bind_ok_inv accepted
        cases accepted
        refine ⟨⟨hello, none, liftHandshake_ok encoded, rfl, rfl, selected.symm, fun _ => rfl, ?_⟩⟩
        intro privateKey present
        rw [selected] at present
        cases present
  | some privateKey =>
      unfold start at accepted
      simp only [selected, pure_bind] at accepted
      obtain ⟨_, _, accepted⟩ := except_bind_ok_inv accepted
      obtain ⟨_, accepted⟩ := unless_ok accepted
      obtain ⟨_, accepted⟩ := unless_ok accepted
      obtain ⟨_, accepted⟩ := unless_ok accepted
      split at accepted
      · cases accepted
      · obtain ⟨_, accepted⟩ := unless_ok accepted
        split at accepted
        · rename_i publicKey generated
          obtain ⟨_, accepted⟩ := unless_ok accepted
          obtain ⟨hello, encoded, accepted⟩ := except_bind_ok_inv accepted
          obtain ⟨_, _, accepted⟩ := except_bind_ok_inv accepted
          cases accepted
          refine ⟨⟨hello, some publicKey, liftHandshake_ok encoded,
            rfl, rfl, selected.symm, ?_, ?_⟩⟩
          · intro absent
            rw [selected] at absent
            cases absent
          · intro privateKey' present
            have equal := Option.some.inj (selected.symm.trans present)
            subst privateKey'
            exact generated
        · cases accepted

theorem HelloSource.canonical {config : Config} {initial : Output}
    (source : HelloSource config initial) :
    Handshake.frame source.hello.msgType source.hello.body = .ok source.hello :=
  Handshake.decode_canonical (Handshake.encodeClientHello_decode source.encoded)

end Tls.Client
