module

public import Tls.Client.Laws
import all Tls.Client
import all Tls.Client.Laws
import all Tls.Handshake

set_option backward.do.legacy true

public section

namespace Tls.Client

/-- The complete public offer, including configured shares deferred to CH2. -/
@[expose] def originalOffer (config : Config) (p256Public p384Public p521Public : Option ByteArray)
    (mlkemKeys : Option HaclStar.MLKEM768.KeyPair) : Handshake.ClientHelloConfig :=
  let base : Handshake.ClientHelloConfig := {
    random := config.clientRandom
    x25519PublicKey := HaclStar.X25519.base config.x25519Private
    offerX25519 := config.offerX25519
    p256PublicKey := p256Public
    p384PublicKey := p384Public
    p521PublicKey := p521Public
    hybridPublicKey := mlkemKeys.map (Hybrid.clientShare .native config.x25519Private)
    serverName := config.serverName
    legacySessionId := config.legacySessionId
    alpnProtocols := config.alpnProtocols
    cipherSuites := config.cipherSuites
    offeredKeyShareGroups := config.initialKeyShareGroups }
  { base with pskOffer := config.initialPsk base }

/-- The exact encoded ClientHello and ephemeral public shares produced by
start. The private scalars retained for ECDHE come from the same configuration. -/
structure HelloSource (config : Config) (initial : Output) where
  hello : Handshake.Message
  p256Public : Option ByteArray
  p384Public : Option ByteArray
  p521Public : Option ByteArray
  mlkemKeys : Option HaclStar.MLKEM768.KeyPair
  encoded : Handshake.encodeClientHello (originalOffer config p256Public p384Public p521Public mlkemKeys) =
    .ok hello
  retained : initial.state.initialHello? = some (originalOffer config p256Public p384Public p521Public mlkemKeys)
  offered : initial.state.offeredTicket? =
    match (originalOffer config p256Public p384Public p521Public mlkemKeys).pskOffer with
    | .identity _ => config.resumptionTicket
    | _ => none
  transcript : initial.state.transcript = hello.encoded
  x25519Private : initial.state.x25519Private = config.x25519Private
  p256Private : initial.state.p256Private = config.p256Private
  p384Private : initial.state.p384Private = config.p384Private
  p521Private : initial.state.p521Private = config.p521Private
  mlkemRetained : initial.state.mlkemKeys = mlkemKeys
  p256Absent : config.p256Private = none → p256Public = none
  p256Selected : ∀ privateKey, config.p256Private = some privateKey →
    HaclStar.P256.publicKey privateKey = p256Public
  p384Absent : config.p384Private = none → p384Public = none
  p521Absent : config.p521Private = none → p521Public = none
  p384Selected : ∀ privateKey, config.p384Private = some privateKey →
    HaclStar.ECDSA.publicKey .p384 privateKey = p384Public
  p521Selected : ∀ privateKey, config.p521Private = some privateKey →
    HaclStar.ECDSA.publicKey .p521 privateKey = p521Public
  mlkemAbsent : config.mlkemSeed = none → mlkemKeys = none
  mlkemSelected : ∀ seed, config.mlkemSeed = some seed → HaclStar.MLKEM768.keygen seed = mlkemKeys

private theorem hybridKeygen_source {seed : Option ByteArray} {keys : Option HaclStar.MLKEM768.KeyPair}
    (generated : hybridKeygen seed = .ok keys) :
    (seed = none → keys = none) ∧
    (∀ entropy, seed = some entropy → HaclStar.MLKEM768.keygen entropy = keys) := by
  cases seed with
  | none =>
    cases generated
    exact ⟨fun _ => rfl, fun _ impossible => by cases impossible⟩
  | some entropy =>
    simp only [hybridKeygen] at generated
    split at generated
    · rename_i keys called
      cases generated
      constructor
      · intro impossible; cases impossible
      · intro other equal; cases equal; exact called
    · cases generated

private theorem largerPublicKey_source {curve : HaclStar.ECDSA.Curve}
    {group : Handshake.NamedGroup} {privateKey publicKey : Option ByteArray}
    (generated : largerPublicKey curve group privateKey = .ok publicKey) :
    (privateKey = none → publicKey = none) ∧
    (∀ scalar, privateKey = some scalar → HaclStar.ECDSA.publicKey curve scalar = publicKey) := by
  cases privateKey with
  | none =>
    cases generated
    exact ⟨fun _ => rfl, fun _ impossible => by cases impossible⟩
  | some scalar =>
    simp only [largerPublicKey] at generated
    split at generated
    · rename_i output called
      cases generated
      constructor
      · intro impossible
        cases impossible
      · intro scalar' same
        cases same
        exact called
    · cases generated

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
        obtain ⟨p384, generated384, accepted⟩ := except_bind_ok_inv accepted
        obtain ⟨p521, generated521, accepted⟩ := except_bind_ok_inv accepted
        obtain ⟨keys, generatedKem, accepted⟩ := except_bind_ok_inv accepted
        obtain ⟨hello, encoded, accepted⟩ := except_bind_ok_inv accepted
        obtain ⟨_, _, accepted⟩ := except_bind_ok_inv accepted
        cases accepted
        refine ⟨⟨hello, none, p384, p521, keys, liftHandshake_ok encoded, rfl, rfl,
          rfl, rfl, selected.symm, rfl, rfl, rfl, fun _ => rfl, ?_,
          (largerPublicKey_source generated384).1, (largerPublicKey_source generated521).1,
          (largerPublicKey_source generated384).2, (largerPublicKey_source generated521).2,
          (hybridKeygen_source generatedKem).1, (hybridKeygen_source generatedKem).2⟩⟩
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
          obtain ⟨p384, generated384, accepted⟩ := except_bind_ok_inv accepted
          obtain ⟨p521, generated521, accepted⟩ := except_bind_ok_inv accepted
          obtain ⟨keys, generatedKem, accepted⟩ := except_bind_ok_inv accepted
          obtain ⟨hello, encoded, accepted⟩ := except_bind_ok_inv accepted
          obtain ⟨_, _, accepted⟩ := except_bind_ok_inv accepted
          cases accepted
          refine ⟨⟨hello, some publicKey, p384, p521, keys, liftHandshake_ok encoded, rfl, rfl,
            rfl, rfl, selected.symm, rfl, rfl, rfl, ?_, ?_,
            (largerPublicKey_source generated384).1, (largerPublicKey_source generated521).1,
            (largerPublicKey_source generated384).2, (largerPublicKey_source generated521).2,
          (hybridKeygen_source generatedKem).1, (hybridKeygen_source generatedKem).2⟩⟩
          · intro absent
            rw [selected] at absent
            cases absent
          · intro privateKey' present
            have equal := Option.some.inj (selected.symm.trans present)
            subst privateKey'
            exact generated
        · cases accepted

/-- A retained KEM keypair comes from the configured seed through the actual
bounded key-generation wrapper, which also generated the ClientHello offer. -/
theorem HelloSource.mlkem_source {config : Config} {initial : Output}
    (source : HelloSource config initial) {keys : HaclStar.MLKEM768.KeyPair}
    (retained : initial.state.mlkemKeys = some keys) :
    ∃ seed, config.mlkemSeed = some seed ∧ HaclStar.MLKEM768.keygen seed = some keys := by
  have present := source.mlkemRetained.symm.trans retained
  cases configured : config.mlkemSeed with
  | none =>
    have absent := source.mlkemAbsent configured
    rw [absent] at present
    cases present
  | some seed => exact ⟨seed, rfl, (source.mlkemSelected seed configured).trans present⟩

theorem HelloSource.canonical {config : Config} {initial : Output}
    (source : HelloSource config initial) :
    Handshake.frame source.hello.msgType source.hello.body = .ok source.hello :=
  Handshake.decode_canonical (Handshake.encodeClientHello_decode source.encoded)

end Tls.Client
