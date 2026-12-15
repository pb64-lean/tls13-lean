module

import all Tls.Hybrid
public import Tls.Authentication.Primitives
import all Tls.Authentication.Primitives
public import Tls.Client.Authentication
public import Tls.Server.Authentication
public import Tls.Server.KeyExchangeLaws
import all HaclStar.Model
import all Tls.Client
import all Tls.Client.Laws
import all Tls.Client.Authentication
import all Tls.Record
import all Tls.Record.Laws
import all TLS13.KeySchedule
import all Tls.Server
import all Tls.Server.Authentication
import all Tls.Server.KeyExchangeLaws

set_option backward.do.legacy true

public section

namespace Tls.Authentication

/-- A finite chain of the secret-bearing HKDF calls used to derive a TLS key.
The selected suite and actual output length remain part of every operation. -/
inductive KeyDerivation where
  | seed (bytes : ByteArray) (suite : CipherSuite)
  | extractInput (salt : ByteArray) (secret : KeyDerivation)
  | extractSalt (secret : KeyDerivation) (input : ByteArray)
  | expand (secret : KeyDerivation) (info : ByteArray) (length : Nat)

@[expose] def KeyDerivation.suite : KeyDerivation → CipherSuite
  | .seed _ suite => suite
  | .extractInput _ secret | .extractSalt secret _ | .expand secret _ _ => secret.suite

def KeyDerivation.value (model : HaclStar.Model) : KeyDerivation → ByteArray
  | .seed bytes _ => bytes
  | .extractInput salt secret => model.extractFor secret.suite.hash salt (secret.value model)
  | .extractSalt secret input => model.extractFor secret.suite.hash (secret.value model) input
  | .expand secret info length => model.expandFor secret.suite.hash (secret.value model) info length.toUInt32

def KeyDerivation.root : KeyDerivation → ByteArray
  | .seed bytes _ => bytes
  | .extractInput _ secret | .extractSalt secret _ | .expand secret _ _ => secret.root

@[expose] def KeyDerivation.label (secret : KeyDerivation) (label : String) (context : ByteArray)
    (length : Nat := secret.suite.hash.length) : KeyDerivation :=
  .expand secret (TLS13.KeySchedule.hkdfLabel length label.toUTF8 context) length

/-- One actual secret-bearing primitive call, including its hash and output
width. Extract records which operand carries entropy. -/
inductive KeyOperation where
  | extractInput (hash : TLS13.KeySchedule.Hash) (salt secret : ByteArray)
  | extractSalt (hash : TLS13.KeySchedule.Hash) (secret input : ByteArray)
  | expand (hash : TLS13.KeySchedule.Hash) (secret info : ByteArray) (length : Nat)

def KeyOperation.input : KeyOperation → ByteArray
  | .extractInput _ _ secret | .extractSalt _ secret _ | .expand _ secret _ _ => secret

def KeyOperation.output (model : HaclStar.Model) : KeyOperation → ByteArray
  | .extractInput hash salt secret => model.extractFor hash salt secret
  | .extractSalt hash secret input => model.extractFor hash secret input
  | .expand hash secret info length => model.expandFor hash secret info length.toUInt32

def KeyDerivation.operations (model : HaclStar.Model) : KeyDerivation → List KeyOperation
  | .seed _ _ => []
  | .extractInput salt secret =>
      secret.operations model ++ [.extractInput secret.suite.hash salt (secret.value model)]
  | .extractSalt secret input =>
      secret.operations model ++ [.extractSalt secret.suite.hash (secret.value model) input]
  | .expand secret info length =>
      secret.operations model ++ [.expand secret.suite.hash (secret.value model) info length]

/-- The finite-run HKDF security boundary. Preservation is required only for
the selected algorithms and lengths of actual derivation calls in this trace.
FFI correspondence is a separate input, not a secrecy assertion. -/
def PrimitiveSecrecy (model : HaclStar.Model) (unknown : ByteArray → Prop)
    (operations : List KeyOperation) : Prop :=
  ∀ operation ∈ operations, unknown operation.input → unknown (operation.output model)

theorem KeyDerivation.secret {model : HaclStar.Model} {unknown : ByteArray → Prop}
    (derivation : KeyDerivation) (seed : unknown derivation.root)
    (security : PrimitiveSecrecy model unknown (derivation.operations model)) :
    unknown (derivation.value model) := by
  induction derivation with
  | seed bytes suite => exact seed
  | extractInput salt secret ih =>
      exact security (.extractInput secret.suite.hash salt (secret.value model)) (by simp [operations])
        (ih seed (fun operation member => security operation (by simp [operations, member])))
  | extractSalt secret input ih =>
      exact security (.extractSalt secret.suite.hash (secret.value model) input) (by simp [operations])
        (ih seed (fun operation member => security operation (by simp [operations, member])))
  | expand secret info length ih =>
      exact security (.expand secret.suite.hash (secret.value model) info length) (by simp [operations])
        (ih seed (fun operation member => security operation (by simp [operations, member])))

theorem KeyDerivation.value_corresponds (model : HaclStar.Model)
    (corresponds : model.Corresponds) (derivation : KeyDerivation) :
    derivation.value model = derivation.value .native := by
  induction derivation with
  | seed => rfl
  | extractInput salt secret ih =>
      simp only [value, model.extractFor_corresponds corresponds, ih,
        HaclStar.Model.extractFor_corresponds HaclStar.Model.native_corresponds]
  | extractSalt secret input ih =>
      simp only [value, model.extractFor_corresponds corresponds, ih,
        HaclStar.Model.extractFor_corresponds HaclStar.Model.native_corresponds]
  | expand secret info length ih =>
      simp only [value, model.expandFor_corresponds corresponds, ih,
        HaclStar.Model.expandFor_corresponds HaclStar.Model.native_corresponds]

/-- The shared-secret branch of the production handshake schedule. A resumed
handshake changes the extract salt through its admitted PSK, while the root
of this derivation remains the actual fresh key-exchange result. Security of
the extract operation is still an explicit finite-run premise. -/
def handshakeDerivation (shared : ByteArray) (suite : CipherSuite := .chacha20Poly1305Sha256)
    (psk : Option ByteArray := none) : KeyDerivation :=
  .extractInput
    (TLS13.KeySchedule.deriveSecretFor suite.hash
      (TLS13.KeySchedule.earlySecretFor suite.hash (psk.getD (TLS13.KeySchedule.zerosFor suite.hash))) "derived"
      (suite.hash.digest ByteArray.empty)) (.seed shared suite)

def applicationDerivation (shared transcript : ByteArray) (label : String)
    (suite : CipherSuite := .chacha20Poly1305Sha256)
    (psk : Option ByteArray := none) : KeyDerivation :=
  ((.extractSalt ((handshakeDerivation shared suite psk).label "derived"
    (suite.hash.digest ByteArray.empty)) (TLS13.KeySchedule.zerosFor suite.hash)) : KeyDerivation).label label
      (suite.hash.digest transcript)

theorem handshakeDerivation_source (shared : ByteArray) (suite : CipherSuite)
    (psk : Option ByteArray) :
    (handshakeDerivation shared suite psk).value .native =
      TLS13.KeySchedule.handshakeSecretFor suite.hash
        (TLS13.KeySchedule.earlySecretFor suite.hash
          (psk.getD (TLS13.KeySchedule.zerosFor suite.hash))) shared
        (suite.hash.digest ByteArray.empty) := by
  cases suite <;> rfl

theorem applicationDerivation_source (shared transcript : ByteArray) (label : String)
    (suite : CipherSuite) (psk : Option ByteArray) :
    (applicationDerivation shared transcript label suite psk).value .native =
      Server.applicationTrafficSecret shared transcript label suite psk := by
  cases suite <;> rfl

def trafficGeneration (initial : KeyDerivation) : Nat → KeyDerivation
  | 0 => initial
  | generation + 1 => (trafficGeneration initial generation).label "traffic upd" ByteArray.empty

def aeadKeyDerivation (secret : KeyDerivation) : KeyDerivation :=
  secret.label "key" ByteArray.empty secret.suite.keyLength

theorem trafficGeneration_root (initial : KeyDerivation) (generation : Nat) :
    (trafficGeneration initial generation).root = initial.root := by
  induction generation with
  | zero => rfl
  | succ n ih => exact ih

theorem trafficGeneration_suite (initial : KeyDerivation) (generation : Nat) :
    (trafficGeneration initial generation).suite = initial.suite := by
  induction generation with
  | zero => rfl
  | succ n ih => exact ih

/-- The selected successful byte-level key exchange. This relation says
nothing about secrecy of either party's ephemeral scalar. -/
def ClientExchange (before : Client.State) (hello : Handshake.ServerHello)
    (shared : ByteArray) : Prop :=
  match hello.selectedGroup with
  | .x25519 => HaclStar.X25519.ecdh before.x25519Private hello.keyExchange = some shared
  | .secp256r1 => ∃ privateKey, before.p256Private = some privateKey ∧
      HaclStar.P256.ecdh privateKey hello.keyExchange = some shared

  | .secp384r1 => ∃ privateKey, before.p384Private = some privateKey ∧
      HaclStar.ECDH.ecdh .p384 privateKey hello.keyExchange = some shared

  | .secp521r1 => ∃ privateKey, before.p521Private = some privateKey ∧
      HaclStar.ECDH.ecdh .p521 privateKey hello.keyExchange = some shared
  | .x25519mlkem768 => ∃ keys, before.mlkemKeys = some keys ∧
      Hybrid.decapsulate .native before.x25519Private keys.privateKey hello.keyExchange = some shared

theorem client_hello_shared {before next : Client.State} {message : Handshake.Message}
    (accepted : Client.acceptServerHello before message = .ok next) :
    ∃ hello shared,
      Handshake.parseServerHello message = .ok hello ∧ ClientExchange before hello shared ∧
      next.resumed = (before.selectedPSK hello).isSome ∧
      next.handshakeSecret? = some ((handshakeDerivation shared next.suite (before.selectedPSK hello)).value .native) ∧
      next.clientHandshakeTrafficSecret? = some (((handshakeDerivation shared next.suite (before.selectedPSK hello)).label
        "c hs traffic" (next.suite.hash.digest (before.transcript ++ message.encoded))).value .native) ∧
      next.serverHandshakeTrafficSecret? = some (((handshakeDerivation shared next.suite (before.selectedPSK hello)).label
        "s hs traffic" (next.suite.hash.digest (before.transcript ++ message.encoded))).value .native) ∧
      CipherSuite.ofCode? hello.cipherSuite = some next.suite := by
  unfold Client.acceptServerHello at accepted
  simp only [pure_bind] at accepted
  obtain ⟨_, accepted⟩ := Client.unless_ok accepted
  obtain ⟨hello, parsed, accepted⟩ := Client.except_bind_ok_inv accepted
  obtain ⟨_, _, accepted⟩ := Client.except_bind_ok_inv accepted
  split at accepted
  · rename_i suite suiteSelected
    obtain ⟨shared, exchanged, accepted⟩ := Client.except_bind_ok_inv accepted
    obtain ⟨_, accepted⟩ := Client.unless_ok accepted
    obtain ⟨_, _, accepted⟩ := Client.except_bind_ok_inv accepted
    obtain ⟨_, _, accepted⟩ := Client.except_bind_ok_inv accepted
    cases accepted
    refine ⟨hello, shared, Handshake.parseServerHello_of_detailed
      (Client.liftServerHandshake_ok parsed), ?_, rfl, rfl, rfl, rfl, suiteSelected⟩
    unfold Client.keyExchange at exchanged
    cases group : hello.selectedGroup with
    | x25519 =>
      simp only [group] at exchanged
      simp only [ClientExchange, group]
      split at exchanged
      · rename_i value called
        cases exchanged
        exact called
      · cases exchanged
    | secp256r1 | secp384r1 | secp521r1 | x25519mlkem768 =>
      simp only [group] at exchanged
      simp only [ClientExchange, group]
      split at exchanged
      · rename_i scalar selected
        split at exchanged
        · rename_i value called
          cases exchanged
          exact ⟨scalar, selected, called⟩
        · cases exchanged
      · cases exchanged
  · cases accepted


private theorem client_finished_keys {before next : Client.State}
    {message : Handshake.Message} {wire : ByteArray} {shared : ByteArray}
    {psk : Option ByteArray}
    (secret : before.handshakeSecret? = some ((handshakeDerivation shared before.suite psk).value .native))
    (completed : Client.completeServerHandshake before message = .ok (next, wire)) :
    ∃ keys, next.readKeys? = some keys ∧ next.resumed = before.resumed ∧
      Record.deriveTrafficKeys ((applicationDerivation shared
        (before.transcript ++ message.encoded) "s ap traffic" before.suite psk).value .native) before.suite = .ok keys := by
  unfold Client.completeServerHandshake at completed
  simp only [pure_bind] at completed
  obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
  obtain ⟨_, completed⟩ := Client.unless_ok completed
  obtain ⟨handshake, hs, completed⟩ := Client.except_bind_ok_inv completed
  have hsEq : handshake = (handshakeDerivation shared before.suite psk).value .native := by
    unfold Client.requireHandshakeSecret at hs
    rw [secret] at hs
    cases hs; rfl
  obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
  obtain ⟨keys, derived, completed⟩ := Client.except_bind_ok_inv completed
  have derived' := Client.liftRecord_ok derived
  rw [hsEq] at derived'
  obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
  obtain ⟨⟨_, _⟩, _, completed⟩ := Client.except_bind_ok_inv completed
  split at completed
  · cases completed
    exact ⟨keys, rfl, rfl, derived'⟩
  · obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
    cases completed
    exact ⟨keys, rfl, rfl, derived'⟩

private theorem bind_ok_inv {ε α β : Type} {result : Except ε α}
    {f : α → Except ε β} {value : β} (h : (result >>= f) = .ok value) :
    ∃ input, result = .ok input ∧ f input = .ok value := by
  cases result with
  | error error => cases h
  | ok input => exact ⟨input, rfl, h⟩

def KeyRefines (derivation : KeyDerivation) (keys : Record.TrafficKeys) : Prop :=
  keys.secret = derivation.value .native ∧
  keys.key = (aeadKeyDerivation derivation).value .native ∧ keys.suite = derivation.suite

theorem deriveTrafficKeys_refines {derivation : KeyDerivation} {keys : Record.TrafficKeys}
    (derived : Record.deriveTrafficKeys (derivation.value .native) derivation.suite = .ok keys) :
    KeyRefines derivation keys := by
  unfold Record.deriveTrafficKeys at derived
  obtain ⟨_, _, derived⟩ := bind_ok_inv derived
  unfold Record.mkTrafficKeys at derived
  split at derived
  · split at derived
    · cases derived; exact ⟨rfl, rfl, rfl⟩
    · cases derived
  · cases derived

theorem KeyRefines.opened {derivation : KeyDerivation} {keys next : Record.TrafficKeys}
    {record : Record.RawRecord} {plaintext : Record.Plaintext}
    (source : KeyRefines derivation keys)
    (opened : Record.«open» keys record = .ok (next, plaintext)) :
    KeyRefines derivation next := by
  rw [Record.open_keys opened]
  exact source

theorem KeyRefines.updated {derivation : KeyDerivation} {keys next : Record.TrafficKeys}
    (source : KeyRefines derivation keys) (updated : keys.update = .ok next) :
    KeyRefines (derivation.label "traffic upd" ByteArray.empty) next := by
  unfold Record.TrafficKeys.update at updated
  obtain ⟨secret, changed, derived⟩ := bind_ok_inv updated
  unfold Record.updateTrafficSecret at changed
  obtain ⟨_, _, changed⟩ := bind_ok_inv changed
  simp only [] at changed
  split at changed
  · cases changed
    rw [source.1, source.2.2] at derived
    exact deriveTrafficKeys_refines derived
  · cases changed

/-- The exact initial handshake behind one application receiving epoch. -/
structure ClientKeySource (config : Client.Config) (view : Client.State) where
  initial : Client.Output
  helloBefore : Client.State
  helloMessage : Handshake.Message
  helloAfter : Client.State
  hello : Handshake.ServerHello
  shared : ByteArray
  finishedBefore : Client.State
  finishedMessage : Handshake.Message
  established : Client.State
  wire : ByteArray
  following : List Handshake.Message
  started : Client.start config = .ok initial
  flight : Client.HelloFlight config initial helloBefore
  helloAccepted : Client.acceptServerHello helloBefore helloMessage = .ok helloAfter
  helloCanonical : Handshake.frame helloMessage.msgType helloMessage.body = .ok helloMessage
  helloParsed : Handshake.parseServerHello helloMessage = .ok hello
  helloSuite : CipherSuite.ofCode? hello.cipherSuite = some helloAfter.suite
  exchanged : ClientExchange helloBefore hello shared
  finishedHistory : Client.AuthenticationHistory config finishedBefore
  finishedPhase : finishedBefore.phase = .waitingServerFinished
  resumed : finishedBefore.resumed = (helloBefore.selectedPSK hello).isSome
  resumedRetained : view.resumed = finishedBefore.resumed
  handshakeSecret : finishedBefore.handshakeSecret? =
    some ((handshakeDerivation shared finishedBefore.suite (helloBefore.selectedPSK hello)).value .native)
  clientHandshakeSecret : finishedBefore.clientHandshakeTrafficSecret? = helloAfter.clientHandshakeTrafficSecret?
  serverHandshakeSecret : finishedBefore.serverHandshakeTrafficSecret? = helloAfter.serverHandshakeTrafficSecret?
  helloClientSecret : helloAfter.clientHandshakeTrafficSecret? =
    some (((handshakeDerivation shared helloAfter.suite (helloBefore.selectedPSK hello)).label "c hs traffic"
      (helloAfter.suite.hash.digest (helloBefore.transcript ++ helloMessage.encoded))).value .native)
  helloServerSecret : helloAfter.serverHandshakeTrafficSecret? =
    some (((handshakeDerivation shared helloAfter.suite (helloBefore.selectedPSK hello)).label "s hs traffic"
      (helloAfter.suite.hash.digest (helloBefore.transcript ++ helloMessage.encoded))).value .native)
  suiteRetained : finishedBefore.suite = helloAfter.suite
  finished : Client.completeServerHandshake finishedBefore finishedMessage = .ok (established, wire)
  finishedCanonical : Handshake.frame finishedMessage.msgType finishedMessage.body = .ok finishedMessage
  followingCanonical : ∀ message ∈ following,
    Handshake.frame message.msgType message.body = .ok message
  transcript : finishedBefore.transcript =
    (helloBefore.transcript ++ helloMessage.encoded) ++ Client.transcriptMessages following
  retained : view = Client.authenticationView established

/-- A successful PSK selection is bound to the configured ticket even
after a retry. Its identity index is zero and the suite hash matches. -/
theorem ClientKeySource.selected_ticket {config : Client.Config} {view : Client.State}
    (source : ClientKeySource config view) {psk : ByteArray}
    (selected : source.helloBefore.selectedPSK source.hello = some psk) :
    ∃ ticket, config.resumptionTicket = some ticket ∧
      source.helloBefore.offeredTicket? = some ticket ∧ ticket.psk = psk ∧
      source.finishedBefore.suite.hash = ticket.suite.hash ∧
      ∃ ext, source.hello.extensions.find? (·.extensionType == Handshake.preSharedKeyExtension) =
        some ext ∧ ext.data = ByteArray.mk #[0, 0] := by
  unfold Client.State.selectedPSK Client.selectedTicket at selected
  split at selected
  case isFalse => cases selected
  rename_i present
  obtain ⟨ticket, offered, value⟩ := Option.map_eq_some_iff.mp selected
  obtain ⟨ext, found⟩ := Option.isSome_iff_exists.mp
    (Array.find?_isSome.mpr (Array.any_eq_true'.mp present))
  have accepted := source.helloAccepted
  unfold Client.acceptServerHello at accepted
  simp only [pure_bind] at accepted
  obtain ⟨_, accepted⟩ := Client.unless_ok accepted
  obtain ⟨hello, parsed, accepted⟩ := Client.except_bind_ok_inv accepted
  obtain ⟨_, checked, _⟩ := Client.except_bind_ok_inv accepted
  have equal := Except.ok.inj
    ((Handshake.parseServerHello_of_detailed (Client.liftServerHandshake_ok parsed)).symm.trans
      source.helloParsed)
  subst hello
  unfold Client.checkServerHello at checked
  obtain ⟨_, identity, _⟩ := Client.except_bind_ok_inv checked
  unfold Client.checkSelectedIdentity at identity
  simp only [found, offered, source.helloSuite, Option.any_some] at identity
  obtain ⟨zero, identity⟩ := Client.unless_ok identity
  refine ⟨ticket, source.flight.offeredTicket_source offered, offered, value, ?_,
    ext, found, congrArg ByteArray.mk (eq_of_beq (show (ext.data.data == #[0, 0]) = true from zero))⟩
  rw [source.suiteRetained]
  split at identity
  · rename_i matching
    revert matching
    cases source.helloAfter.suite.hash <;> cases ticket.suite.hash <;> intro h <;> first | rfl | contradiction
  · cases identity

def ClientKeySource.initialDerivation {config : Client.Config} {view : Client.State}
    (source : ClientKeySource config view) : KeyDerivation :=
  applicationDerivation source.shared
    (source.finishedBefore.transcript ++ source.finishedMessage.encoded) "s ap traffic" source.finishedBefore.suite
    (source.helloBefore.selectedPSK source.hello)

theorem client_application_key_source {config : Client.Config} {view : Client.State}
    {keys : Record.TrafficKeys} (lineage : Client.ApplicationReadKeys config view keys) :
    ∃ source : ClientKeySource config view, ∃ generation : Nat,
      KeyRefines (trafficGeneration source.initialDerivation generation) keys := by
  induction lineage with
  | established history phase completed finishedCanonical selected retained =>
      have hello := history.hello_selection (by rw [phase]; decide) (by rw [phase]; decide)
      obtain ⟨initial, helloBefore, helloMessage, helloAfter, started, flight,
        helloAccepted, helloCanonical, hs, hc, hv, suites, sameResumed, following, followingCanonical, transcript⟩ := hello.start_origin
      obtain ⟨parsed, shared, helloParsed, exchanged, resumed, secret, clientSecret, serverSecret, helloSuite⟩ :=
        client_hello_shared helloAccepted
      have handshakeSecret := hs.trans secret
      rw [← suites] at handshakeSecret
      obtain ⟨installed, selected', kept, derived⟩ := client_finished_keys handshakeSecret completed
      have keyEq := Option.some.inj (selected'.symm.trans selected)
      subst installed
      refine ⟨⟨initial, helloBefore, helloMessage, helloAfter, parsed, shared,
        _, _, _, _, following, started, flight, helloAccepted, helloCanonical, helloParsed, helloSuite, exchanged,
        history, phase, sameResumed.trans resumed, (congrArg Client.State.resumed retained).trans kept,
        handshakeSecret, hc, hv, clientSecret, serverSecret, suites,
        completed, finishedCanonical, followingCanonical,
        transcript, retained⟩, 0, ?_⟩
      exact deriveTrafficKeys_refines derived
  | opened prior opened ih =>
      obtain ⟨source, generation, refines⟩ := ih
      exact ⟨source, generation, refines.opened opened⟩
  | updated prior updated ih =>
      obtain ⟨source, generation, refines⟩ := ih
      exact ⟨source, generation + 1, refines.updated updated⟩

theorem client_delivery_key_source {config : Client.Config} (event : Client.Delivery config) :
    ∃ source : ClientKeySource config (Client.authenticationView event.before), ∃ generation : Nat,
      KeyRefines (trafficGeneration source.initialDerivation generation) event.keys :=
  client_application_key_source event.application_read_keys

/-- A finite exchange query with both classical ephemeral scalars. For hybrid
exchanges, ownership describes the X25519 component and SecretResult retains
the separate encapsulation/decapsulation call; KEM inputs are audited separately.
Peer-public-key ownership
is part of the accepted relation; an arbitrary adversarial share is not enough
to establish secrecy of the shared result. -/
structure DhQuery where
  group : Handshake.NamedGroup
  localPrivate : ByteArray
  peerPrivate : ByteArray
  peerPublic : ByteArray
  shared : ByteArray

def DhQuery.Accepted (model : HaclStar.Model) (query : DhQuery) : Prop :=
  match query.group with
  | .x25519 => model.x25519Base query.peerPrivate = query.peerPublic ∧
      model.x25519 query.localPrivate query.peerPublic = some query.shared
  | .secp256r1 => model.p256Public query.peerPrivate = some query.peerPublic ∧
      model.p256 query.localPrivate query.peerPublic = some query.shared

  | .secp384r1 => model.ecPublic .p384 query.peerPrivate = some query.peerPublic ∧
      model.ecdh .p384 query.localPrivate query.peerPublic = some query.shared

  | .secp521r1 => model.ecPublic .p521 query.peerPrivate = some query.peerPublic ∧
      model.ecdh .p521 query.localPrivate query.peerPublic = some query.shared

  | .x25519mlkem768 =>
      (∃ kemPrefix, query.peerPublic = kemPrefix ++ model.x25519Base query.peerPrivate) ∧
      Hybrid.SecretResult model query.localPrivate query.peerPublic query.shared

/-- Finite-execution exchange secrecy (including the hybrid combiner) for the
paired, independently generated secret
ephemerals in this finite execution. No claim is made for attacker-owned peer
scalars or for reused/dependent ephemeral inputs. -/
def DhSecrecy (model : HaclStar.Model) (unknown : ByteArray → Prop)
    (independent : ByteArray → ByteArray → Prop) (queries : List DhQuery) : Prop :=
  ∀ query ∈ queries, query.Accepted model →
    independent query.localPrivate query.peerPrivate →
    unknown query.localPrivate → unknown query.peerPrivate → unknown query.shared

def PeerEphemeralPublic (model : HaclStar.Model) (group : Handshake.NamedGroup)
    (privateKey publicKey : ByteArray) : Prop :=
  match group with
  | .x25519 => model.x25519Base privateKey = publicKey
  | .secp256r1 => model.p256Public privateKey = some publicKey

  | .secp384r1 => model.ecPublic .p384 privateKey = some publicKey

  | .secp521r1 => model.ecPublic .p521 privateKey = some publicKey
  | .x25519mlkem768 => ∃ kemPrefix, publicKey = kemPrefix ++ model.x25519Base privateKey

def ClientKeySource.dhQuery {config : Client.Config} {view : Client.State}
    (source : ClientKeySource config view) (peerPrivate : ByteArray) : DhQuery where
  group := source.hello.selectedGroup
  localPrivate := match source.hello.selectedGroup with
    | .x25519 => source.helloBefore.x25519Private
    | .secp256r1 => source.helloBefore.p256Private.getD ByteArray.empty
    | .secp384r1 => source.helloBefore.p384Private.getD ByteArray.empty
    | .secp521r1 => source.helloBefore.p521Private.getD ByteArray.empty
    | .x25519mlkem768 => source.helloBefore.x25519Private
  peerPrivate := peerPrivate
  peerPublic := source.hello.keyExchange
  shared := source.shared

theorem ClientKeySource.dhQuery_accepted {model : HaclStar.Model}
    {config : Client.Config} {view : Client.State} (corresponds : model.Corresponds)
    (source : ClientKeySource config view) (peerPrivate : ByteArray)
    (peer : PeerEphemeralPublic model source.hello.selectedGroup peerPrivate source.hello.keyExchange) :
    (source.dhQuery peerPrivate).Accepted model := by
  have exchanged := source.exchanged
  cases group : source.hello.selectedGroup with
  | x25519 =>
      simp only [ClientExchange, group] at exchanged
      simp only [dhQuery, DhQuery.Accepted, PeerEphemeralPublic, group] at peer ⊢
      exact ⟨peer, by simpa only [corresponds.x25519] using exchanged⟩
  | secp256r1 =>
      simp only [ClientExchange, group] at exchanged
      obtain ⟨privateKey, selected, exchanged⟩ := exchanged
      simp only [dhQuery, DhQuery.Accepted, PeerEphemeralPublic, group] at peer ⊢
      exact ⟨peer, by simpa only [selected, Option.getD_some,
        corresponds.p256] using exchanged⟩

  | secp384r1 =>
      simp only [ClientExchange, group] at exchanged
      obtain ⟨privateKey, selected, exchanged⟩ := exchanged
      simp only [dhQuery, DhQuery.Accepted, PeerEphemeralPublic, group] at peer ⊢
      exact ⟨peer, by simpa only [selected, Option.getD_some,
        corresponds.ecdh] using exchanged⟩

  | secp521r1 =>
      simp only [ClientExchange, group] at exchanged
      obtain ⟨privateKey, selected, exchanged⟩ := exchanged
      simp only [dhQuery, DhQuery.Accepted, PeerEphemeralPublic, group] at peer ⊢
      exact ⟨peer, by simpa only [selected, Option.getD_some,
        corresponds.ecdh] using exchanged⟩

  | x25519mlkem768 =>
      simp only [ClientExchange, group] at exchanged
      obtain ⟨keys, selected, exchanged⟩ := exchanged
      simp only [dhQuery, DhQuery.Accepted, PeerEphemeralPublic, group] at peer ⊢
      exact ⟨peer, .inl ⟨keys.privateKey,
        by simpa only [Hybrid.decapsulate_corresponds corresponds] using exchanged⟩⟩

/-- Secrecy of an executable derived key follows from a paired secret DH seed
and the finite HKDF calls for that key, separately from FFI correspondence. -/
theorem KeyRefines.secret_key {model : HaclStar.Model} {unknown : ByteArray → Prop}
    {derivation : KeyDerivation} {keys : Record.TrafficKeys}
    (corresponds : model.Corresponds) (refines : KeyRefines derivation keys)
    (seed : unknown derivation.root)
    (security : PrimitiveSecrecy model unknown ((aeadKeyDerivation derivation).operations model)) :
    unknown keys.key := by
  rw [refines.2.1, ← KeyDerivation.value_corresponds model corresponds]
  exact (aeadKeyDerivation derivation).secret seed security

theorem client_key_secret {model : HaclStar.Model} {unknown : ByteArray → Prop}
    {config : Client.Config} {view : Client.State} {keys : Record.TrafficKeys}
    (corresponds : model.Corresponds) (source : ClientKeySource config view) (generation : Nat)
    (refines : KeyRefines (trafficGeneration source.initialDerivation generation) keys)
    (shared : unknown source.shared)
    (security : PrimitiveSecrecy model unknown
      ((aeadKeyDerivation (trafficGeneration source.initialDerivation generation)).operations model)) :
    unknown keys.key := by
  apply KeyRefines.secret_key corresponds refines ?_ security
  rw [trafficGeneration_root]
  exact shared

theorem client_key_secret_of_dh {model : HaclStar.Model} {unknown : ByteArray → Prop}
    {independent : ByteArray → ByteArray → Prop} {queries : List DhQuery}
    {config : Client.Config} {view : Client.State} {keys : Record.TrafficKeys}
    (corresponds : model.Corresponds) (source : ClientKeySource config view) (generation : Nat)
    (refines : KeyRefines (trafficGeneration source.initialDerivation generation) keys)
    (peerPrivate : ByteArray)
    (peer : PeerEphemeralPublic model source.hello.selectedGroup peerPrivate source.hello.keyExchange)
    (queried : source.dhQuery peerPrivate ∈ queries)
    (dh : DhSecrecy model unknown independent queries)
    (fresh : independent (source.dhQuery peerPrivate).localPrivate peerPrivate)
    (localSecret : unknown (source.dhQuery peerPrivate).localPrivate)
    (peerSecret : unknown peerPrivate)
    (hkdf : PrimitiveSecrecy model unknown
      ((aeadKeyDerivation (trafficGeneration source.initialDerivation generation)).operations model)) :
    unknown keys.key := by
  apply client_key_secret corresponds source generation refines ?_ hkdf
  exact dh (source.dhQuery peerPrivate) queried
    (source.dhQuery_accepted corresponds peerPrivate peer) fresh localSecret peerSecret

private theorem server_finished_pending {before next : Server.State}
    {message : Handshake.Message}
    (finished : Server.acceptClientFinished before message = .ok next) :
    before.clientApplicationKeys? = next.readKeys? := by
  cases Server.Authentication.acceptClientFinished_checks finished with
  | checked _ _ _ pending _ => exact pending

/-- A server receiving epoch, traced to its original ClientHello flight and
the subsequent client Finished that installed the pending application keys. -/
structure ServerKeySource (config : Server.Config) (session : Server.Authentication.View) where
  helloOriginal : Server.State
  helloBefore : Server.State
  helloAfter : Server.State
  hello : Handshake.ClientHello
  group : Handshake.NamedGroup
  transcriptPrefix : ByteArray
  helloWire : ByteArray
  publicShare : ByteArray
  shared : ByteArray
  transcript : ByteArray
  psk : Option ByteArray
  finishedBefore : Server.State
  finishedMessage : Handshake.Message
  established : Server.State
  initialKeys : Record.TrafficKeys
  helloHistory : Server.Authentication.History (Server.start config) helloOriginal
  helloPrepared : helloBefore = {helloOriginal with suite := helloBefore.suite}
  helloCompleted : Server.completeSelectedClientHello helloBefore hello group transcriptPrefix = .ok (helloAfter, helloWire)
  helloContext : Server.Authentication.HelloContext helloOriginal hello transcriptPrefix
  exchanged : Server.ExchangeChecked helloBefore hello group publicShare shared
  pskSelected : Server.SelectedPSK helloBefore hello psk
  pending : helloAfter.clientApplicationKeys? = some initialKeys
  initialDerived : Record.deriveTrafficKeys
    (Server.applicationTrafficSecret shared transcript "c ap traffic" helloBefore.suite psk) helloBefore.suite = .ok initialKeys
  finishedHistory : Server.Authentication.History (Server.start config) finishedBefore
  finishedPhase : finishedBefore.phase = .waitingClientFinished
  finished : Server.acceptClientFinished finishedBefore finishedMessage = .ok established
  finishedCanonical : Handshake.frame finishedMessage.msgType finishedMessage.body = .ok finishedMessage
  selected : finishedBefore.clientApplicationKeys? = some initialKeys
  retained : session = Server.Authentication.view established

def ServerKeySource.initialDerivation {config : Server.Config} {session : Server.Authentication.View}
    (source : ServerKeySource config session) : KeyDerivation :=
  applicationDerivation source.shared source.transcript "c ap traffic" source.helloBefore.suite source.psk

theorem server_application_key_source {config : Server.Config} {session : Server.Authentication.View}
    {keys : Record.TrafficKeys} (lineage : Server.Authentication.ApplicationReadKeys config session keys) :
    ∃ source : ServerKeySource config session, ∃ generation : Nat,
      KeyRefines (trafficGeneration source.initialDerivation generation) keys := by
  induction lineage with
  | established history phase finished canonical selected retained =>
      have pending := (server_finished_pending finished).trans selected
      obtain ⟨helloOriginal, helloBefore, helloAfter, hello, group, transcriptPrefix, helloWire,
        helloHistory, helloPrepared, helloCompleted, negotiated, context⟩ := history.negotiated_application_keys pending
      obtain ⟨publicShare, shared, transcript, psk, exchanged, pskSelected, derived⟩ :=
        Server.completeSelectedClientHello_receiving_key_source helloCompleted negotiated
      refine ⟨⟨helloOriginal, helloBefore, helloAfter, hello, group, transcriptPrefix, helloWire,
        publicShare, shared, transcript, psk, _, _, _, _, helloHistory, helloPrepared, helloCompleted, context,
        exchanged, pskSelected, negotiated, derived, history, phase, finished, canonical, pending, retained⟩, 0, ?_⟩
      exact deriveTrafficKeys_refines derived
  | opened prior opened ih =>
      obtain ⟨source, generation, refines⟩ := ih
      exact ⟨source, generation, refines.opened opened⟩
  | updated prior updated ih =>
      obtain ⟨source, generation, refines⟩ := ih
      exact ⟨source, generation + 1, refines.updated updated⟩

theorem server_delivery_key_source {config : Server.Config} (event : Server.Authentication.Delivery config) :
    ∃ source : ServerKeySource config (Server.Authentication.view event.before), ∃ generation : Nat,
      KeyRefines (trafficGeneration source.initialDerivation generation) event.keys :=
  server_application_key_source event.application_read_keys

theorem server_key_secret {model : HaclStar.Model} {unknown : ByteArray → Prop}
    {config : Server.Config} {session : Server.Authentication.View} {keys : Record.TrafficKeys}
    (corresponds : model.Corresponds) (source : ServerKeySource config session) (generation : Nat)
    (refines : KeyRefines (trafficGeneration source.initialDerivation generation) keys)
    (shared : unknown source.shared)
    (security : PrimitiveSecrecy model unknown
      ((aeadKeyDerivation (trafficGeneration source.initialDerivation generation)).operations model)) :
    unknown keys.key := by
  apply KeyRefines.secret_key corresponds refines ?_ security
  rw [trafficGeneration_root]
  exact shared

noncomputable def ServerKeySource.dhQuery {config : Server.Config} {session : Server.Authentication.View}
    (source : ServerKeySource config session) (peerPrivate : ByteArray) : DhQuery where
  group := source.group
  localPrivate := match source.group with
    | .x25519 => source.helloBefore.x25519Private
    | .secp256r1 => source.helloBefore.p256Private.getD ByteArray.empty
    | .secp384r1 => source.helloBefore.p384Private.getD ByteArray.empty
    | .secp521r1 => source.helloBefore.p521Private.getD ByteArray.empty
    | .x25519mlkem768 => source.helloBefore.x25519Private
  peerPrivate := peerPrivate
  peerPublic := (Server.clientShare? source.hello source.group).getD ByteArray.empty
  shared := source.shared

theorem ServerKeySource.dhQuery_accepted {model : HaclStar.Model}
    {config : Server.Config} {session : Server.Authentication.View} (corresponds : model.Corresponds)
    (source : ServerKeySource config session) (peerPrivate : ByteArray)
    (peer : PeerEphemeralPublic model source.group peerPrivate (source.dhQuery peerPrivate).peerPublic) :
    (source.dhQuery peerPrivate).Accepted model := by
  have checked := source.exchanged
  unfold Server.ExchangeChecked Server.keyExchange at checked
  split at checked
  · rename_i peerPublic selected
    cases group : source.group with
    | x25519 =>
        simp only [group] at checked
        rw [group] at selected
        obtain ⟨_, checked⟩ := Server.unless_ok checked
        split at checked
        · rename_i shared exchanged
          have same := congrArg Prod.snd (Except.ok.inj checked)
          change shared = source.shared at same
          simp only [dhQuery, DhQuery.Accepted, PeerEphemeralPublic, group,
            selected, Option.getD_some] at peer ⊢
          refine ⟨peer, ?_⟩
          rw [corresponds.x25519, ← same]
          exact exchanged
        · cases checked
    | secp256r1 =>
        simp only [group] at checked
        rw [group] at selected
        split at checked
        · rename_i privateKey localSelected
          obtain ⟨_, checked⟩ := Server.unless_ok checked
          split at checked
          · split at checked
            · rename_i shared exchanged
              have same := congrArg Prod.snd (Except.ok.inj checked)
              change shared = source.shared at same
              simp only [dhQuery, DhQuery.Accepted, PeerEphemeralPublic, group,
                selected, Option.getD_some, localSelected] at peer ⊢
              refine ⟨peer, ?_⟩
              rw [corresponds.p256, ← same]
              exact exchanged
            · cases checked
          · cases checked
        · cases checked
    | secp384r1 =>
        simp only [group] at checked
        rw [group] at selected
        split at checked
        · rename_i privateKey localSelected
          obtain ⟨_, checked⟩ := Server.unless_ok checked
          split at checked
          · split at checked
            · rename_i shared exchanged
              have same := congrArg Prod.snd (Except.ok.inj checked)
              change shared = source.shared at same
              simp only [dhQuery, DhQuery.Accepted, PeerEphemeralPublic, group,
                selected, Option.getD_some, localSelected] at peer ⊢
              refine ⟨peer, ?_⟩
              rw [corresponds.ecdh, ← same]
              exact exchanged
            · cases checked
          · cases checked
        · cases checked
    | secp521r1 =>
        simp only [group] at checked
        rw [group] at selected
        split at checked
        · rename_i privateKey localSelected
          obtain ⟨_, checked⟩ := Server.unless_ok checked
          split at checked
          · split at checked
            · rename_i shared exchanged
              have same := congrArg Prod.snd (Except.ok.inj checked)
              change shared = source.shared at same
              simp only [dhQuery, DhQuery.Accepted, PeerEphemeralPublic, group,
                selected, Option.getD_some, localSelected] at peer ⊢
              refine ⟨peer, ?_⟩
              rw [corresponds.ecdh, ← same]
              exact exchanged
            · cases checked
          · cases checked
        · cases checked
    | x25519mlkem768 =>
        simp only [group] at checked
        rw [group] at selected
        split at checked
        · rename_i coins configured
          obtain ⟨_, checked⟩ := Server.unless_ok checked
          split at checked
          · rename_i output called
            have same := Except.ok.inj checked
            simp only [dhQuery, DhQuery.Accepted, PeerEphemeralPublic, group,
              selected, Option.getD_some] at peer ⊢
            exact ⟨peer, .inr ⟨coins, source.publicShare,
              by simpa only [Hybrid.encapsulate_corresponds corresponds, same] using called⟩⟩
          · cases checked
        · cases checked
  · cases checked

theorem server_key_secret_of_dh {model : HaclStar.Model} {unknown : ByteArray → Prop}
    {independent : ByteArray → ByteArray → Prop} {queries : List DhQuery}
    {config : Server.Config} {session : Server.Authentication.View} {keys : Record.TrafficKeys}
    (corresponds : model.Corresponds) (source : ServerKeySource config session) (generation : Nat)
    (refines : KeyRefines (trafficGeneration source.initialDerivation generation) keys)
    (peerPrivate : ByteArray)
    (peer : PeerEphemeralPublic model source.group peerPrivate (source.dhQuery peerPrivate).peerPublic)
    (queried : source.dhQuery peerPrivate ∈ queries)
    (dh : DhSecrecy model unknown independent queries)
    (fresh : independent (source.dhQuery peerPrivate).localPrivate peerPrivate)
    (localSecret : unknown (source.dhQuery peerPrivate).localPrivate)
    (peerSecret : unknown peerPrivate)
    (hkdf : PrimitiveSecrecy model unknown
      ((aeadKeyDerivation (trafficGeneration source.initialDerivation generation)).operations model)) :
    unknown keys.key := by
  apply server_key_secret corresponds source generation refines ?_ hkdf
  exact dh (source.dhQuery peerPrivate) queried
    (source.dhQuery_accepted corresponds peerPrivate peer) fresh localSecret peerSecret

end Tls.Authentication
