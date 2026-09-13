module

public import HaclStar.Model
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

public section

namespace Tls.Authentication

/-- A finite chain of the secret-bearing HKDF calls used to derive a TLS key.
Each expansion produces exactly the suite's 32-byte secret or AEAD key. -/
inductive KeyDerivation where
  | seed (bytes : ByteArray)
  | extractInput (salt : ByteArray) (secret : KeyDerivation)
  | extractSalt (secret : KeyDerivation) (input : ByteArray)
  | expand (secret : KeyDerivation) (info : ByteArray)

def KeyDerivation.value (model : HaclStar.Model) : KeyDerivation → ByteArray
  | .seed bytes => bytes
  | .extractInput salt secret => model.extract salt (secret.value model)
  | .extractSalt secret input => model.extract (secret.value model) input
  | .expand secret info => model.expand (secret.value model) info 32

def KeyDerivation.root : KeyDerivation → ByteArray
  | .seed bytes => bytes
  | .extractInput _ secret | .extractSalt secret _ | .expand secret _ => secret.root

def KeyDerivation.label (secret : KeyDerivation) (label : String) (context : ByteArray) :
    KeyDerivation := .expand secret (TLS13.KeySchedule.hkdfLabel 32 label.toUTF8 context)

/-- One actual secret-bearing primitive call; the constructor distinguishes
which Extract operand carries entropy. -/
inductive KeyOperation where
  | extractInput (salt secret : ByteArray)
  | extractSalt (secret input : ByteArray)
  | expand (secret info : ByteArray)

def KeyOperation.input : KeyOperation → ByteArray
  | .extractInput _ secret | .extractSalt secret _ | .expand secret _ => secret

def KeyOperation.output (model : HaclStar.Model) : KeyOperation → ByteArray
  | .extractInput salt secret => model.extract salt secret
  | .extractSalt secret input => model.extract secret input
  | .expand secret info => model.expand secret info 32

def KeyDerivation.operations (model : HaclStar.Model) : KeyDerivation → List KeyOperation
  | .seed _ => []
  | .extractInput salt secret =>
      secret.operations model ++ [.extractInput salt (secret.value model)]
  | .extractSalt secret input =>
      secret.operations model ++ [.extractSalt (secret.value model) input]
  | .expand secret info =>
      secret.operations model ++ [.expand (secret.value model) info]

/-- The finite-run HKDF security boundary. `unknown` describes bytes absent
from the adversary's knowledge; preservation is required only for the actual
32-byte derivation calls in this trace. FFI correspondence is a separate input. -/
def PrimitiveSecrecy (model : HaclStar.Model) (unknown : ByteArray → Prop)
    (operations : List KeyOperation) : Prop :=
  ∀ operation ∈ operations, unknown operation.input → unknown (operation.output model)

theorem KeyDerivation.secret {model : HaclStar.Model} {unknown : ByteArray → Prop}
    (derivation : KeyDerivation) (seed : unknown derivation.root)
    (security : PrimitiveSecrecy model unknown (derivation.operations model)) :
    unknown (derivation.value model) := by
  induction derivation with
  | seed bytes => exact seed
  | extractInput salt secret ih =>
      exact security (.extractInput salt (secret.value model)) (by simp [operations])
        (ih seed (fun operation member => security operation (by simp [operations, member])))
  | extractSalt secret input ih =>
      exact security (.extractSalt (secret.value model) input) (by simp [operations])
        (ih seed (fun operation member => security operation (by simp [operations, member])))
  | expand secret info ih =>
      exact security (.expand (secret.value model) info) (by simp [operations])
        (ih seed (fun operation member => security operation (by simp [operations, member])))

theorem KeyDerivation.value_corresponds (model : HaclStar.Model)
    (corresponds : model.Corresponds) (derivation : KeyDerivation) :
    derivation.value model = derivation.value .native := by
  induction derivation with
  | seed => rfl
  | extractInput salt secret ih => simp only [value, corresponds.extract, ih, HaclStar.Model.native]
  | extractSalt secret input ih => simp only [value, corresponds.extract, ih, HaclStar.Model.native]
  | expand secret info ih => simp only [value, corresponds.expand, ih, HaclStar.Model.native]

def handshakeDerivation (shared : ByteArray) : KeyDerivation :=
  .extractInput
    (TLS13.KeySchedule.deriveSecret TLS13.KeySchedule.earlySecret "derived"
      (HaclStar.sha256 ByteArray.empty)) (.seed shared)

def applicationDerivation (shared transcript : ByteArray) (label : String) : KeyDerivation :=
  ((.extractSalt ((handshakeDerivation shared).label "derived"
    (HaclStar.sha256 ByteArray.empty)) TLS13.KeySchedule.zeros) : KeyDerivation).label label
      (HaclStar.sha256 transcript)

def trafficGeneration (initial : KeyDerivation) : Nat → KeyDerivation
  | 0 => initial
  | generation + 1 => (trafficGeneration initial generation).label "traffic upd" ByteArray.empty

def aeadKeyDerivation (secret : KeyDerivation) : KeyDerivation :=
  secret.label "key" ByteArray.empty

theorem trafficGeneration_root (initial : KeyDerivation) (generation : Nat) :
    (trafficGeneration initial generation).root = initial.root := by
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

theorem client_hello_shared {before next : Client.State} {message : Handshake.Message}
    (accepted : Client.acceptServerHello before message = .ok next) :
    ∃ hello shared,
      Handshake.parseServerHello message = .ok hello ∧ ClientExchange before hello shared ∧
      next.handshakeSecret? = some ((handshakeDerivation shared).value .native) ∧
      next.clientHandshakeTrafficSecret? = some (((handshakeDerivation shared).label
        "c hs traffic" (HaclStar.sha256 (before.transcript ++ message.encoded))).value .native) ∧
      next.serverHandshakeTrafficSecret? = some (((handshakeDerivation shared).label
        "s hs traffic" (HaclStar.sha256 (before.transcript ++ message.encoded))).value .native) := by
  unfold Client.acceptServerHello at accepted
  simp only [pure_bind] at accepted
  obtain ⟨_, accepted⟩ := Client.unless_ok accepted
  obtain ⟨hello, parsed, accepted⟩ := Client.except_bind_ok_inv accepted
  obtain ⟨_, _, accepted⟩ := Client.except_bind_ok_inv accepted
  split at accepted
  · rename_i group
    split at accepted
    · rename_i shared exchanged
      split at accepted
      · obtain ⟨_, _, accepted⟩ := Client.except_bind_ok_inv accepted
        obtain ⟨_, _, accepted⟩ := Client.except_bind_ok_inv accepted
        cases accepted
        exact ⟨hello, shared, Client.liftHandshake_ok parsed,
          by simpa only [ClientExchange, group] using exchanged, rfl, rfl, rfl⟩
      · cases accepted
    · cases accepted
  · rename_i group
    split at accepted
    · rename_i privateKey selected
      split at accepted
      · rename_i shared exchanged
        split at accepted
        · obtain ⟨_, _, accepted⟩ := Client.except_bind_ok_inv accepted
          obtain ⟨_, _, accepted⟩ := Client.except_bind_ok_inv accepted
          cases accepted
          refine ⟨hello, shared, Client.liftHandshake_ok parsed, ?_, rfl, rfl, rfl⟩
          simp only [ClientExchange, group]
          exact ⟨privateKey, selected, exchanged⟩
        · cases accepted
      · cases accepted
    · cases accepted

private theorem client_finished_keys {before next : Client.State}
    {message : Handshake.Message} {wire : ByteArray} {shared : ByteArray}
    (secret : before.handshakeSecret? = some ((handshakeDerivation shared).value .native))
    (completed : Client.completeServerHandshake before message = .ok (next, wire)) :
    ∃ keys, next.readKeys? = some keys ∧
      Record.deriveTrafficKeys ((applicationDerivation shared
        (before.transcript ++ message.encoded) "s ap traffic").value .native) = .ok keys := by
  unfold Client.completeServerHandshake at completed
  simp only [pure_bind] at completed
  obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
  obtain ⟨_, completed⟩ := Client.unless_ok completed
  obtain ⟨handshake, hs, completed⟩ := Client.except_bind_ok_inv completed
  have hsEq : handshake = (handshakeDerivation shared).value .native := by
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
    exact ⟨keys, rfl, derived'⟩
  · obtain ⟨_, _, completed⟩ := Client.except_bind_ok_inv completed
    cases completed
    exact ⟨keys, rfl, derived'⟩

private theorem bind_ok_inv {ε α β : Type} {result : Except ε α}
    {f : α → Except ε β} {value : β} (h : (result >>= f) = .ok value) :
    ∃ input, result = .ok input ∧ f input = .ok value := by
  cases result with
  | error error => cases h
  | ok input => exact ⟨input, rfl, h⟩

def KeyRefines (derivation : KeyDerivation) (keys : Record.TrafficKeys) : Prop :=
  keys.secret = derivation.value .native ∧
  keys.key = (aeadKeyDerivation derivation).value .native

theorem deriveTrafficKeys_refines {derivation : KeyDerivation} {keys : Record.TrafficKeys}
    (derived : Record.deriveTrafficKeys (derivation.value .native) = .ok keys) :
    KeyRefines derivation keys := by
  unfold Record.deriveTrafficKeys at derived
  obtain ⟨_, _, derived⟩ := bind_ok_inv derived
  unfold Record.mkTrafficKeys at derived
  split at derived
  · split at derived
    · cases derived; exact ⟨rfl, rfl⟩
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
    rw [source.1] at derived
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
  initialView : Client.authenticationView helloBefore = Client.authenticationView initial.state
  helloAccepted : Client.acceptServerHello helloBefore helloMessage = .ok helloAfter
  helloCanonical : Handshake.frame helloMessage.msgType helloMessage.body = .ok helloMessage
  helloParsed : Handshake.parseServerHello helloMessage = .ok hello
  exchanged : ClientExchange helloBefore hello shared
  finishedHistory : Client.AuthenticationHistory config finishedBefore
  finishedPhase : finishedBefore.phase = .waitingServerFinished
  handshakeSecret : finishedBefore.handshakeSecret? =
    some ((handshakeDerivation shared).value .native)
  clientHandshakeSecret : finishedBefore.clientHandshakeTrafficSecret? = helloAfter.clientHandshakeTrafficSecret?
  serverHandshakeSecret : finishedBefore.serverHandshakeTrafficSecret? = helloAfter.serverHandshakeTrafficSecret?
  helloClientSecret : helloAfter.clientHandshakeTrafficSecret? =
    some (((handshakeDerivation shared).label "c hs traffic"
      (HaclStar.sha256 (helloBefore.transcript ++ helloMessage.encoded))).value .native)
  helloServerSecret : helloAfter.serverHandshakeTrafficSecret? =
    some (((handshakeDerivation shared).label "s hs traffic"
      (HaclStar.sha256 (helloBefore.transcript ++ helloMessage.encoded))).value .native)
  finished : Client.completeServerHandshake finishedBefore finishedMessage = .ok (established, wire)
  finishedCanonical : Handshake.frame finishedMessage.msgType finishedMessage.body = .ok finishedMessage
  followingCanonical : ∀ message ∈ following,
    Handshake.frame message.msgType message.body = .ok message
  transcript : finishedBefore.transcript =
    (initial.state.transcript ++ helloMessage.encoded) ++ Client.transcriptMessages following
  retained : view = Client.authenticationView established

def ClientKeySource.initialDerivation {config : Client.Config} {view : Client.State}
    (source : ClientKeySource config view) : KeyDerivation :=
  applicationDerivation source.shared
    (source.finishedBefore.transcript ++ source.finishedMessage.encoded) "s ap traffic"

theorem client_application_key_source {config : Client.Config} {view : Client.State}
    {keys : Record.TrafficKeys} (lineage : Client.ApplicationReadKeys config view keys) :
    ∃ source : ClientKeySource config view, ∃ generation : Nat,
      KeyRefines (trafficGeneration source.initialDerivation generation) keys := by
  induction lineage with
  | established history phase completed finishedCanonical selected retained =>
      have hello := history.hello_selection (by rw [phase]; decide) (by rw [phase]; decide)
      obtain ⟨initial, helloBefore, helloMessage, helloAfter, started, initialView,
        helloAccepted, helloCanonical, hs, hc, hv, following, followingCanonical, transcript⟩ := hello.start_origin
      obtain ⟨parsed, shared, helloParsed, exchanged, secret, clientSecret, serverSecret⟩ :=
        client_hello_shared helloAccepted
      have handshakeSecret := hs.trans secret
      obtain ⟨installed, selected', derived⟩ := client_finished_keys handshakeSecret completed
      have keyEq := Option.some.inj (selected'.symm.trans selected)
      subst installed
      refine ⟨⟨initial, helloBefore, helloMessage, helloAfter, parsed, shared,
        _, _, _, _, following, started, initialView, helloAccepted, helloCanonical, helloParsed, exchanged,
        history, phase, handshakeSecret, hc, hv, clientSecret, serverSecret,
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

/-- A finite DH query with both ephemeral scalars. Peer-public-key ownership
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

/-- Finite-execution DH secrecy for the paired, independently generated secret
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

def ClientKeySource.dhQuery {config : Client.Config} {view : Client.State}
    (source : ClientKeySource config view) (peerPrivate : ByteArray) : DhQuery where
  group := source.hello.selectedGroup
  localPrivate := match source.hello.selectedGroup with
    | .x25519 => source.helloBefore.x25519Private
    | .secp256r1 => source.helloBefore.p256Private.getD ByteArray.empty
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

/-- Secrecy of an executable derived key follows from a paired secret DH seed
and the finite HKDF calls for that key, separately from FFI correspondence. -/
theorem KeyRefines.secret_key {model : HaclStar.Model} {unknown : ByteArray → Prop}
    {derivation : KeyDerivation} {keys : Record.TrafficKeys}
    (corresponds : model.Corresponds) (refines : KeyRefines derivation keys)
    (seed : unknown derivation.root)
    (security : PrimitiveSecrecy model unknown ((aeadKeyDerivation derivation).operations model)) :
    unknown keys.key := by
  rw [refines.2, ← KeyDerivation.value_corresponds model corresponds]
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
  helloBefore : Server.State
  helloAfter : Server.State
  hello : Handshake.ClientHello
  group : Handshake.NamedGroup
  transcriptPrefix : ByteArray
  helloWire : ByteArray
  publicShare : ByteArray
  shared : ByteArray
  transcript : ByteArray
  finishedBefore : Server.State
  finishedMessage : Handshake.Message
  established : Server.State
  initialKeys : Record.TrafficKeys
  helloHistory : Server.Authentication.History (Server.start config) helloBefore
  helloCompleted : Server.completeClientHello helloBefore hello group transcriptPrefix = .ok (helloAfter, helloWire)
  helloContext : Server.Authentication.HelloContext helloBefore hello transcriptPrefix
  exchanged : Server.ExchangeChecked helloBefore hello group publicShare shared
  pending : helloAfter.clientApplicationKeys? = some initialKeys
  initialDerived : Record.deriveTrafficKeys
    (Server.applicationTrafficSecret shared transcript "c ap traffic") = .ok initialKeys
  finishedHistory : Server.Authentication.History (Server.start config) finishedBefore
  finishedPhase : finishedBefore.phase = .waitingClientFinished
  finished : Server.acceptClientFinished finishedBefore finishedMessage = .ok established
  finishedCanonical : Handshake.frame finishedMessage.msgType finishedMessage.body = .ok finishedMessage
  selected : finishedBefore.clientApplicationKeys? = some initialKeys
  retained : session = Server.Authentication.view established

def ServerKeySource.initialDerivation {config : Server.Config} {session : Server.Authentication.View}
    (source : ServerKeySource config session) : KeyDerivation :=
  applicationDerivation source.shared source.transcript "c ap traffic"

theorem server_application_key_source {config : Server.Config} {session : Server.Authentication.View}
    {keys : Record.TrafficKeys} (lineage : Server.Authentication.ApplicationReadKeys config session keys) :
    ∃ source : ServerKeySource config session, ∃ generation : Nat,
      KeyRefines (trafficGeneration source.initialDerivation generation) keys := by
  induction lineage with
  | established history phase finished canonical selected retained =>
      have pending := (server_finished_pending finished).trans selected
      obtain ⟨helloBefore, helloAfter, hello, group, transcriptPrefix, helloWire,
        helloHistory, helloCompleted, negotiated, context⟩ := history.negotiated_application_keys pending
      obtain ⟨publicShare, shared, transcript, exchanged, derived⟩ :=
        Server.completeClientHello_receiving_key_source helloCompleted negotiated
      refine ⟨⟨helloBefore, helloAfter, hello, group, transcriptPrefix, helloWire,
        publicShare, shared, transcript, _, _, _, _, helloHistory, helloCompleted, context,
        exchanged, negotiated, derived, history, phase, finished, canonical, pending, retained⟩, 0, ?_⟩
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

def ServerKeySource.dhQuery {config : Server.Config} {session : Server.Authentication.View}
    (source : ServerKeySource config session) (peerPrivate : ByteArray) : DhQuery where
  group := source.group
  localPrivate := match source.group with
    | .x25519 => source.helloBefore.x25519Private
    | .secp256r1 => source.helloBefore.p256Private.getD ByteArray.empty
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
