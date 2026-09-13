module

public import Tls.Server
import all Tls.Server

public section

namespace Tls.Server

/-- The exact successful server-side exchange operation. -/
def ExchangeChecked (state : State) (hello : Handshake.ClientHello)
    (group : Handshake.NamedGroup) (publicShare shared : ByteArray) : Prop :=
  keyExchange state hello group = .ok (publicShare, shared)

def applicationTrafficSecret (shared transcript : ByteArray) (label : String) : ByteArray :=
  TLS13.KeySchedule.deriveSecret
    (TLS13.KeySchedule.masterSecret
      (TLS13.KeySchedule.handshakeSecret TLS13.KeySchedule.earlySecret shared
        (HaclStar.sha256 ByteArray.empty)) (HaclStar.sha256 ByteArray.empty))
    label (HaclStar.sha256 transcript)

private theorem bind_ok {α β : Type} {action : Except Error α}
    {next : α → Except Error β} {result : β} (h : (action >>= next) = .ok result) :
    ∃ value, action = .ok value ∧ next value = .ok result := by
  cases action with
  | error e => cases h
  | ok value => exact ⟨value, rfl, h⟩

private theorem guard_ok {α : Type} {condition : Bool} {error : Error}
    {next : PUnit → Except Error α} {result : α}
    (h : (if condition = true then (pure PUnit.unit : Except Error PUnit) >>= next
      else (throw error : Except Error PUnit) >>= next) = .ok result) :
    condition = true ∧ next () = .ok result := by
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

private theorem record_ok {α : Type} {source : Except Record.Error α} {value : α}
    (h : liftRecord source = .ok value) : source = .ok value := by
  cases source with
  | error e => cases h
  | ok result => cases h; rfl

/-- Both application directions are derived from the same actual ECDHE
result and the transcript through the server Finished. -/
theorem completeClientHello_application_key_source {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix wire : ByteArray}
    (completed : completeClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    ∃ publicShare shared transcript clientKeys serverKeys,
      ExchangeChecked state hello group publicShare shared ∧
      Record.deriveTrafficKeys (applicationTrafficSecret shared transcript "c ap traffic") = .ok clientKeys ∧
      Record.deriveTrafficKeys (applicationTrafficSecret shared transcript "s ap traffic") = .ok serverKeys ∧
      next.clientApplicationKeys? = some clientKeys ∧ next.writeKeys? = some serverKeys := by
  unfold completeClientHello at completed
  simp only [pure_bind] at completed
  obtain ⟨⟨publicShare, shared⟩, exchanged, completed⟩ := bind_ok completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨serverHello, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨extensions, _, completed⟩ := bind_ok completed
  obtain ⟨request, _, completed⟩ := bind_ok completed
  obtain ⟨certificate, _, completed⟩ := bind_ok completed
  split at completed
  case h_2 => cases completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨verify, _, completed⟩ := bind_ok completed
  obtain ⟨finished, _, completed⟩ := bind_ok completed
  obtain ⟨serverKeys, serverDerived, completed⟩ := bind_ok completed
  obtain ⟨clientKeys, clientDerived, completed⟩ := bind_ok completed
  obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  refine ⟨publicShare, shared,
    (((((transcriptPrefix ++ serverHello.encoded) ++ extensions.encoded) ++ request) ++
      certificate.encoded) ++ verify.encoded) ++ finished.encoded,
    clientKeys, serverKeys, exchanged, record_ok clientDerived, record_ok serverDerived, ?_⟩
  split at completed
  · cases completed; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, completed⟩ := bind_ok completed
    cases completed; exact ⟨rfl, rfl⟩

theorem completeClientHello_receiving_key_source {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix wire : ByteArray} {keys : Record.TrafficKeys}
    (completed : completeClientHello state hello group transcriptPrefix = .ok (next, wire))
    (selected : next.clientApplicationKeys? = some keys) :
    ∃ publicShare shared transcript,
      ExchangeChecked state hello group publicShare shared ∧
      Record.deriveTrafficKeys (applicationTrafficSecret shared transcript "c ap traffic") = .ok keys := by
  obtain ⟨publicShare, shared, transcript, clientKeys, _, exchanged, clientDerived, _, selected', _⟩ :=
    completeClientHello_application_key_source completed
  have same := Option.some.inj (selected'.symm.trans selected)
  subst clientKeys
  exact ⟨publicShare, shared, transcript, exchanged, clientDerived⟩

end Tls.Server
