module

public import Tls.Server.Authentication
public import Tls.Authentication.Signing
import all Tls.Server
import all Tls.Server.Authentication

public section

namespace Tls.Server.Authentication

/-- The canonical ClientHello processed by the same successful parent call,
including its exact returned state and wire bytes. -/
def ExactHelloContext (call : Tls.Authentication.Signing.ServerCall) : Prop :=
  ∃ message : Handshake.Message,
    Handshake.frame message.msgType message.body = .ok message ∧
    Handshake.parseClientHello message = .ok call.hello ∧
    ((call.before.phase = .waitingClientHello ∧ call.transcriptPrefix = message.encoded) ∨
      (call.before.phase = .waitingSecondClientHello ∧
        call.transcriptPrefix = call.before.transcript ++ message.encoded)) ∧
    HelloAccepted call.before call.after message call.wire

/-- The untouched authentication state of a successfully emitted server flight. -/
structure NegotiatedHello (config : Config) (state : State) where
  call : Tls.Authentication.Signing.ServerCall
  history : History (start config) call.before
  context : ExactHelloContext call
  retained : view state = view call.after

private theorem retry_phase {state next : State} {message : Handshake.Message}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup} {wire : ByteArray}
    (called : sendHelloRetryRequest state message hello group = .ok (next, wire)) :
    next.phase = .waitingSecondClientHello := by
  unfold sendHelloRetryRequest at called
  simp only [pure_bind] at called
  obtain ⟨_, _, called⟩ := bind_ok called
  obtain ⟨_, _, called⟩ := bind_ok called
  obtain ⟨_, _, called⟩ := bind_ok called
  split at called
  · obtain ⟨_, _, called⟩ := bind_ok called
    cases called; rfl
  · cases called; rfl

private theorem hello_negotiated {config : Config} {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (history : History (start config) state)
    (called : HelloAccepted state next message wire)
    (canonical : Handshake.frame message.msgType message.body = .ok message)
    (phase : next.phase = .waitingClientFinished) : Nonempty (NegotiatedHello config next) := by
  have original := called
  unfold HelloAccepted acceptClientHello at called
  obtain ⟨hello, parsed, called⟩ := bind_ok called
  obtain ⟨_, _, called⟩ := bind_ok called
  obtain ⟨_, _, called⟩ := bind_ok called
  split at called
  · rename_i initialPhase
    obtain ⟨group, _, called⟩ := bind_ok called
    split at called
    · exact ⟨⟨⟨state, hello, group, message.encoded, next, wire, called⟩, history,
        ⟨message, canonical, liftHandshake_ok parsed, .inl ⟨initialPhase, rfl⟩,
          original⟩, rfl⟩⟩
    · rw [retry_phase called] at phase; cases phase
  · rename_i retryPhase
    split at called
    · rename_i group _
      split at called
      · obtain ⟨_, _, called⟩ := bind_ok called
        exact ⟨⟨⟨state, hello, group, state.transcript ++ message.encoded, next, wire, called⟩,
          history, ⟨message, canonical, liftHandshake_ok parsed, .inr ⟨retryPhase, rfl⟩,
            original⟩, rfl⟩⟩
      · cases called
    · cases called
  · cases called

/-- Before the first client certificate, transcript and key-schedule fields
are exactly those produced by this connection's actual server flight. -/
theorem History.negotiated_hello {config : Config} {state : State}
    (history : History (start config) state) :
    state.phase = .waitingClientFinished → state.clientCertificateReceived = false →
      Nonempty (NegotiatedHello config state) := by
  induction history with
  | refl => intro phase; cases phase
  | tail prior event ih =>
    intro phase unreceived
    cases event with
    | unchanged same _ =>
      obtain ⟨selected⟩ := ih ((congrArg State.phase same).trans phase)
        ((congrArg State.clientCertificateReceived same).trans unreceived)
      exact ⟨{ selected with retained := same.symm.trans selected.retained }⟩
    | opened _ _ =>
      obtain ⟨selected⟩ := ih phase unreceived
      exact ⟨{ selected with retained := selected.retained }⟩
    | keyUpdate connected called =>
      have same := congrArg State.phase (acceptKeyUpdate_view called)
      have impossible := same.trans connected
      change _ = Phase.connected at impossible
      simp only [view] at impossible
      rw [impossible] at phase; cases phase
    | hello called canonical => exact hello_negotiated prior called canonical phase
    | certificate _ called _ =>
      have received : _ := certificateAccepted_checks called
      cases received with
      | certificate _ _ _ checked => cases checked <;> cases unreceived
      | signature _ _ received checked => cases checked; rw [received] at unreceived; cases unreceived
    | finished _ called _ => cases acceptClientFinished_checks called; cases phase

end Tls.Server.Authentication
