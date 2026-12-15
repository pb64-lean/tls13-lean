module

public import Tls.Server.Authentication
public import Tls.Authentication.Signing
public import Tls.Server.SessionLaws
import all Tls.Server
import all Tls.Server.Authentication

set_option backward.do.legacy true

public section

namespace Tls.Server.Authentication

/-- The canonical ClientHello processed by the same successful parent call,
including its exact returned state and wire bytes. -/
def ExactHelloContext (original : State) (call : Tls.Authentication.Signing.ServerCall) : Prop :=
  ∃ message : Handshake.Message,
    Handshake.frame message.msgType message.body = .ok message ∧
    Handshake.parseClientHello message = .ok call.hello ∧
    ((original.phase = .waitingClientHello ∧ call.transcriptPrefix = message.encoded) ∨
      (original.phase = .waitingSecondClientHello ∧
        call.transcriptPrefix = original.transcript ++ message.encoded)) ∧
    HelloAccepted original call.after message call.wire

/-- The untouched authentication state of a successfully emitted server flight. -/
structure NegotiatedHello (config : Config) (state : State) where
  call : Tls.Authentication.Signing.ServerCall
  original : State
  prepared : call.before = { original with suite := call.before.suite }
  history : History (start config) original
  context : ExactHelloContext original call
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
    (phase : next.phase = .waitingClientFinished)
    (configured : next.clientAuth.isSome = true) : Nonempty (NegotiatedHello config next) := by
  obtain ⟨hello, parsed, initial | retry⟩ := acceptedHello_source called
  · obtain ⟨initialPhase, suite, group, _, completed | retried⟩ := initial
    · have policy := (completeSelectedClientHello_frame completed).2.2.1
      rw [policy] at configured
      have certificate := completeSelectedClientHello_certificate configured completed
      exact ⟨⟨⟨{state with suite}, hello, group, message.encoded, next, wire, certificate⟩,
        state, rfl, history,
        ⟨message, canonical, decodeClientHello_ok parsed, .inl ⟨initialPhase, rfl⟩, called⟩, rfl⟩⟩
    · rw [retry_phase retried] at phase; cases phase
  · obtain ⟨retryPhase, group, completed⟩ := retry
    have policy := (completeSelectedClientHello_frame completed).2.2.1
    rw [policy] at configured
    have certificate := completeSelectedClientHello_certificate configured completed
    exact ⟨⟨⟨state, hello, group, state.transcript ++ message.encoded, next, wire, certificate⟩,
      state, rfl, history,
      ⟨message, canonical, decodeClientHello_ok parsed, .inr ⟨retryPhase, rfl⟩, called⟩, rfl⟩⟩

/-- Before the first client certificate, transcript and key-schedule fields
are exactly those produced by this connection's actual server flight. -/
theorem History.negotiated_hello {config : Config} {state : State}
    (history : History (start config) state) :
    state.clientAuth.isSome = true → state.phase = .waitingClientFinished → state.clientCertificateReceived = false →
      Nonempty (NegotiatedHello config state) := by
  induction history with
  | refl => intro _ phase; cases phase
  | tail prior event ih =>
    intro configured phase unreceived
    cases event with
    | unchanged same _ =>
      obtain ⟨selected⟩ := ih
        ((congrArg (fun s : State => s.clientAuth.isSome) same).trans configured)
        ((congrArg State.phase same).trans phase)
        ((congrArg State.clientCertificateReceived same).trans unreceived)
      exact ⟨{ selected with retained := same.symm.trans selected.retained }⟩
    | opened _ _ =>
      obtain ⟨selected⟩ := ih configured phase unreceived
      exact ⟨{ selected with retained := selected.retained }⟩
    | keyUpdate connected called =>
      have same := congrArg State.phase (acceptKeyUpdate_view called)
      have impossible := same.trans connected
      change _ = Phase.connected at impossible
      simp only [view] at impossible
      rw [impossible] at phase; cases phase
    | hello called canonical => exact hello_negotiated prior called canonical phase configured
    | certificate _ called _ =>
      have received : _ := certificateAccepted_checks called
      cases received with
      | certificate _ _ _ checked => cases checked <;> cases unreceived
      | signature _ _ received checked => cases checked; rw [received] at unreceived; cases unreceived
    | requested _ absent called =>
      have frame := requested_frame called
      rw [frame.2.1, absent] at configured
      cases configured
    | finished _ called _ => cases acceptClientFinished_checks called; cases phase

end Tls.Server.Authentication
