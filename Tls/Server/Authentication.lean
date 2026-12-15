module

public import Tls.Server.Laws
public import TLS13.X509.Chain.Laws
public import Tls.Authentication.Bytes
import all Tls.Server
import all Tls.Server.Laws
import all Tls.Server.SessionLaws

set_option backward.do.legacy true

public section

namespace Tls.Server.Authentication

/-- The authentication-relevant projection, independent of record framing,
read/write sequence numbers, closure flags, application output, and the pending
ticket-output work item. Peer identity and transcript fields remain exact. -/
abbrev View := State

def view (state : State) : View :=
  { state with
    decoder := {}, handshakeBuffer := {},
    readKeys? := none, writeKeys? := none, sendingKeyUpdates := 0, peerKeyUpdatePending := false,
    localClosed := false, peerClosed := false, fatalClosed := false, pendingRequestedTicket := none,
    consecutiveKeyUpdates := 0, compatibilityCCS := 0, userCanceledAlerts := 0, consecutiveEmptyRecords := 0,
    rejectedEarlyDataBudget := 0, exporterMasterSecret? := none }

private def authenticationCore (state : State) : State :=
  { state with
    transcript := ByteArray.empty, expectedClientFinished? := none,
    clientCertificateReceived := false, clientAuthenticationComplete := false,
    pendingClientCertificates := #[], pendingVerifiedChain? := none }

def HelloAccepted (before after : State) (message : Handshake.Message)
    (wire : ByteArray) : Prop :=
  acceptClientHello before message = .ok (after, wire)

def CertificateAccepted (before after : State) (message : Handshake.Message) : Prop :=
  acceptClientAuthentication before message = .ok after

/-- Actual successful authentication calls, with exact executable states and
message bytes. The equality case forgets only fields absent from `View`. -/
inductive Transition : State → State → Prop where
  | unchanged {before after} (same : view before = view after)
      (readSame : before.readKeys? = after.readKeys?) :
      Transition before after
  | opened {before : State} {keys nextKeys : Record.TrafficKeys}
      {record : Record.RawRecord} {plaintext : Record.Plaintext}
      (selected : before.readKeys? = some keys)
      (opened : Record.«open» keys record = .ok (nextKeys, plaintext)) :
      Transition before { before with readKeys? := some nextKeys }
  | keyUpdate {before after : State} {message : Handshake.Message} {wire : ByteArray}
      (phase : before.phase = .connected)
      (called : acceptKeyUpdate before message = .ok (after, wire)) :
      Transition before after
  | hello {before after message wire}
      (called : HelloAccepted before after message wire)
      (canonical : Handshake.frame message.msgType message.body = .ok message) :
      Transition before after
  | certificate {before after message}
      (phase : before.phase = .waitingClientFinished)
      (called : CertificateAccepted before after message)
      (canonical : Handshake.frame message.msgType message.body = .ok message) :
      Transition before after
  | requested {before after}
      (phase : before.phase = .waitingClientFinished)
      (noPolicy : before.clientAuth = none)
      (called : prepareRequestedClientFlight before = .ok after) :
      Transition before after
  | finished {before after message}
      (phase : before.phase = .waitingClientFinished)
      (called : acceptClientFinished before message = .ok after)
      (canonical : Handshake.frame message.msgType message.body = .ok message) :
      Transition before after

/-- One linearly threaded execution's authentication history. -/
inductive History : State → State → Prop where
  | refl (state) : History state state
  | tail {first middle last} (history : History first middle)
      (event : Transition middle last) : History first last

theorem History.single {first last : State} (event : Transition first last) :
    History first last := .tail (.refl first) event

theorem History.trans {first middle last : State} (a : History first middle)
    (b : History middle last) : History first last := by
  induction b with
  | refl => exact a
  | tail _ event ih => exact .tail ih event

theorem History.prepend_view {first middle last : State} (h : History middle last)
    (same : view first = view middle) (readSame : first.readKeys? = middle.readKeys?) :
    History first last := (History.single (.unchanged same readSame)).trans h

private theorem bind_ok {α β : Type} {m : Except Error α}
    {f : α → Except Error β} {b : β} (h : (m >>= f) = .ok b) :
    ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem pure_ok {α : Type} {a b : α}
    (h : (pure a : Except Error α) = .ok b) : a = b := by
  exact Except.ok.inj h

private theorem taken_canonical {limit : Nat} {buffer rest : ByteArray} {message : Handshake.Message}
    (h : takeHandshake? buffer limit = .ok (some (message, rest))) :
    Handshake.frame message.msgType message.body = .ok message := by
  apply Handshake.takeMessage?_canonical (rest := rest)
  exact Server.takeHandshake?_source h

private theorem guard_ok {α : Type} {p : Prop} [Decidable p] {e : Error}
    {f : PUnit → Except Error α} {b : α}
    (h : (if p then (pure PUnit.unit : Except Error PUnit) >>= f
      else (throw e : Except Error PUnit) >>= f) = .ok b) : p ∧ f () = .ok b := by
  by_cases hp : p
  · rw [if_pos hp] at h; exact ⟨hp, h⟩
  · rw [if_neg hp] at h; cases h

private theorem clientCertificate_frame {state next : State} {policy : ClientAuthPolicy}
    {message : Handshake.Message} {transcript expected : ByteArray}
    (h : acceptClientCertificate state policy message transcript expected = .ok next) :
    next.phase = state.phase ∧ next.clientAuth = state.clientAuth ∧
      next.clientHandshakeSecret? = state.clientHandshakeSecret? ∧
      next.clientApplicationKeys? = state.clientApplicationKeys? ∧ next.readKeys? = state.readKeys? ∧
      authenticationCore next = authenticationCore state := by
  unfold acceptClientCertificate at h
  obtain ⟨_, h⟩ := Server.unless_ok h
  obtain ⟨_, h⟩ := guard_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  split at h
  · obtain ⟨_, h⟩ := Server.if_throw_ok h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split at h
    · obtain ⟨_, h⟩ := Server.if_throw_ok h
      split at h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases h
    · cases h

private theorem clientCertificateVerify_frame {state next : State}
    {message : Handshake.Message} {transcript expected : ByteArray}
    (h : acceptClientCertificateVerify state message transcript expected = .ok next) :
    next.phase = state.phase ∧ next.clientAuth = state.clientAuth ∧
      next.clientHandshakeSecret? = state.clientHandshakeSecret? ∧
      next.clientApplicationKeys? = state.clientApplicationKeys? ∧ next.readKeys? = state.readKeys? ∧
      authenticationCore next = authenticationCore state := by
  unfold acceptClientCertificateVerify at h
  obtain ⟨_, h⟩ := Server.unless_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  split at h
  · split at h
    · obtain ⟨_, h⟩ := Server.unless_ok h
      cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

private theorem authentication_frame {state next : State}
    {message : Handshake.Message}
    (h : acceptClientAuthentication state message = .ok next) :
    next.phase = state.phase ∧ next.clientAuth = state.clientAuth ∧
      next.clientHandshakeSecret? = state.clientHandshakeSecret? ∧
      next.clientApplicationKeys? = state.clientApplicationKeys? ∧ next.readKeys? = state.readKeys? ∧
      authenticationCore next = authenticationCore state := by
  unfold acceptClientAuthentication at h
  split at h
  · split at h
    · split at h
      · exact clientCertificate_frame h
      · exact clientCertificateVerify_frame h
    · cases h
  · cases h

private theorem consume_authentication_frame {state next : State}
    {buffer rest : ByteArray}
    (h : consumeClientAuthentication state buffer = .ok (next, rest)) :
    next.phase = state.phase ∧ next.clientAuth = state.clientAuth ∧
      next.clientHandshakeSecret? = state.clientHandshakeSecret? ∧
      next.clientApplicationKeys? = state.clientApplicationKeys? ∧ next.readKeys? = state.readKeys? ∧
      authenticationCore next = authenticationCore state := by
  unfold consumeClientAuthentication at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i message remaining htake
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨auth, hauth, h⟩ := bind_ok h
      have h₁ := authentication_frame hauth
      have h₂ := consume_authentication_frame h
      exact ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1,
        h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
        h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.trans h₁.2.2.2.2.2⟩
  termination_by buffer.size
  decreasing_by exact takeHandshake?_size ‹_›

private theorem consume_authentication_history {state next : State}
    {buffer rest : ByteArray}
    (h : consumeClientAuthentication state buffer = .ok (next, rest))
    (phase : state.phase = .waitingClientFinished) : History state next := by
  unfold consumeClientAuthentication at h
  split at h
  · cases h
  · cases h; exact .refl _
  · rename_i message remaining htake
    split at h
    · cases h; exact .refl _
    · obtain ⟨auth, hauth, h⟩ := bind_ok h
      exact (History.single (.certificate phase hauth (taken_canonical htake))).trans
        (consume_authentication_history h ((authentication_frame hauth).1.trans phase))
  termination_by buffer.size
  decreasing_by exact takeHandshake?_size ‹_›

private theorem prepare_history {state next : State}
    (h : prepareClientFlight state = .ok next) : History state next := by
  unfold prepareClientFlight at h
  split at h
  · rename_i enabled
    obtain ⟨result, hresult, h⟩ := bind_ok h
    obtain ⟨auth, remaining⟩ := result
    cases h
    have phase : state.phase = .waitingClientFinished := by
      have e : (state.phase == .waitingClientFinished) = true := by
        cases hp : state.phase == .waitingClientFinished <;> simp_all
      exact Server.phase_eq_of_beq e
    have frame := consume_authentication_frame hresult
    exact (consume_authentication_history hresult phase).tail
      (.unchanged (by
        have same := frame.2.2.2.2.2
        cases auth; cases state
        simp_all [authenticationCore, view]) frame.2.2.2.2.1)
  · cases h; exact .refl _

/-- Request-only receipt has a distinct history event. It cannot establish or
alter the stronger, trust-policy authentication fields. -/
private theorem requested_frame {state next : State}
    (called : prepareRequestedClientFlight state = .ok next) :
    next.phase = state.phase ∧ next.clientAuth = state.clientAuth ∧
      next.clientCertificateReceived = state.clientCertificateReceived ∧
      next.clientAuthenticationComplete = state.clientAuthenticationComplete ∧
      next.pendingClientCertificates = state.pendingClientCertificates ∧
      next.peerCertificates = state.peerCertificates ∧
      next.readKeys? = state.readKeys? ∧ next.clientApplicationKeys? = state.clientApplicationKeys? := by
  unfold prepareRequestedClientFlight at called
  split at called
  · obtain ⟨⟨auth, buffer⟩, _, called⟩ := bind_ok called
    cases called; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · cases called; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem prepare_requested_history {state next : State}
    (called : prepareRequestedClientFlight state = .ok next) : History state next := by
  by_cases enabled : (state.phase == .waitingClientFinished && state.clientAuth.isNone &&
      state.requestClientCertificate && !state.resumed) = true
  · have parts := enabled
    simp only [Bool.and_eq_true] at parts
    have phase : state.phase = .waitingClientFinished := Server.phase_eq_of_beq parts.1.1.1
    have absent : state.clientAuth = none := by
      have h : state.clientAuth.isNone = true := parts.1.1.2
      cases hp : state.clientAuth <;> simp_all
    exact History.single (.requested phase absent called)
  · unfold prepareRequestedClientFlight at called
    simp only [enabled] at called
    cases called; exact .refl _

private theorem emitCloseNotify_view {state next : State} {wire : ByteArray}
    (h : emitCloseNotify state = .ok (next, wire)) : view next = view state := by
  unfold emitCloseNotify at h
  split at h
  · cases h; rfl
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨pair, _, h⟩ := bind_ok h
    obtain ⟨_, _⟩ := pair
    cases h; rfl

private theorem processAlert_view {state next : State} {fragment wire : ByteArray}
    {duringHandshake : Bool}
    (h : processAlert state fragment duringHandshake = .ok (next, wire)) :
    view next = view state := by
  unfold processAlert at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := Server.unless_ok h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · split at h
    · obtain ⟨_, h⟩ := Server.if_throw_ok h
      cases h; rfl
    · cases h

private theorem processAlert_read {state next : State} {fragment wire : ByteArray}
    {duringHandshake : Bool}
    (h : processAlert state fragment duringHandshake = .ok (next, wire)) :
    next.readKeys? = state.readKeys? := by
  unfold processAlert at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := Server.unless_ok h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · split at h
    · obtain ⟨_, h⟩ := Server.if_throw_ok h
      cases h; rfl
    · cases h

private theorem sendKeyUpdateResponse_view {state next : State} {wire : ByteArray}
    (h : sendKeyUpdateResponse state = .ok (next, wire)) : view next = view state := by
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨pair, _, h⟩ := bind_ok h
    obtain ⟨_, _⟩ := pair
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h; rfl
  · cases h; rfl

private theorem acceptKeyUpdate_view {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    view next = view state := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  split at h
  · cases h; rfl
  · simp only [] at h
    split at h
    · cases h; rfl
    · exact (sendKeyUpdateResponse_view h).trans rfl

private theorem processHandshakeBuffer_history {state next : State} {wire : ByteArray}
    (h : processHandshakeBuffer state = .ok (next, wire)) : History state next := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact .refl _
  · rename_i message rest htake
    simp only [pure_bind] at h
    split at h
    · obtain ⟨_, h⟩ := Server.unless_ok h
      obtain ⟨_, h⟩ := Server.unless_ok h
      exact (History.single (.hello h (taken_canonical htake))).prepend_view rfl rfl
    · obtain ⟨_, h⟩ := Server.unless_ok h
      obtain ⟨_, h⟩ := Server.unless_ok h
      exact (History.single (.hello h (taken_canonical htake))).prepend_view rfl rfl
    · rename_i phase
      obtain ⟨_, h⟩ := Server.unless_ok h
      obtain ⟨_, h⟩ := Server.unless_ok h
      obtain ⟨_, hfinished, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩⟩ :=
        finishRequestedTicket_source h
      · exact (History.single (.finished phase hfinished (taken_canonical htake))).prepend_view rfl rfl
      · exact ((History.single (.finished phase hfinished (taken_canonical htake))).prepend_view
          rfl rfl).tail (.unchanged rfl rfl)
    · rename_i phase
      split at h
      · obtain ⟨_, h⟩ := Server.unless_ok h
        exact (History.single (.keyUpdate (before := { state with handshakeBuffer := {front := rest} })
          phase h)).prepend_view rfl rfl
      · cases h

private theorem processProtectedRecord_history {state next : State}
    {record : Record.RawRecord} {plaintext wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plaintext, wire)) :
    History state next := by
  unfold processProtectedRecord at h
  obtain ⟨initialKeys, selected, h⟩ := bind_ok h
  obtain ⟨opened, openedAt, h⟩ := bind_ok h
  obtain ⟨keys, plain⟩ := opened
  have selected : state.readKeys? = some initialKeys := by
    unfold requireReadKeys at selected
    split at selected
    · cases selected; assumption
    · cases selected
  have started : History state { state with readKeys? := some keys } :=
    History.single (.opened selected (Server.liftRecord_ok openedAt))
  simp only [pure_bind] at h
  split at h
  · cases h; exact started
  · split at h
    · obtain ⟨_, h⟩ := Server.unless_ok h
      obtain ⟨_, h⟩ := Server.unless_ok h
      obtain ⟨_, h⟩ := Server.if_throw_ok h
      cases h; exact started.tail (.unchanged rfl rfl)
    · obtain ⟨_, h⟩ := Server.if_throw_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨requested, hrequested, h⟩ := bind_ok h
      obtain ⟨prepared, hprepared, h⟩ := bind_ok h
      obtain ⟨pair, hhandshake, h⟩ := bind_ok h
      obtain ⟨finished, wire⟩ := pair
      cases h
      exact started.trans (((prepare_requested_history hrequested).trans
        ((prepare_history hprepared).trans (processHandshakeBuffer_history hhandshake))).prepend_view rfl rfl)
    · obtain ⟨_, h⟩ := Server.unless_ok h
      obtain ⟨pair, halert, h⟩ := bind_ok h
      obtain ⟨afterAlert, wire⟩ := pair
      cases h
      exact started.tail (.unchanged (processAlert_view halert).symm
        (processAlert_read halert).symm)
    · cases h

private theorem feedPlaintextClientHello_history {state next : State}
    {fragment wire : ByteArray}
    (h : feedPlaintextClientHello state fragment = .ok (next, wire)) : History state next := by
  unfold feedPlaintextClientHello at h
  obtain ⟨_, h⟩ := Server.if_throw_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  exact (processHandshakeBuffer_history h).prepend_view rfl rfl

private theorem processRecord_history {state next : State}
    {record : Record.RawRecord} {plaintext wire : ByteArray}
    (h : processRecord state record = .ok (next, plaintext, wire)) : History state next := by
  rcases Server.processRecord_source h with h | ⟨outer, phase, _, rfl, rfl, rfl⟩
  case inr => exact History.single (.unchanged rfl rfl)
  unfold processRegularRecord at h
  split at h <;> split at h
  all_goals first
    | exact processProtectedRecord_history h
    | (cases h)
    | (obtain ⟨pair, hp, h⟩ := bind_ok h
       obtain ⟨_, _⟩ := pair
       cases h
       exact feedPlaintextClientHello_history hp)
    | (obtain ⟨_, h⟩ := Server.unless_ok h
       first
       | (obtain ⟨pair, hp, h⟩ := bind_ok h
          obtain ⟨_, _⟩ := pair
          cases h
          exact History.single (.unchanged (processAlert_view hp).symm
            (processAlert_read hp).symm))
       | (obtain ⟨_, h⟩ := Server.unless_ok h
          obtain ⟨_, h⟩ := Server.if_throw_ok h
          cases h
          exact History.single (.unchanged rfl rfl)))

private theorem processRecords_history {records : List Record.RawRecord} :
    ∀ {state : State} {plaintext wire : ByteArray} {out : Output},
      processRecords state records plaintext wire = .ok out → History state out.state := by
  induction records with
  | nil => intro state plaintext wire out h; cases h; exact .refl _
  | cons record records ih =>
    intro state plaintext wire out h
    unfold processRecords at h
    split at h
    · cases h; exact .refl _
    · split at h
      · cases h
      · rename_i next clear outbound hrecord
        exact (processRecord_history hrecord).trans (ih h)

theorem feedWithFailure_history {state : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure state chunk = .ok out) : History state out.state := by
  obtain ⟨_, _, _, hp⟩ := Server.feedWithFailure_ok h
  exact (processRecords_history hp).prepend_view rfl rfl

theorem feed_history {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) : History state out.state := by
  unfold feed at h
  cases hf : feedWithFailure state chunk with
  | error failure => simp [hf, Except.mapError] at h
  | ok result =>
    simp only [hf, Except.mapError, Except.ok.injEq] at h
    cases h
    exact feedWithFailure_history hf

private theorem sealApplication_view {state : State} {plaintext : ByteArray} {out : Output}
    (h : sealApplication state plaintext = .ok out) : view out.state = view state := by
  unfold sealApplication at h
  obtain ⟨_, h⟩ := Server.unless_ok h
  obtain ⟨_, h⟩ := Server.if_throw_ok h
  split at h
  · cases h; rfl
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨pair, _, h⟩ := bind_ok h
    obtain ⟨_, _⟩ := pair
    cases h; rfl

private theorem closeNotify_view {state : State} {out : Output}
    (h : closeNotify state = .ok out) : view out.state = view state := by
  unfold closeNotify at h
  obtain ⟨_, h⟩ := Server.unless_ok h
  obtain ⟨_, h⟩ := Server.if_throw_ok h
  obtain ⟨pair, hp, h⟩ := bind_ok h
  obtain ⟨_, _⟩ := pair
  cases h
  exact emitCloseNotify_view hp

theorem step_history {state : State} {op : Op} {out : Output}
    (h : step state op = .ok out) : History state out.state ∨ out.state = state.terminate := by
  cases op with
  | feed chunk => exact .inl (feed_history h)
  | send plaintext => left; exact History.single (.unchanged (sealApplication_view h).symm
      (by
        unfold step sealApplication at h
        obtain ⟨_, h⟩ := Server.unless_ok h
        obtain ⟨_, h⟩ := Server.if_throw_ok h
        split at h
        · cases h; rfl
        · obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨pair, _, h⟩ := bind_ok h
          obtain ⟨_, _⟩ := pair
          cases h; rfl))
  | close => left; exact History.single (.unchanged (closeNotify_view h).symm
      (by unfold step closeNotify at h
          obtain ⟨_, h⟩ := Server.unless_ok h
          obtain ⟨_, h⟩ := Server.if_throw_ok h
          obtain ⟨pair, hp, h⟩ := bind_ok h
          obtain ⟨_, _⟩ := pair; cases h
          unfold emitCloseNotify at hp
          split at hp
          · cases hp; rfl
          · obtain ⟨_, _, hp⟩ := bind_ok hp
            obtain ⟨pair, _, hp⟩ := bind_ok hp
            obtain ⟨_, _⟩ := pair
            cases hp; rfl))
  | requestKeyUpdate peer =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, eq, _⟩ := requestKeyUpdate_epoch
        (state := state) (peer := peer) h
      rw [eq]
      exact .inl (History.single (.unchanged rfl rfl))
  | fatalAlert description => exact .inr (sealFatalAlert_terminated h)

/-- A successful run refines its actual authentication calls and, optionally,
one final erasure. No call may follow this last transition. -/
theorem run_history {ops : List Op} : ∀ {state : State} {out : Output},
    run state ops = .ok out →
    ∃ final, History state final ∧ (out.state = final ∨ out.state = final.terminate) := by
  induction ops with
  | nil => intro state out h; cases h; exact ⟨state, .refl _, .inl rfl⟩
  | cons op ops ih =>
    intro state out h
    unfold run at h
    split at h
    · cases h
    · rename_i intermediate hstep
      split at h
      · cases h
      · rename_i final hrun
        cases h
        rcases step_history hstep with advance | erased
        · obtain ⟨last, history, result⟩ := ih hrun
          exact ⟨last, advance.trans history, result⟩
        · rw [erased] at hrun
          obtain ⟨_, rfl⟩ := run_after_terminate hrun
          exact ⟨_, .refl _, .inr rfl⟩

/-- Certificate processing succeeds either with an explicitly permitted empty
list, or with the decoded list and an accepted path for its first certificate. -/
inductive CertificateResult (state : State) (policy : ClientAuthPolicy)
    (message : Handshake.Message) (transcript expected : ByteArray) : State → Prop where
  | empty {entries : Array Handshake.CertificateEntry}
      (messageType : (message.msgType == Handshake.certificateType) = true)
      (byteLimit : message.body.size ≤ policy.maximumCertificateBytes)
      (parsed : Handshake.parseClientCertificate message = .ok entries)
      (countLimit : entries.size ≤ policy.maximumCertificates)
      (empty : entries.isEmpty = true) (optional : policy.required = false) :
      CertificateResult state policy message transcript expected
        { state with
          transcript, expectedClientFinished? := some expected,
          clientCertificateReceived := true, pendingClientCertificates := #[],
          pendingVerifiedChain? := none, clientAuthenticationComplete := true }
  | chain {entries : Array Handshake.CertificateEntry}
      {certificates : Array TLS13.X509.Certificate} {path : TLS13.X509.Chain.VerifiedChain}
      (messageType : (message.msgType == Handshake.certificateType) = true)
      (byteLimit : message.body.size ≤ policy.maximumCertificateBytes)
      (parsed : Handshake.parseClientCertificate message = .ok entries)
      (countLimit : entries.size ≤ policy.maximumCertificates)
      (nonempty : entries.isEmpty = false)
      (decoded : entries.mapM (fun entry => TLS13.X509.Certificate.decode entry.der) =
        .ok certificates)
      (scheme : (Signing.compatibleOffers certificates[0]!.tbsCertificate.subjectPublicKeyInfo
        Handshake.clientCertificateVerifySchemes).isEmpty = false)
      (validated : TLS13.X509.Chain.validate policy.now certificates[0]!
        (certificates.extract 1 certificates.size) policy.trustStore
        10 128 .clientAuth policy.requireExplicitPurpose = .ok path) :
      CertificateResult state policy message transcript expected
        { state with
          transcript, expectedClientFinished? := some expected,
          clientCertificateReceived := true, pendingClientCertificates := certificates,
          pendingVerifiedChain? := some path }

/-- CertificateVerify checks the selected leaf and the transcript immediately
preceding this very message. Publication waits for Finished. -/
inductive SignatureResult (state : State) (message : Handshake.Message)
    (transcript expected : ByteArray) : State → Prop where
  | checked {verify : Handshake.CertificateVerify} {leaf : TLS13.X509.Certificate}
      {scheme : Signing.Scheme}
      (notVerified : state.clientAuthenticationComplete = false)
      (messageType : (message.msgType == Handshake.certificateVerifyType) = true)
      (parsed : Handshake.parseCertificateVerify message = .ok verify)
      (selected : state.pendingClientCertificates[0]? = some leaf)
      (decoded : Signing.schemeOfCode? verify.algorithm = some scheme)
      (offered : Handshake.clientCertificateVerifySchemes.contains verify.algorithm = true)
      (signature : TLS13.X509.Signature.verifyClientCertificateVerify
        leaf.tbsCertificate.subjectPublicKeyInfo (state.suite.hash.digest state.transcript)
        verify.signature state.suite.hash scheme = true) :
      SignatureResult state message transcript expected
        { state with
          transcript, expectedClientFinished? := some expected,
          clientAuthenticationComplete := true }

inductive AuthenticationResult (state : State) (message : Handshake.Message) : State → Prop where
  | certificate {policy : ClientAuthPolicy} {secret : ByteArray} {next : State}
      (configured : state.clientAuth = some policy)
      (secretPresent : state.clientHandshakeSecret? = some secret)
      (notReceived : state.clientCertificateReceived = false)
      (checked : CertificateResult state policy message (state.transcript ++ message.encoded)
        (finishedVerifyData secret (state.suite.hash.digest (state.transcript ++ message.encoded)) state.suite.hash) next) :
      AuthenticationResult state message next
  | signature {policy : ClientAuthPolicy} {secret : ByteArray} {next : State}
      (configured : state.clientAuth = some policy)
      (secretPresent : state.clientHandshakeSecret? = some secret)
      (received : state.clientCertificateReceived = true)
      (checked : SignatureResult state message (state.transcript ++ message.encoded)
        (finishedVerifyData secret (state.suite.hash.digest (state.transcript ++ message.encoded)) state.suite.hash) next) :
      AuthenticationResult state message next

private theorem liftHandshake_ok {α : Type} {value : α} {source : Except String α}
    (h : liftHandshake source = .ok value) : source = .ok value := by
  unfold liftHandshake at h
  cases source with
  | error error => cases h
  | ok result => cases h; rfl

private theorem certificate_result {state next : State} {policy : ClientAuthPolicy}
    {message : Handshake.Message} {transcript expected : ByteArray}
    (h : acceptClientCertificate state policy message transcript expected = .ok next) :
    CertificateResult state policy message transcript expected next := by
  unfold acceptClientCertificate at h
  obtain ⟨messageType, h⟩ := Server.unless_ok h
  obtain ⟨byteLimit, h⟩ := guard_ok h
  obtain ⟨entries, parsed, h⟩ := bind_ok h
  have decodedEntries : Handshake.parseClientCertificateDetailed message
      (some policy.maximumCertificates) = .ok entries := by
    cases result : Handshake.parseClientCertificateDetailed message (some policy.maximumCertificates)
      <;> rw [result] at parsed <;> cases parsed <;> rfl
  obtain ⟨unbounded, countLimit⟩ := Handshake.parseClientCertificate_of_bounded decodedEntries
  split at h
  · rename_i empty
    obtain ⟨optional, h⟩ := Server.if_throw_ok h
    cases h
    exact .empty messageType byteLimit unbounded countLimit empty optional
  · rename_i nonempty
    split at h
    · rename_i certificates decoded
      obtain ⟨scheme, h⟩ := Server.if_throw_ok h
      split at h
      · rename_i path validated
        cases h
        exact .chain messageType byteLimit unbounded countLimit
          (Bool.eq_false_iff.mpr nonempty) decoded scheme validated
      · cases h
    · cases h

private theorem signature_result {state next : State}
    {message : Handshake.Message} {transcript expected : ByteArray}
    (h : acceptClientCertificateVerify state message transcript expected = .ok next) :
    SignatureResult state message transcript expected next := by
  unfold acceptClientCertificateVerify at h
  obtain ⟨permitted, h⟩ := Server.unless_ok h
  have notVerified : state.clientAuthenticationComplete = false := by
    cases hv : state.clientAuthenticationComplete <;> simp_all
  have messageType : (message.msgType == Handshake.certificateVerifyType) = true := by
    simpa only [notVerified, Bool.not_false, Bool.true_and] using permitted
  obtain ⟨verify, parsed, h⟩ := bind_ok h
  split at h
  · rename_i leaf selected
    split at h
    · rename_i scheme decoded
      obtain ⟨valid, h⟩ := Server.unless_ok h
      obtain ⟨offered, signature⟩ := Bool.and_eq_true_iff.mp valid
      cases h
      exact .checked notVerified messageType (liftHandshake_ok parsed) selected decoded offered signature
    · cases h
  · cases h

theorem certificateAccepted_checks {state next : State} {message : Handshake.Message}
    (h : CertificateAccepted state next message) : AuthenticationResult state message next := by
  unfold CertificateAccepted acceptClientAuthentication at h
  split at h
  · rename_i policy configured
    split at h
    · rename_i secret secretPresent
      split at h
      · rename_i notReceived
        exact .certificate configured secretPresent (by simpa using notReceived)
          (certificate_result h)
      · rename_i received
        exact .signature configured secretPresent (by simpa using received)
          (signature_result h)
    · cases h
  · cases h

/-- Finished verifies the exact expected byte string and installs the pending
client application epoch. Authentication is required exactly when configured. -/
inductive FinishedResult (state : State) (message : Handshake.Message) : State → Prop where
  | checked {finished : Handshake.Finished} {expected : ByteArray}
      {keys : Record.TrafficKeys}
      (parsed : Handshake.parseFinished message state.suite.hash = .ok finished)
      (expectedPresent : state.expectedClientFinished? = some expected)
      (mac : finished.verifyData = expected)
      (keysPresent : state.clientApplicationKeys? = some keys)
      (authenticated : state.clientAuth.isSome = true →
        state.clientCertificateReceived = true ∧ state.clientAuthenticationComplete = true) :
      FinishedResult state message
        { state with
          phase := .connected, handshakeBuffer := {},
          x25519Private := .empty, p256Private := none, p384Private := none, p521Private := none,
          mlkemEntropy := none, signingKey := none, signingEntropy := {}, ticketConfig := none,
          readKeys? := some keys, clientApplicationKeys? := none,
          expectedClientFinished? := none, clientHandshakeSecret? := none,
          clientAuth := none, transcript := ByteArray.empty, pendingClientCertificates := #[],
          pendingVerifiedChain? := none, peerCertificates := state.pendingClientCertificates,
          verifiedPeerChain? := state.clientPathForFinished,
          clientCertificateVerified := state.clientPathForFinished.isSome,
          peerIdentity := if state.requestClientCertificate then state.pendingPeerIdentity else state.peerIdentity,
          pendingPeerIdentity := none, pendingPeerLeaf := none, pendingRequestedTicket := none,
          requestClientCertificate := false }

theorem acceptClientFinished_checks {state next : State} {message : Handshake.Message}
    (h : acceptClientFinished state message = .ok next) : FinishedResult state message next := by
  unfold acceptClientFinished at h
  obtain ⟨finished, parsed, h⟩ := bind_ok h
  split at h
  · rename_i expected expectedPresent
    obtain ⟨equal, h⟩ := Server.unless_ok h
    have mac := (Tls.Authentication.server_constantTimeEq_iff expected finished.verifyData).mp equal
    split at h
    · rename_i keys keysPresent
      by_cases enabled : state.clientAuth.isSome = true
      · simp only [if_pos enabled] at h
        obtain ⟨checked, h⟩ := Server.unless_ok h
        have received : state.clientCertificateReceived = true := by
          cases hr : state.clientCertificateReceived <;> simp_all
        have verified : state.clientAuthenticationComplete = true := by
          simpa only [received, Bool.true_and] using checked
        split at h
        · rename_i requested
          obtain ⟨_, h⟩ := Server.unless_ok h
          cases h
          simpa [requested] using
            (FinishedResult.checked (Server.liftFinishedHandshake_ok parsed) expectedPresent mac.symm keysPresent
              (fun _ => ⟨received, verified⟩))
        · rename_i requested
          cases h
          simpa [requested] using
            (FinishedResult.checked (Server.liftFinishedHandshake_ok parsed) expectedPresent mac.symm keysPresent
              (fun _ => ⟨received, verified⟩))
      · simp only [if_neg enabled, pure_bind] at h
        split at h
        · rename_i requested
          obtain ⟨_, h⟩ := Server.unless_ok h
          cases h
          simpa [requested] using
            (FinishedResult.checked (Server.liftFinishedHandshake_ok parsed) expectedPresent mac.symm keysPresent
              (fun e => False.elim (enabled e)))
        · rename_i requested
          cases h
          simpa [requested] using
            (FinishedResult.checked (Server.liftFinishedHandshake_ok parsed) expectedPresent mac.symm keysPresent
              (fun e => False.elim (enabled e)))
    · cases h
  · cases h

private def HelloFrame (before after : State) : Prop :=
  (after.phase = .waitingSecondClientHello ∨ after.phase = .waitingClientFinished) ∧
  after.clientAuth = before.clientAuth ∧
  after.clientCertificateReceived = before.clientCertificateReceived ∧
  after.clientAuthenticationComplete = before.clientAuthenticationComplete ∧
  after.pendingClientCertificates = before.pendingClientCertificates ∧
  after.peerCertificates = before.peerCertificates ∧
  after.clientCertificateVerified = before.clientCertificateVerified ∧
  after.verifiedPeerChain? = before.verifiedPeerChain?

private theorem completeSelectedClientHello_frame_auth {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup} {transcript wire : ByteArray}
    (h : completeSelectedClientHello state hello group transcript = .ok (next, wire)) :
    HelloFrame state next := by
  obtain ⟨phase, _, policy, received, verified, pending, peer, _, _, _, _, _, _, _, complete, _, path⟩ :=
    completeSelectedClientHello_frame h
  exact ⟨.inr phase, policy, received, complete, pending, peer, verified, path⟩

private theorem sendHelloRetryRequest_frame {state next : State}
    {message : Handshake.Message} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {wire : ByteArray}
    (h : sendHelloRetryRequest state message hello group = .ok (next, wire)) :
    HelloFrame state next := by
  unfold sendHelloRetryRequest at h
  simp only [pure_bind] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    cases h; exact ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h; exact ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hello_frame {state next : State} {message : Handshake.Message} {wire : ByteArray}
    (h : HelloAccepted state next message wire) :
    (state.phase = .waitingClientHello ∨ state.phase = .waitingSecondClientHello) ∧
      HelloFrame state next := by
  obtain ⟨hello, _, initial | retry⟩ := acceptedHello_source h
  · obtain ⟨phase, suite, group, _, completed | retried⟩ := initial
    · exact ⟨.inl phase, by simpa only [HelloFrame] using completeSelectedClientHello_frame_auth completed⟩
    · exact ⟨.inl phase, by simpa only [HelloFrame] using sendHelloRetryRequest_frame retried⟩
  · obtain ⟨phase, group, completed⟩ := retry
    exact ⟨.inr phase, completeSelectedClientHello_frame_auth completed⟩

/-- Every reachable pre-Finished state keeps the public peer list and
validated path empty, even after successfully processing CertificateVerify. -/
theorem History.before_finished {config : Config} {state : State}
    (history : History (start config) state) (unfinished : state.phase ≠ .connected) :
    state.verifiedPeerChain? = none ∧ state.clientCertificateVerified = false ∧
      state.peerCertificates = #[] := by
  induction history with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | tail prior event ih =>
    cases event with
    | unchanged same _ =>
      have phase := congrArg State.phase same
      obtain ⟨path, verified, peer⟩ := ih (fun done => unfinished (phase.symm.trans done))
      exact ⟨(congrArg State.verifiedPeerChain? same).symm.trans path,
        (congrArg State.clientCertificateVerified same).symm.trans verified,
        (congrArg State.peerCertificates same).symm.trans peer⟩
    | opened _ _ => exact ih unfinished
    | keyUpdate connected called =>
      exact False.elim (unfinished ((congrArg State.phase (acceptKeyUpdate_view called)).trans connected))
    | hello called _ =>
      obtain ⟨phase, _, _, _, _, _, list, flag, published⟩ := hello_frame called
      obtain ⟨path, verified, peer⟩ := ih (by rcases phase with p | p <;> rw [p] <;> decide)
      exact ⟨published.trans path, flag.trans verified, list.trans peer⟩
    | certificate phase called _ =>
      have same := (authentication_frame called).2.2.2.2.2
      obtain ⟨path, verified, peer⟩ := ih (by rw [phase]; decide)
      exact ⟨(congrArg State.verifiedPeerChain? same).trans path,
        (congrArg State.clientCertificateVerified same).trans verified,
        (congrArg State.peerCertificates same).trans peer⟩
    | requested phase _ called =>
      have before := ih (by rw [phase]; decide)
      unfold prepareRequestedClientFlight at called
      split at called
      · obtain ⟨⟨_, _⟩, _, called⟩ := bind_ok called
        cases called
        exact before
      · cases called
        exact before
    | finished _ called _ =>
      cases acceptClientFinished_checks called
      exact False.elim (unfinished rfl)

def CertificateSelection (config : Config) (state : State) : Prop :=
  ∃ before after message,
    History (start config) before ∧ before.phase = .waitingClientFinished ∧
    before.clientCertificateReceived = false ∧ CertificateAccepted before after message ∧
    Handshake.frame message.msgType message.body = .ok message ∧
    view state = view after

def AuthenticationSelection (config : Config) (state : State) : Prop :=
  ∃ before after message,
    History (start config) before ∧ before.phase = .waitingClientFinished ∧
    CertificateAccepted before after message ∧
    Handshake.frame message.msgType message.body = .ok message ∧ view state = view after

def FinishedSelection (config : Config) (state : State) : Prop :=
  ∃ before after message,
    History (start config) before ∧ before.phase = .waitingClientFinished ∧
    acceptClientFinished before message = .ok after ∧
    Handshake.frame message.msgType message.body = .ok message ∧ view state = view after

private structure Snapshot (config : Config) (state : State) : Prop where
  policy : state.phase ≠ .connected → state.clientAuth = config.clientAuth
  early : (state.phase = .waitingClientHello ∨ state.phase = .waitingSecondClientHello) →
    state.clientCertificateReceived = false
  pristine : state.clientCertificateReceived = false →
    state.clientAuthenticationComplete = false ∧ state.pendingClientCertificates = #[] ∧
      state.peerCertificates = #[]
  pending : state.phase = .waitingClientFinished → state.clientCertificateReceived = true →
    state.clientAuthenticationComplete = false → CertificateSelection config state
  authenticated : state.phase = .waitingClientFinished → state.clientCertificateReceived = true →
    state.clientAuthenticationComplete = true → AuthenticationSelection config state
  finished : state.phase = .connected → FinishedSelection config state

private theorem snapshot_transfer {config : Config} {state next : State}
    (snapshot : Snapshot config state) (same : view next = view state) : Snapshot config next := by
  have phase := congrArg State.phase same
  have policy := congrArg State.clientAuth same
  have received := congrArg State.clientCertificateReceived same
  have verified := congrArg State.clientAuthenticationComplete same
  have pending := congrArg State.pendingClientCertificates same
  have peer := congrArg State.peerCertificates same
  change next.phase = state.phase at phase
  change next.clientAuth = state.clientAuth at policy
  change next.clientCertificateReceived = state.clientCertificateReceived at received
  change next.clientAuthenticationComplete = state.clientAuthenticationComplete at verified
  change next.pendingClientCertificates = state.pendingClientCertificates at pending
  change next.peerCertificates = state.peerCertificates at peer
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro notConnected
    exact policy.trans (snapshot.policy (by simpa only [← phase] using notConnected))
  · intro early
    exact received.trans (snapshot.early (by simpa only [← phase] using early))
  · intro noReceived
    obtain ⟨a, b, c⟩ := snapshot.pristine (received.symm.trans noReceived)
    exact ⟨verified.trans a, pending.trans b, peer.trans c⟩
  · intro p r v
    obtain ⟨before, after, message, history, bp, br, call, canonical, eq⟩ :=
      snapshot.pending (phase.symm.trans p) (received.symm.trans r) (verified.symm.trans v)
    exact ⟨before, after, message, history, bp, br, call, canonical, same.trans eq⟩
  · intro p r v
    obtain ⟨before, after, message, history, bp, call, canonical, eq⟩ :=
      snapshot.authenticated (phase.symm.trans p) (received.symm.trans r) (verified.symm.trans v)
    exact ⟨before, after, message, history, bp, call, canonical, same.trans eq⟩
  · intro p
    obtain ⟨before, after, message, history, bp, call, canonical, eq⟩ := snapshot.finished (phase.symm.trans p)
    exact ⟨before, after, message, history, bp, call, canonical, same.trans eq⟩

private theorem snapshot_hello {config : Config} {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (snapshot : Snapshot config state) (call : HelloAccepted state next message wire) :
    Snapshot config next := by
  obtain ⟨beforePhase, afterPhase, policy, received, verified, pending, peer, _⟩ := hello_frame call
  have noReceived := snapshot.early beforePhase
  obtain ⟨noVerified, noPending, noPeer⟩ := snapshot.pristine noReceived
  have notConnected : state.phase ≠ .connected := by
    rcases beforePhase with a | a <;> rw [a] <;> decide
  refine ⟨fun _ => policy.trans (snapshot.policy notConnected),
    fun _ => received.trans noReceived,
    fun _ => ⟨verified.trans noVerified, pending.trans noPending, peer.trans noPeer⟩,
    ?_, ?_, ?_⟩
  · intro _ r _; rw [received, noReceived] at r; cases r
  · intro _ r _; rw [received, noReceived] at r; cases r
  · intro connected
    rcases afterPhase with p | p <;> rw [p] at connected <;> cases connected

private theorem snapshot_certificate {config : Config} {state next : State}
    {message : Handshake.Message} (history : History (start config) state)
    (snapshot : Snapshot config state) (phase : state.phase = .waitingClientFinished)
    (call : CertificateAccepted state next message)
    (canonical : Handshake.frame message.msgType message.body = .ok message) : Snapshot config next := by
  have frame := authentication_frame call
  have nextPhase := frame.1.trans phase
  have nextReceived : next.clientCertificateReceived = true := by
    cases certificateAccepted_checks call with
    | certificate _ _ _ checked => cases checked <;> rfl
    | signature _ _ received checked => cases checked; exact received
  refine ⟨fun _ => frame.2.1.trans (snapshot.policy (by rw [phase]; decide)),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro early
    rcases early with p | p <;> rw [nextPhase] at p <;> cases p
  · intro r; rw [nextReceived] at r; cases r
  · intro _ _ unverified
    have notReceived : state.clientCertificateReceived = false := by
      cases certificateAccepted_checks call with
      | certificate _ _ notReceived _ => exact notReceived
      | signature _ _ _ checked => cases checked; cases unverified
    exact ⟨state, next, message, history, phase, notReceived, call, canonical, rfl⟩
  · intro _ _ _
    exact ⟨state, next, message, history, phase, call, canonical, rfl⟩
  · intro connected; rw [nextPhase] at connected; cases connected

private theorem snapshot_finished {config : Config} {state next : State}
    {message : Handshake.Message} (history : History (start config) state)
    (snapshot : Snapshot config state) (phase : state.phase = .waitingClientFinished)
    (call : acceptClientFinished state message = .ok next)
    (canonical : Handshake.frame message.msgType message.body = .ok message) : Snapshot config next := by
  have result := acceptClientFinished_checks call
  cases result
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact False.elim (h rfl)
  · intro h; rcases h with h | h <;> cases h
  · intro noReceived
    have pristine := snapshot.pristine noReceived
    exact ⟨pristine.1, rfl, pristine.2.1⟩
  · intro h; cases h
  · intro h; cases h
  · intro _
    exact ⟨state, _, message, history, phase, call, canonical, rfl⟩

private theorem snapshot_no_policy_received {config : Config} {state : State}
    (snapshot : Snapshot config state) (phase : state.phase = .waitingClientFinished)
    (absent : state.clientAuth = none) : state.clientCertificateReceived = false := by
  by_cases received : state.clientCertificateReceived = false
  · exact received
  · have received : state.clientCertificateReceived = true := by
      cases h : state.clientCertificateReceived <;> simp_all
    have impossible {before after : State} {message : Handshake.Message}
        (called : CertificateAccepted before after message) (same : view state = view after) : False := by
      have framed := (authentication_frame called).2.1
      have policy := congrArg State.clientAuth same
      change state.clientAuth = after.clientAuth at policy
      have missing := framed.symm.trans (policy.symm.trans absent)
      cases certificateAccepted_checks called with
      | certificate configured _ _ _ => rw [configured] at missing; cases missing
      | signature configured _ _ _ => rw [configured] at missing; cases missing
    cases verified : state.clientAuthenticationComplete with
    | false =>
      obtain ⟨_, _, _, _, _, _, called, _, same⟩ := snapshot.pending phase received verified
      exact False.elim (impossible called same)
    | true =>
      obtain ⟨_, _, _, _, _, called, _, same⟩ := snapshot.authenticated phase received verified
      exact False.elim (impossible called same)

private theorem snapshot_requested {config : Config} {state next : State}
    (snapshot : Snapshot config state) (phase : state.phase = .waitingClientFinished)
    (absent : state.clientAuth = none) (called : prepareRequestedClientFlight state = .ok next) :
    Snapshot config next := by
  obtain ⟨nextPhase, policy, received, verified, pending, peer, _, _⟩ := requested_frame called
  have current := nextPhase.trans phase
  have noReceived := snapshot_no_policy_received snapshot phase absent
  have pristine := snapshot.pristine noReceived
  refine ⟨fun _ => policy.trans (snapshot.policy (by rw [phase]; decide)), ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact received.trans noReceived
  · intro _; exact ⟨verified.trans pristine.1, pending.trans pristine.2.1, peer.trans pristine.2.2⟩
  · intro _ r _; rw [received, noReceived] at r; cases r
  · intro _ r _; rw [received, noReceived] at r; cases r
  · intro connected; rw [current] at connected; cases connected

private theorem history_snapshot {config : Config} {state : State}
    (history : History (start config) state) : Snapshot config state := by
  induction history with
  | refl =>
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    all_goals intro h; cases h
  | tail prior event ih =>
    cases event with
    | unchanged same _ => exact snapshot_transfer ih same.symm
    | opened _ _ => exact snapshot_transfer ih rfl
    | keyUpdate _ called => exact snapshot_transfer ih (acceptKeyUpdate_view called)
    | hello called _ => exact snapshot_hello ih called
    | certificate phase called canonical => exact snapshot_certificate prior ih phase called canonical
    | requested phase absent called => exact snapshot_requested ih phase absent called
    | finished phase called canonical => exact snapshot_finished prior ih phase called canonical

theorem History.connected_finished {config : Config} {state : State}
    (history : History (start config) state) (connected : state.phase = .connected) :
    FinishedSelection config state := (history_snapshot history).finished connected

/-- Terminal erasure leaves intact the evidence of authentication after
Finished, including the elected certificate chain. -/
theorem run_connected_finished {config : Config} {ops : List Op} {out : Output}
    (executed : run (start config) ops = .ok out) (connected : out.state.phase = .connected) :
    FinishedSelection config out.state := by
  obtain ⟨final, history, active | erased⟩ := run_history executed
  · rw [active] at connected ⊢
    exact history.connected_finished connected
  · rw [erased] at connected ⊢
    obtain ⟨before, after, message, prior, phase, checked, canonical, same⟩ :=
      history.connected_finished connected
    refine ⟨before, after, message, prior, phase, checked, canonical, ?_⟩
    have kept := congrArg (fun s => view (State.terminate s)) same
    cases acceptClientFinished_checks checked
    exact kept

theorem History.pending_certificate {config : Config} {state : State}
    (history : History (start config) state) (phase : state.phase = .waitingClientFinished)
    (received : state.clientCertificateReceived = true)
    (notVerified : state.clientAuthenticationComplete = false) : CertificateSelection config state :=
  (history_snapshot history).pending phase received notVerified

theorem History.verified_authentication {config : Config} {state : State}
    (history : History (start config) state) (phase : state.phase = .waitingClientFinished)
    (received : state.clientCertificateReceived = true)
    (verified : state.clientAuthenticationComplete = true) : AuthenticationSelection config state :=
  (history_snapshot history).authenticated phase received verified

theorem History.configured_policy {config : Config} {state : State}
    (history : History (start config) state) (notConnected : state.phase ≠ .connected) :
    state.clientAuth = config.clientAuth := (history_snapshot history).policy notConnected

theorem History.unreceived_fields {config : Config} {state : State}
    (history : History (start config) state) (notReceived : state.clientCertificateReceived = false) :
    state.clientAuthenticationComplete = false ∧ state.pendingClientCertificates = #[] ∧
      state.peerCertificates = #[] := (history_snapshot history).pristine notReceived

theorem History.no_policy_received {config : Config} {state : State}
    (history : History (start config) state) :
    state.phase ≠ .connected → state.clientAuth = none → state.clientCertificateReceived = false := by
  induction history with
  | refl => intro _ _; rfl
  | tail prior event ih =>
    intro notConnected noPolicy
    cases event with
    | unchanged same read =>
      have phase := congrArg State.phase same
      have policy := congrArg State.clientAuth same
      have received := congrArg State.clientCertificateReceived same
      simp only [view] at phase policy received
      exact received.symm.trans (ih (by simpa only [phase] using notConnected)
        (policy.trans noPolicy))
    | opened _ _ => exact ih notConnected noPolicy
    | keyUpdate connected called =>
      have phase := congrArg State.phase (acceptKeyUpdate_view called)
      exact False.elim (notConnected (phase.trans connected))
    | hello called _ =>
      have frame := hello_frame called
      exact frame.2.2.2.1.trans ((history_snapshot prior).early frame.1)
    | certificate _ called _ =>
      have frame := authentication_frame called
      have absent := frame.2.1.symm.trans noPolicy
      cases certificateAccepted_checks called with
      | certificate configured _ _ _ => rw [configured] at absent; cases absent
      | signature configured _ _ _ => rw [configured] at absent; cases absent
    | requested _ _ called =>
      have frame := requested_frame called
      exact frame.2.2.1.trans (ih (by simpa only [← frame.1] using notConnected)
        (frame.2.1.symm.trans noPolicy))
    | finished _ called _ =>
      cases acceptClientFinished_checks called
      exact False.elim (notConnected rfl)

/-- An application fragment delivered by its actual successful record open in
a reachable, connected, still-readable source state. -/
structure Delivery (config : Config) where
  before : State
  keys : Record.TrafficKeys
  nextKeys : Record.TrafficKeys
  record : Record.RawRecord
  plaintext : Record.Plaintext
  history : History (start config) before
  connected : before.phase = .connected
  available : before.peerClosed = false
  noInterleaving : before.handshakeBuffer.isEmpty = true
  selectedKeys : before.readKeys? = some keys
  opened : Record.«open» keys record = .ok (nextKeys, plaintext)
  application : plaintext.contentType = .applicationData

def deliveryBytes {config : Config} (events : List (Delivery config)) : ByteArray :=
  events.foldr (fun event rest => event.plaintext.fragment ++ rest) ByteArray.empty

theorem deliveryBytes_append {config : Config} (first second : List (Delivery config)) :
    deliveryBytes (first ++ second) = deliveryBytes first ++ deliveryBytes second := by
  induction first with
  | nil => simp [deliveryBytes]
  | cons event rest ih =>
    simp only [List.cons_append, deliveryBytes, List.foldr_cons] at *
    rw [ih, ByteArray.append_assoc]

private theorem requireReadKeys_selected {state : State} {keys : Record.TrafficKeys}
    (h : requireReadKeys state = .ok keys) : state.readKeys? = some keys := by
  unfold requireReadKeys at h
  split at h
  · cases h; assumption
  · cases h

/-- The exact pre-open state and ciphertext determine all the data in a delivery. -/
def Delivery.source {config : Config} (event : Delivery config) : State × Record.RawRecord :=
  (event.before, event.record)

private theorem Delivery.source_injective {config : Config} (x y : Delivery config)
    (same : x.source = y.source) : x = y := by
  rcases x with ⟨before, keys, next, record, plaintext, _, _, _, _, selected, opened, _⟩
  rcases y with ⟨before', keys', next', record', plaintext', _, _, _, _, selected', opened', _⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  cases Option.some.inj (selected.symm.trans selected')
  cases Except.ok.inj (opened.symm.trans opened')
  rfl

/-- Called only after a successful record step. Classify by inner content type,
so even an application record with an empty fragment contributes one entry. -/
private def recordDeliverySources (state : State) (record : Record.RawRecord) :
    List (State × Record.RawRecord) :=
  match record.contentType with
  | .applicationData =>
    if state.peerClosed then [] else
    match state.readKeys? with
    | some keys =>
      match Record.«open» keys record with
      | .ok (_, plaintext) =>
        match plaintext.contentType with
        | .applicationData => if state.phase == .connected then [(state, record)] else []
        | _ => []
      | .error _ => []
    | none => []
  | _ => []

/-- Project the pre-open state and ciphertext of each delivered application
record from the same execution used to collect write epochs. -/
def runDeliverySources (state : State) (ops : List Op) : List (State × Record.RawRecord) :=
  replayRun (fun s r _ => recordDeliverySources s r) (fun _ _ => []) state ops

/-- The delivery list must match the execution record for record, including
order and multiplicity. Proofs attached to a delivery cannot affect its identity. -/
def RunDeliveries (config : Config) (ops : List Op) (events : List (Delivery config)) : Prop :=
  (∃ out, run (start config) ops = .ok out) ∧
  events.map Delivery.source = runDeliverySources (start config) ops

theorem RunDeliveries.unique {config : Config} {ops : List Op} {xs ys : List (Delivery config)}
    (hx : RunDeliveries config ops xs) (hy : RunDeliveries config ops ys) : xs = ys :=
  (List.map_inj_right Delivery.source_injective).mp (hx.2.trans hy.2.symm)

private theorem processProtectedRecord_deliveries {config : Config}
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire))
    (outer : record.contentType = .applicationData)
    (history : History (start config) state) :
    ∃ events : List (Delivery config), events.map Delivery.source = recordDeliverySources state record ∧
      plain = deliveryBytes events := by
  unfold processProtectedRecord at h
  obtain ⟨keys, selected, h⟩ := bind_ok h
  obtain ⟨⟨nextKeys, plaintext⟩, opened, h⟩ := bind_ok h
  simp only [pure_bind] at h
  simp only [recordDeliverySources, outer, requireReadKeys_selected selected, Server.liftRecord_ok opened]
  split at h
  · rename_i closed
    have peerClosed : state.peerClosed = true := (Bool.and_eq_true_iff.mp closed).2
    cases h; exact ⟨[], by simp [*], rfl⟩
  · rename_i available
    split at h
    · rename_i application
      obtain ⟨connected, h⟩ := Server.unless_ok h
      obtain ⟨unfragmented, h⟩ := Server.unless_ok h
      obtain ⟨_, h⟩ := Server.if_throw_ok h
      have phase : state.phase = .connected := Server.phase_eq_of_beq connected
      have notClosed : state.peerClosed = false := by
        have notClosed : ¬state.peerClosed = true := by
          simpa only [phase, show (Phase.connected == Phase.connected) = true from rfl,
            Bool.true_and] using available
        exact Bool.eq_false_iff.mpr notClosed
      cases h
      let event : Delivery config := {
        before := state, keys, nextKeys, record, plaintext, history,
        connected := phase, available := notClosed, noInterleaving := unfragmented,
        selectedKeys := requireReadKeys_selected selected,
        opened := Server.liftRecord_ok opened, application }
      exact ⟨[event], by simp [event, Delivery.source, notClosed, application, connected], ByteArray.append_empty.symm⟩
    · obtain ⟨_, h⟩ := Server.if_throw_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
      cases h; exact ⟨[], by simp [*], rfl⟩
    · obtain ⟨_, h⟩ := Server.unless_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
      cases h; exact ⟨[], by simp [*], rfl⟩
    · cases h

private theorem processRecord_deliveries {config : Config}
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (history : History (start config) state) :
    ∃ events : List (Delivery config), events.map Delivery.source = recordDeliverySources state record ∧
      plain = deliveryBytes events := by
  rcases Server.processRecord_source h with h | ⟨outer, phase, _, rfl, rfl, rfl⟩
  case inr =>
    refine ⟨[], ?_, rfl⟩
    unfold recordDeliverySources
    simp only [outer, phase, Bool.false_eq_true, ite_false]
    repeat' first | split | rfl
  unfold processRegularRecord at h
  split at h <;> split at h
  all_goals first
    | exact processProtectedRecord_deliveries h (by assumption) history
    | cases h
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h; cases h; exact ⟨[], by simp [recordDeliverySources, *], rfl⟩)
    | (obtain ⟨_, h⟩ := Server.unless_ok h
       first
       | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h; cases h; exact ⟨[], by simp [recordDeliverySources, *], rfl⟩)
       | (obtain ⟨_, h⟩ := Server.unless_ok h
          obtain ⟨_, h⟩ := Server.if_throw_ok h
          cases h; exact ⟨[], by simp [recordDeliverySources, *], rfl⟩))

private theorem processRecords_deliveries {config : Config} {records : List Record.RawRecord} :
    ∀ {state : State} {plain wire : ByteArray} {out : Output},
      processRecords state records plain wire = .ok out → History (start config) state →
      ∃ events : List (Delivery config),
        events.map Delivery.source = replayRecords (fun s r _ => recordDeliverySources s r) state records ∧
        out.plaintext = plain ++ deliveryBytes events := by
  induction records with
  | nil => intro state plain wire out h history; cases h; exact ⟨[], rfl, ByteArray.append_empty.symm⟩
  | cons record rest ih =>
    intro state plain wire out h history
    unfold processRecords at h
    split at h
    · rename_i closed
      cases h; exact ⟨[], by simp [replayRecords, closed], ByteArray.append_empty.symm⟩
    · rename_i available
      split at h
      · cases h
      · rename_i next clear outbound called
        obtain ⟨first, hfirst, firstBytes⟩ := processRecord_deliveries called history
        obtain ⟨more, hmore, moreBytes⟩ := ih h (history.trans (processRecord_history called))
        refine ⟨first ++ more, ?_, ?_⟩
        · simp only [replayRecords, ite_eq_right available, called, List.map_append, hfirst, hmore]
        · rw [moreBytes, firstBytes, deliveryBytes_append, ByteArray.append_assoc]

private theorem feedWithFailure_deliveries_exact {config : Config} {state : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure state chunk = .ok out) (history : History (start config) state) :
    ∃ events : List (Delivery config),
      events.map Delivery.source = replayFeed (fun s r _ => recordDeliverySources s r) state chunk ∧
      out.plaintext = deliveryBytes events := by
  obtain ⟨_, _, decoded, hp⟩ := Server.feedWithFailure_ok h
  obtain ⟨events, sources, result⟩ := processRecords_deliveries hp (history.tail (.unchanged rfl rfl))
  exact ⟨events, by simpa only [replayFeed, decoded] using sources, by simpa using result⟩

theorem feedWithFailure_deliveries {config : Config} {state : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure state chunk = .ok out) (history : History (start config) state) :
    ∃ events : List (Delivery config), out.plaintext = deliveryBytes events := by
  obtain ⟨events, _, bytes⟩ := feedWithFailure_deliveries_exact h history
  exact ⟨events, bytes⟩

private theorem feed_deliveries_exact {config : Config} {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) (history : History (start config) state) :
    ∃ events : List (Delivery config),
      events.map Delivery.source = replayFeed (fun s r _ => recordDeliverySources s r) state chunk ∧
      out.plaintext = deliveryBytes events := by
  unfold feed at h
  cases hf : feedWithFailure state chunk with
  | error failure => simp [hf, Except.mapError] at h
  | ok result =>
    simp only [hf, Except.mapError, Except.ok.injEq] at h
    cases h
    exact feedWithFailure_deliveries_exact hf history

theorem feed_deliveries {config : Config} {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) (history : History (start config) state) :
    ∃ events : List (Delivery config), out.plaintext = deliveryBytes events := by
  obtain ⟨events, _, bytes⟩ := feed_deliveries_exact h history
  exact ⟨events, bytes⟩

private theorem step_deliveries_exact {config : Config} {state : State} {op : Op} {out : Output}
    (h : step state op = .ok out) (history : History (start config) state) :
    ∃ events : List (Delivery config),
      events.map Delivery.source = replayStep (fun s r _ => recordDeliverySources s r) (fun _ _ => []) state op ∧
      out.plaintext = deliveryBytes events := by
  cases op with
  | feed _ => exact feed_deliveries_exact h history
  | send _ => exact ⟨[], rfl, Server.sealApplication_plaintext h⟩
  | close => exact ⟨[], rfl, Server.closeNotify_plaintext h⟩
  | requestKeyUpdate peer =>
      exact ⟨[], rfl, (requestKeyUpdate_ok (state := state) (peer := peer) h).2.2.2.2⟩
  | fatalAlert _ => exact ⟨[], rfl, Server.sealFatalAlert_plaintext h⟩

theorem step_deliveries {config : Config} {state : State} {op : Op} {out : Output}
    (h : step state op = .ok out) (history : History (start config) state) :
    ∃ events : List (Delivery config), out.plaintext = deliveryBytes events := by
  obtain ⟨events, _, bytes⟩ := step_deliveries_exact h history
  exact ⟨events, bytes⟩

private theorem run_deliveries_exact {config : Config} {ops : List Op} : ∀ {state : State} {out : Output},
    run state ops = .ok out → History (start config) state →
    ∃ events : List (Delivery config),
      events.map Delivery.source = runDeliverySources state ops ∧
      out.plaintext = deliveryBytes events := by
  induction ops with
  | nil => intro state out h history; cases h; exact ⟨[], rfl, rfl⟩
  | cons op rest ih =>
    intro state out h history
    unfold run at h
    split at h
    · cases h
    · rename_i intermediate called
      split at h
      · cases h
      · rename_i final calledRest
        obtain ⟨events, hfirst, eventsBytes⟩ := step_deliveries_exact called history
        have moreEvents : ∃ more : List (Delivery config),
            more.map Delivery.source = runDeliverySources intermediate.state rest ∧
              final.plaintext = deliveryBytes more := by
          rcases step_history called with advance | erased
          · exact ih calledRest (history.trans advance)
          · rw [erased] at calledRest
            obtain ⟨rfl, rfl⟩ := run_after_terminate calledRest
            exact ⟨[], rfl, rfl⟩
        obtain ⟨more, hmore, moreBytes⟩ := moreEvents
        cases h
        exact ⟨events ++ more,
          by simp only [runDeliverySources, replayRun, called, List.map_append, hfirst, hmore],
          by simp only [deliveryBytes_append, eventsBytes, moreBytes]⟩

theorem run_deliveries {config : Config} {ops : List Op} : ∀ {state : State} {out : Output},
    run state ops = .ok out → History (start config) state →
    ∃ events : List (Delivery config), out.plaintext = deliveryBytes events := by
  intro state out h history
  obtain ⟨events, _, bytes⟩ := run_deliveries_exact h history
  exact ⟨events, bytes⟩

/-- Exact execution history and its concatenated plaintext. -/
theorem start_run_deliveries_exact {config : Config} {ops : List Op} {out : Output}
    (executed : run (start config) ops = .ok out) :
    ∃ events : List (Delivery config),
      RunDeliveries config ops events ∧ out.plaintext = deliveryBytes events := by
  obtain ⟨events, sources, bytes⟩ := run_deliveries_exact executed (.refl _)
  exact ⟨events, ⟨⟨out, executed⟩, sources⟩, bytes⟩

/-- The complete output is the ordered concatenation of actual authenticated
application-record opens, for any successful, single-owner operation sequence. -/
theorem start_run_deliveries {config : Config} {ops : List Op} {out : Output}
    (executed : run (start config) ops = .ok out) :
    ∃ events : List (Delivery config), out.plaintext = deliveryBytes events :=
  run_deliveries executed (.refl _)

private theorem acceptKeyUpdate_read_source {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    ∃ keys updated, state.readKeys? = some keys ∧ next.readKeys? = some updated ∧
      keys.update = .ok updated := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨keys, selected, h⟩ := bind_ok h
  obtain ⟨updated, changed, h⟩ := bind_ok h
  refine ⟨keys, updated, requireReadKeys_selected selected, ?_, Server.liftRecord_ok changed⟩
  split at h
  · cases h; rfl
  · simp only [] at h
    split at h
    · cases h; rfl
    · exact Server.sendKeyUpdateResponse_readKeys h

/-- An inbound application epoch is installed by this connection's accepted
Finished, and subsequently changes only through actual reads or KeyUpdates. -/
inductive ApplicationReadKeys (config : Config) (session : View) : Record.TrafficKeys → Prop where
  | established {before next : State} {message : Handshake.Message} {keys : Record.TrafficKeys}
      (history : History (start config) before) (phase : before.phase = .waitingClientFinished)
      (finished : acceptClientFinished before message = .ok next)
      (canonical : Handshake.frame message.msgType message.body = .ok message)
      (selected : next.readKeys? = some keys) (same : session = view next) :
      ApplicationReadKeys config session keys
  | opened {keys next : Record.TrafficKeys} {record : Record.RawRecord}
      {plaintext : Record.Plaintext}
      (prior : ApplicationReadKeys config session keys)
      (read : Record.«open» keys record = .ok (next, plaintext)) :
      ApplicationReadKeys config session next
  | updated {keys next : Record.TrafficKeys}
      (prior : ApplicationReadKeys config session keys) (update : keys.update = .ok next) :
      ApplicationReadKeys config session next

theorem History.application_read_keys {config : Config} {state : State}
    (history : History (start config) state) :
    ∀ {keys : Record.TrafficKeys}, state.phase = .connected → state.readKeys? = some keys →
      ApplicationReadKeys config (view state) keys := by
  induction history with
  | refl => intro keys connected; cases connected
  | tail prior event ih =>
    intro keys connected selected
    cases event with
    | unchanged same read =>
      have phase := congrArg State.phase same
      simp only [view] at phase
      rw [← same]
      exact ih (phase.trans connected) (read.trans selected)
    | opened stored opened =>
      have equal := Option.some.inj selected
      subst keys
      exact .opened (ih connected stored) opened
    | keyUpdate phase updated =>
      obtain ⟨old, next, before, after, changed⟩ := acceptKeyUpdate_read_source updated
      have equal := Option.some.inj (after.symm.trans selected)
      subst keys
      rw [acceptKeyUpdate_view updated]
      exact .updated (ih phase before) changed
    | hello accepted _ =>
      rcases (hello_frame accepted).2.1 with p | p <;> rw [p] at connected <;> cases connected
    | certificate phase accepted _ =>
      have resultPhase := (authentication_frame accepted).1.trans phase
      rw [resultPhase] at connected
      cases connected
    | requested phase _ called =>
      have resultPhase := (requested_frame called).1.trans phase
      rw [resultPhase] at connected
      cases connected
    | finished phase accepted canonical => exact .established prior phase accepted canonical selected rfl

theorem Delivery.application_read_keys {config : Config} (event : Delivery config) :
    ApplicationReadKeys config (view event.before) event.keys :=
  event.history.application_read_keys event.connected event.selectedKeys

/-- The exact ClientHello flight that installed a pending receiving epoch. -/
def HelloContext (before : State) (hello : Handshake.ClientHello)
    (transcriptPrefix : ByteArray) : Prop :=
  ∃ message : Handshake.Message,
    Handshake.frame message.msgType message.body = .ok message ∧
    Handshake.parseClientHello message = .ok hello ∧
    ((before.phase = .waitingClientHello ∧ transcriptPrefix = message.encoded) ∨
      (before.phase = .waitingSecondClientHello ∧
        transcriptPrefix = before.transcript ++ message.encoded)) ∧
    ∃ after wire, HelloAccepted before after message wire

def NegotiatedApplicationKeys (config : Config) (keys : Record.TrafficKeys) : Prop :=
  ∃ original before after hello group transcriptPrefix wire,
    History (start config) original ∧ before = {original with suite := before.suite} ∧
    completeSelectedClientHello before hello group transcriptPrefix = .ok (after, wire) ∧
    after.clientApplicationKeys? = some keys ∧ HelloContext original hello transcriptPrefix

private def ephemerals (s : State) :=
  (s.x25519Private, s.p256Private, s.p384Private, s.p521Private, s.mlkemEntropy)

private theorem sendHelloRetryRequest_keys {state next : State}
    {message : Handshake.Message} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {wire : ByteArray}
    (h : sendHelloRetryRequest state message hello group = .ok (next, wire)) :
    next.clientApplicationKeys? = state.clientApplicationKeys? ∧
      ephemerals next = ephemerals state := by
  unfold sendHelloRetryRequest at h
  simp only [pure_bind] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

private theorem hello_negotiated_application_keys {config : Config} {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (history : History (start config) state)
    (previous : ∀ keys, state.clientApplicationKeys? = some keys → NegotiatedApplicationKeys config keys)
    (called : HelloAccepted state next message wire)
    (canonical : Handshake.frame message.msgType message.body = .ok message)
    {keys : Record.TrafficKeys}
    (selected : next.clientApplicationKeys? = some keys) : NegotiatedApplicationKeys config keys := by
  obtain ⟨hello, parsed, initial | retry⟩ := acceptedHello_source called
  · obtain ⟨phase, suite, group, _, completed | retried⟩ := initial
    · exact ⟨state, {state with suite}, next, hello, group, message.encoded, wire, history, rfl, completed, selected,
        message, canonical, decodeClientHello_ok parsed, .inl ⟨phase, rfl⟩, next, wire, called⟩
    · exact previous keys ((sendHelloRetryRequest_keys retried).1.symm.trans selected)
  · obtain ⟨phase, group, completed⟩ := retry
    exact ⟨state, state, next, hello, group, state.transcript ++ message.encoded, wire,
      history, rfl, completed, selected, message, canonical, decodeClientHello_ok parsed, .inr ⟨phase, rfl⟩,
      next, wire, called⟩

theorem History.negotiated_application_keys {config : Config} {state : State}
    (history : History (start config) state) :
    ∀ {keys : Record.TrafficKeys}, state.clientApplicationKeys? = some keys →
      NegotiatedApplicationKeys config keys := by
  induction history with
  | refl => intro keys selected; cases selected
  | tail prior event ih =>
    intro keys selected
    cases event with
    | unchanged same _ =>
      have retained := congrArg State.clientApplicationKeys? same
      exact ih (retained.trans selected)
    | opened _ _ => exact ih selected
    | keyUpdate _ called =>
      have retained := congrArg State.clientApplicationKeys? (acceptKeyUpdate_view called)
      exact ih (retained.symm.trans selected)
    | hello called canonical =>
      exact hello_negotiated_application_keys prior (fun _ => ih) called canonical selected
    | certificate _ called _ => exact ih ((authentication_frame called).2.2.2.1.symm.trans selected)
    | requested _ _ called => exact ih ((requested_frame called).2.2.2.2.2.2.2.symm.trans selected)
    | finished _ called _ => cases acceptClientFinished_checks called; cases selected

/-- A retry transcript starts with two canonical frames, the synthetic
message_hash and the HelloRetryRequest. -/
def RetryPrefix (state : State) : Prop :=
  ∃ hash retry : Handshake.Message,
    Handshake.frame hash.msgType hash.body = .ok hash ∧
    hash.msgType = Handshake.messageHashType ∧
    Handshake.frame retry.msgType retry.body = .ok retry ∧
    state.transcript = hash.encoded ++ retry.encoded

private theorem retry_prefix {state next : State} {message : Handshake.Message}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup} {wire : ByteArray}
    (called : sendHelloRetryRequest state message hello group = .ok (next, wire)) :
    RetryPrefix next := by
  obtain ⟨retry, hash, encoded, frame, transcript, _⟩ := sendHelloRetryRequest_messageHash called
  have canonical := Handshake.decode_canonical (Handshake.decode_frame frame)
  have kind : hash.msgType = Handshake.messageHashType :=
    congrArg Handshake.Message.msgType (Handshake.frame_spec frame).2
  exact ⟨hash, retry, canonical, kind,
    Handshake.decode_canonical (Handshake.encodeHelloRetryRequest_decode encoded), transcript⟩

private theorem hello_retry {state next : State} {message : Handshake.Message}
    {wire : ByteArray} (called : HelloAccepted state next message wire)
    (phase : next.phase = .waitingSecondClientHello) :
    RetryPrefix next ∧ state.phase = .waitingClientHello ∧ ephemerals next = ephemerals state := by
  have noComplete {state : State} {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
      {transcriptPrefix wire : ByteArray}
      (completed : completeSelectedClientHello state hello group transcriptPrefix = .ok (next, wire)) :
      False := by
    have completedPhase := (completeSelectedClientHello_frame completed).1
    rw [completedPhase] at phase
    cases phase
  obtain ⟨_, _, initial | retry⟩ := acceptedHello_source called
  · obtain ⟨prior, _, _, _, completed | retried⟩ := initial
    · exact False.elim (noComplete completed)
    · exact ⟨retry_prefix retried, prior, (sendHelloRetryRequest_keys retried).2⟩
  · obtain ⟨_, _, completed⟩ := retry
    exact False.elim (noComplete completed)

private theorem hello_retry_prefix {state next : State} {message : Handshake.Message}
    {wire : ByteArray} (called : HelloAccepted state next message wire)
    (phase : next.phase = .waitingSecondClientHello) : RetryPrefix next :=
  (hello_retry called phase).1

/-- Neither waiting phase has consumed the configured key exchange material.
In particular a retry changes the transcript without replacing those inputs. -/
theorem History.waiting_ephemerals {config : Config} {state : State}
    (history : History (start config) state)
    (waiting : state.phase = .waitingClientHello ∨ state.phase = .waitingSecondClientHello) :
    state.x25519Private = config.x25519Private ∧ state.p256Private = config.p256Private ∧
    state.p384Private = config.p384Private ∧ state.p521Private = config.p521Private ∧
    state.mlkemEntropy = config.mlkemEntropy := by
  suffices ephemerals state = ephemerals (start config) by
    simpa only [ephemerals, Prod.mk.injEq, start] using this
  induction history with
  | refl => rfl
  | tail prior event ih =>
    cases event with
    | unchanged same _ =>
      have phase := congrArg State.phase same
      exact (congrArg ephemerals same.symm).trans
        (ih (waiting.imp (phase.trans ·) (phase.trans ·)))
    | opened _ _ => exact ih waiting
    | hello called _ =>
      rcases (hello_frame called).2.1 with retry | completed
      · obtain ⟨_, previous, same⟩ := hello_retry called retry
        exact same.trans (ih (.inl previous))
      · rw [completed] at waiting
        cases waiting <;> contradiction
    | keyUpdate connected called =>
      have phase := (congrArg State.phase (acceptKeyUpdate_view called)).trans connected
      simp only [view] at phase
      rw [phase] at waiting
      cases waiting <;> contradiction
    | certificate previous called _ =>
      rw [(authentication_frame called).1.trans previous] at waiting
      cases waiting <;> contradiction
    | requested previous _ called =>
      rw [(requested_frame called).1.trans previous] at waiting
      cases waiting <;> contradiction
    | finished _ called _ =>
      cases acceptClientFinished_checks called
      cases waiting <;> contradiction

theorem History.retry_prefix {config : Config} {state : State}
    (history : History (start config) state) :
    state.phase = .waitingSecondClientHello → RetryPrefix state := by
  induction history with
  | refl => intro phase; cases phase
  | tail prior event ih =>
    intro phase
    cases event with
    | unchanged same _ =>
      have previousPhase := congrArg State.phase same
      obtain ⟨hash, retry, canonical, kind, encoded, transcript⟩ := ih (previousPhase.trans phase)
      have retained := congrArg State.transcript same
      exact ⟨hash, retry, canonical, kind, encoded, retained.symm.trans transcript⟩
    | opened _ _ => exact ih phase
    | keyUpdate connected called =>
      have current := congrArg State.phase (acceptKeyUpdate_view called)
      have impossible := (current.trans connected).symm.trans phase
      cases impossible
    | hello called _ => exact hello_retry_prefix called phase
    | certificate previous called _ =>
      have current := (authentication_frame called).1.trans previous
      rw [current] at phase; cases phase
    | requested previous _ called =>
      have current := (requested_frame called).1.trans previous
      rw [current] at phase; cases phase
    | finished _ called _ => cases acceptClientFinished_checks called; cases phase

end Tls.Server.Authentication
