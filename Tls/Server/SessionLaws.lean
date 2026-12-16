module

public import Tls.Server
public import Tls.SessionTicket.Laws
public import Tls.Record.Laws
import all Tls.Server

set_option backward.do.legacy true

public section

namespace Tls.Server

def SelectedExchange (state : State) (hello : Handshake.ClientHello)
    (group : Handshake.NamedGroup) (serverPublic shared : ByteArray) : Prop :=
  keyExchange state hello group = .ok (serverPublic, shared)

def TicketFlightSealed (keys next : Record.TrafficKeys) (flight : ByteArray)
    (offset : Nat) (wire result : ByteArray) : Prop :=
  sealHandshakeFlight keys flight offset wire = .ok (next, result)

def AcceptedHello (before after : State) (message : Handshake.Message) (wire : ByteArray) : Prop :=
  acceptClientHello before message = .ok (after, wire)

/-- Proof-only names for private executable helpers. Keeping these wrappers
noncomputable avoids exporting duplicate code for compiler-private specializations. -/
noncomputable def FlightAlpn (state : State) (hello : Handshake.ClientHello) : Option String :=
  selectAlpn state.alpnProtocols hello.alpnProtocolBytes

noncomputable def FlightFinished (secret transcriptHash : ByteArray) (hash : TLS13.KeySchedule.Hash) : ByteArray :=
  finishedVerifyData secret transcriptHash hash

def HelloDispatch (state next : State) (message : Handshake.Message)
    (hello : Handshake.ClientHello) (wire : ByteArray) : Prop :=
  (state.phase = .waitingClientHello ∧ ∃ suite group,
    CipherSuite.select state.hasAesGcmHardware state.cipherSuites hello.cipherSuites = some suite ∧
    (completeSelectedClientHello {state with suite} hello group message.encoded = .ok (next, wire) ∨
      sendHelloRetryRequest {state with suite} message hello group = .ok (next, wire))) ∨
  (state.phase = .waitingSecondClientHello ∧ ∃ group,
    completeSelectedClientHello state hello group (state.transcript ++ message.encoded) = .ok (next, wire))

private theorem bind_ok {ε α β : Type} {action : Except ε α} {next : α → Except ε β}
    {returned : β} (success : (action >>= next) = .ok returned) :
    ∃ value, action = .ok value ∧ next value = .ok returned := by
  cases action with
  | error error => cases success
  | ok value => exact ⟨value, rfl, success⟩

private theorem guard_ok {α : Type} {condition : Prop} [Decidable condition] {error : Error}
    {next : PUnit → Except Error α} {result : α}
    (success : (if condition then (pure PUnit.unit : Except Error PUnit) >>= next
      else (throw error : Except Error PUnit) >>= next) = .ok result) :
    condition ∧ next () = .ok result := by
  split at success
  · exact ⟨‹_›, success⟩
  · cases success

private theorem record_ok {α : Type} {source : Except Record.Error α} {value : α}
    (success : liftRecord source = .ok value) : source = .ok value := by
  cases source with
  | error error => cases success
  | ok result => cases success; rfl

private theorem handshake_ok {α : Type} {source : Except String α} {value : α}
    (success : liftHandshake source = .ok value) : source = .ok value := by
  cases source with
  | error error => cases success
  | ok result => cases success; rfl

private theorem requested_handshake_ok {α : Type} {source : Except String α} {value : α}
    (success : liftRequestedHandshake source = .ok value) : source = .ok value := by
  cases source with
  | error error => cases success
  | ok result => cases success; rfl

theorem acceptedHello_source {state next : State} {message : Handshake.Message} {wire : ByteArray}
    (accepted : AcceptedHello state next message wire) :
    ∃ hello, decodeClientHello message state.compatProfile = .ok hello ∧ HelloDispatch state next message hello wire := by
  unfold AcceptedHello acceptClientHello at accepted
  obtain ⟨hello, decoded, accepted⟩ := bind_ok accepted
  obtain ⟨_, _, accepted⟩ := bind_ok accepted
  obtain ⟨_, _, accepted⟩ := bind_ok accepted
  refine ⟨hello, decoded, ?_⟩
  unfold HelloDispatch
  split at accepted
  · rename_i phase
    dsimp only at accepted
    split at accepted
    · split at accepted
      · cases accepted
      · simp only [pure_bind] at accepted
        split at accepted
        · cases accepted
        · split at accepted
          · rename_i suite chosen
            obtain ⟨group, _, accepted⟩ := bind_ok accepted
            split at accepted
            · exact .inl ⟨phase, suite, group, chosen, .inl accepted⟩
            · exact .inl ⟨phase, suite, group, chosen, .inr accepted⟩
          · cases accepted
    · simp only [pure_bind] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · rename_i suite chosen
          obtain ⟨group, _, accepted⟩ := bind_ok accepted
          split at accepted
          · exact .inl ⟨phase, suite, group, chosen, .inl accepted⟩
          · exact .inl ⟨phase, suite, group, chosen, .inr accepted⟩
        · cases accepted
  · rename_i phase
    split at accepted
    · rename_i group chosen
      split at accepted
      · obtain ⟨_, _, accepted⟩ := bind_ok accepted
        exact .inr ⟨phase, group, accepted⟩
      · cases accepted
    · cases accepted
  · cases accepted

/-- The successful production selector retains the actual opener, candidate
prefix, binder transcript and selected identity. It does not postulate that an
arbitrary parsed session was authenticated by a ticket provider. -/
theorem selectResumption_source {state : State} {hello : Handshake.ClientHello}
    {transcriptBeforeHello : ByteArray} {selection : SessionTicket.Selection}
    (selected : selectResumption state hello transcriptBeforeHello = .ok (some selection)) :
    state.clientAuth.isSome = false ∧ ∃ config offer,
      state.ticketConfig = some config ∧ SessionTicket.parseOffer hello = .ok offer ∧
      SessionTicket.select (requestedTicketConfig state.requestClientCertificate config state.maximumPeerRSABits state.compatProfile)
        state.suite offer transcriptBeforeHello = .ok (some selection) ∧
      Nonempty (SessionTicket.SelectionSource (requestedTicketConfig state.requestClientCertificate config state.maximumPeerRSABits state.compatProfile) state.suite
        (transcriptBeforeHello ++ offer.truncated) 5 0
        (offer.identities.toList.zip offer.binders.toList) selection) := by
  unfold selectResumption at selected
  obtain ⟨_, _, selected⟩ := bind_ok selected
  dsimp only at selected
  simp only [pure_bind] at selected
  split at selected
  · cases selected
  · rename_i anonymous
    split at selected
    · rename_i config configured
      obtain ⟨offer, parsed, selected⟩ := bind_ok selected
      split at selected
      · rename_i result chosen
        cases selected
        exact ⟨by simpa using anonymous, config, offer, configured, handshake_ok parsed,
          chosen, (SessionTicket.select_source chosen).2.2⟩
      · cases selected
      · cases selected
    · cases selected

/-- Actual generic dispatch, including the single completed key exchange.
The certificate branch is related to the old wrapper by its same native result;
the resumed branch retains the successful PSK selection that feeds its body. -/
theorem completeSelectedClientHello_source {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (completed : completeSelectedClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    ∃ serverPublic shared,
      SelectedExchange state hello group serverPublic shared ∧
      ((selectResumption state hello
          (if state.phase == .waitingSecondClientHello then state.transcript else .empty) = .ok none ∧
        completeClientHello state hello group transcriptPrefix = .ok (next, wire)) ∨
       ∃ selection,
        selectResumption state hello
          (if state.phase == .waitingSecondClientHello then state.transcript else .empty) = .ok (some selection) ∧
        completeResumedClientHello state hello group transcriptPrefix serverPublic shared selection =
          .ok (next, wire)) := by
  unfold completeSelectedClientHello at completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨⟨serverPublic, shared⟩, exchanged, completed⟩ := bind_ok completed
  dsimp only at completed
  simp only [pure_bind] at completed
  split at completed
  · cases completed
  · obtain ⟨selected, selectedCall, completed⟩ := bind_ok completed
    refine ⟨serverPublic, shared, exchanged, ?_⟩
    cases selected with
    | none =>
      refine .inl ⟨selectedCall, ?_⟩
      simpa only [completeClientHello, exchanged, pure_bind, bind, Except.bind] using completed
    | some selection => exact .inr ⟨selection, selectedCall, completed⟩

/-- An emitted ticket is the exact message returned by the configured provider
and then sealed by the executable flight loop. Otherwise keys and output are
unchanged. No assertion about callback cryptography is silently assumed. -/
theorem issueTicketFlight_source {state : State} {hello : Handshake.ClientHello}
    {master transcript expectedFinished : ByteArray} {keys next : Record.TrafficKeys} {wire : ByteArray}
    (issued : issueTicketFlight state hello master transcript expectedFinished keys = .ok (next, wire)) :
    (next = keys ∧ wire = .empty) ∨
      ∃ config offer message,
        state.clientAuth.isSome = false ∧ state.ticketConfig = some config ∧
        SessionTicket.parseOffer hello = .ok offer ∧ offer.dhe = true ∧
        SessionTicket.issue config state.suite master transcript expectedFinished = some message ∧
        TicketFlightSealed keys next message.encoded 0 .empty wire := by
  unfold issueTicketFlight at issued
  dsimp only at issued
  simp only [pure_bind] at issued
  split at issued
  · cases issued; exact .inl ⟨rfl, rfl⟩
  · rename_i anonymous
    split at issued
    · rename_i config configured
      obtain ⟨offer, parsed, issued⟩ := bind_ok issued
      split at issued
      · cases issued; exact .inl ⟨rfl, rfl⟩
      · rename_i supported
        split at issued
        · rename_i message generated
          exact .inr ⟨config, offer, message, by simpa using anonymous, configured,
            handshake_ok parsed, by simpa using supported, generated, issued⟩
        · split at issued
          · cases issued; exact .inl ⟨rfl, rfl⟩
          · cases issued
    · cases issued; exact .inl ⟨rfl, rfl⟩

/-- Each step contributes exactly its own record to the accumulator, for both
the executable write trace and the epoch refinement. -/
private theorem sealHandshakeFlight_suffix
    {keys next : Record.TrafficKeys} {flight : ByteArray} {offset : Nat} {wire result : ByteArray}
    (sealed : TicketFlightSealed keys next flight offset wire result) :
    ∃ emitted, result = wire ++ emitted ∧
      Record.Extends (some keys) (some next) emitted ∧
      ∀ H, Record.WithinEpoch H (some keys) (some next) emitted := by
  unfold TicketFlightSealed sealHandshakeFlight at sealed
  split at sealed
  · cases sealed
    exact ⟨.empty, ByteArray.append_empty.symm, .refl _, fun _ => .refl _⟩
  · simp only [] at sealed
    split at sealed
    · cases sealed
    · rename_i nextKeys record protectedCall
      obtain ⟨rest, bytes, writes, epochs⟩ := sealHandshakeFlight_suffix sealed
      have step := record_ok protectedCall
      exact ⟨record ++ rest, bytes.trans ByteArray.append_assoc,
        .trans (.of_seal step) writes, fun H => .trans (.of_seal step) (epochs H)⟩
  termination_by flight.size - offset
  decreasing_by
    have : 0 < Record.maxPlaintextLength := by decide
    omega

theorem sealHandshakeFlight_within {H : CipherSuite → TLS13.KeySchedule.Spec.Hkdf}
    {keys next : Record.TrafficKeys} {flight : ByteArray} {offset : Nat} {wire : ByteArray}
    (sealed : TicketFlightSealed keys next flight offset .empty wire) :
    Record.WithinEpoch H (some keys) (some next) wire := by
  obtain ⟨emitted, rfl, _, epochs⟩ := sealHandshakeFlight_suffix sealed
  rw [ByteArray.empty_append]
  exact epochs H

theorem sealHandshakeFlight_fields {keys next : Record.TrafficKeys} {flight : ByteArray}
    {offset : Nat} {wire result : ByteArray}
    (sealed : TicketFlightSealed keys next flight offset wire result) :
    next.secret = keys.secret ∧ next.key = keys.key ∧ next.iv = keys.iv ∧ next.suite = keys.suite := by
  unfold TicketFlightSealed sealHandshakeFlight at sealed
  split at sealed
  · cases sealed; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [] at sealed
    split at sealed
    · cases sealed
    · rename_i nextKeys record protectedCall
      obtain ⟨secret, key, iv, suite⟩ := sealHandshakeFlight_fields sealed
      have advanced := Record.seal_keys (record_ok protectedCall)
      rw [advanced] at secret key iv suite
      exact ⟨secret, key, iv, suite⟩
  termination_by flight.size - offset
  decreasing_by
    have : 0 < Record.maxPlaintextLength := by decide
    omega

theorem issueTicketFlight_within {H : CipherSuite → TLS13.KeySchedule.Spec.Hkdf}
    {state : State} {hello : Handshake.ClientHello} {master transcript expectedFinished : ByteArray}
    {keys next : Record.TrafficKeys} {wire : ByteArray}
    (issued : issueTicketFlight state hello master transcript expectedFinished keys = .ok (next, wire)) :
    Record.WithinEpoch H (some keys) (some next) wire := by
  rcases issueTicketFlight_source issued with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, sealed⟩
  · exact Record.WithinEpoch.refl _
  · exact sealHandshakeFlight_within sealed

theorem issueTicketFlight_fields {state : State} {hello : Handshake.ClientHello}
    {master transcript expectedFinished : ByteArray} {keys next : Record.TrafficKeys} {wire : ByteArray}
    (issued : issueTicketFlight state hello master transcript expectedFinished keys = .ok (next, wire)) :
    next.secret = keys.secret ∧ next.key = keys.key ∧ next.iv = keys.iv ∧ next.suite = keys.suite := by
  rcases issueTicketFlight_source issued with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, sealed⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact sealHandshakeFlight_fields sealed

/-- Deferred tickets use the same audited record sealer as immediate tickets. -/
private theorem issueRequestedTicket_source {state next : State} {wire : ByteArray}
    (issued : issueRequestedTicket state = .ok (next, wire)) :
    (next = state ∧ wire = .empty) ∨
      ∃ pending expected keys ticketKeys,
        state.pendingRequestedTicket = some pending ∧
        state.expectedClientFinished? = some expected ∧
        state.writeKeys? = some keys ∧
        issueTicketFlight (ticketStateWithIdentity {state with ticketConfig := some pending.config}
          (state.pendingPeerIdentity.getD {}) pending.originalCreatedAt?) pending.hello pending.master state.transcript expected keys =
          .ok (ticketKeys, wire) ∧
        next = {state with writeKeys? := some ticketKeys, pendingRequestedTicket := none} := by
  unfold issueRequestedTicket at issued
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at issued
  split at issued
  · rename_i pending captured
    split at issued
    · cases issued; exact .inl ⟨rfl, rfl⟩
    · split at issued
      · rename_i expected predicted
        obtain ⟨keys, selected, issued⟩ := bind_ok issued
        obtain ⟨⟨ticketKeys, ticketWire⟩, sealed, issued⟩ := bind_ok issued
        cases issued
        have present : state.writeKeys? = some keys := by
          unfold requireWriteKeys at selected
          split at selected
          · cases selected; assumption
          · cases selected
        exact .inr ⟨pending, expected, keys, ticketKeys, captured, predicted, present, sealed, rfl⟩
      · cases issued
  · cases issued; exact .inl ⟨rfl, rfl⟩

theorem prepareRequestedClientFlight_frame {state next : State}
    (prepared : prepareRequestedClientFlight state = .ok next) :
    next.phase = state.phase ∧ next.readKeys? = state.readKeys? ∧
      next.writeKeys? = state.writeKeys? ∧ next.clientApplicationKeys? = state.clientApplicationKeys? := by
  unfold prepareRequestedClientFlight at prepared
  split at prepared
  · obtain ⟨⟨auth, buffer⟩, _, prepared⟩ := bind_ok prepared
    cases prepared; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases prepared; exact ⟨rfl, rfl, rfl, rfl⟩

theorem acceptClientFinished_write_frame {state next : State} {message : Handshake.Message}
    (finished : acceptClientFinished state message = .ok next) :
    next.writeKeys? = state.writeKeys? ∧ next.sendingKeyUpdates = state.sendingKeyUpdates := by
  unfold acceptClientFinished at finished
  obtain ⟨_, _, finished⟩ := bind_ok finished
  repeat' first | (split at finished) | (cases finished)
  all_goals exact ⟨rfl, rfl⟩

/-- Any protected deferred ticket is produced only after a successful
Finished check. It carries precisely the authenticated identity. -/
theorem finishRequestedTicket_source {state next : State} {message : Handshake.Message}
    {wire : ByteArray} (issued : finishRequestedTicket state message = .ok (next, wire)) :
    ∃ completed, acceptClientFinished state message = .ok completed ∧
      ((next = completed ∧ wire = .empty) ∨
        ∃ pending expected keys ticketKeys,
          state.pendingRequestedTicket = some pending ∧
          state.expectedClientFinished? = some expected ∧
          state.writeKeys? = some keys ∧
          issueTicketFlight (ticketStateWithIdentity {state with ticketConfig := some pending.config}
            (state.pendingPeerIdentity.getD {}) pending.originalCreatedAt?)
            pending.hello pending.master state.transcript expected keys = .ok (ticketKeys, wire) ∧
          next = {completed with writeKeys? := some ticketKeys}) := by
  unfold finishRequestedTicket at issued
  obtain ⟨completed, checked, issued⟩ := bind_ok issued
  obtain ⟨⟨ticketed, ticketWire⟩, sealed, issued⟩ := bind_ok issued
  cases issued
  refine ⟨completed, checked, ?_⟩
  rcases issueRequestedTicket_source sealed with ⟨rfl, rfl⟩ |
      ⟨pending, expected, keys, ticketKeys, captured, predicted, present, flight, rfl⟩
  · rw [← (acceptClientFinished_write_frame checked).1]
    exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨pending, expected, keys, ticketKeys, captured, predicted, present, flight, rfl⟩

theorem finishRequestedTicket_within {H : CipherSuite → TLS13.KeySchedule.Spec.Hkdf}
    {state next : State} {message : Handshake.Message} {wire : ByteArray}
    (issued : finishRequestedTicket state message = .ok (next, wire)) :
    Record.WithinEpoch H state.writeKeys? next.writeKeys? wire := by
  obtain ⟨_, checked, ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, present, sealed, rfl⟩⟩ :=
    finishRequestedTicket_source issued
  · rw [(acceptClientFinished_write_frame checked).1]
    exact Record.WithinEpoch.refl _
  · simp only [present]
    exact issueTicketFlight_within sealed

/-- Parsing optional client evidence does not publish an application identity. -/
theorem prepareRequestedClientFlight_private {state next : State}
    (prepared : prepareRequestedClientFlight state = .ok next) :
    next.peerIdentity = state.peerIdentity := by
  unfold prepareRequestedClientFlight at prepared
  split at prepared
  · obtain ⟨⟨auth, buffer⟩, _, prepared⟩ := bind_ok prepared
    cases prepared; rfl
  · cases prepared; rfl

/-- Successful readiness in optional mode requires receipt and possession (or
an explicitly empty Certificate), and publishes exactly its pending identity. -/
theorem acceptClientFinished_requested {state next : State} {message : Handshake.Message}
    (finished : acceptClientFinished state message = .ok next)
    (requested : state.requestClientCertificate = true) :
    state.requestedCertificateReceived = true ∧ state.requestedCertificateVerified = true ∧
      next.peerIdentity = state.pendingPeerIdentity ∧ next.pendingPeerIdentity = none ∧
      next.pendingPeerLeaf = none ∧ next.pendingRequestedTicket = none ∧
      next.requestClientCertificate = false := by
  unfold acceptClientFinished at finished
  obtain ⟨_, _, finished⟩ := bind_ok finished
  simp only [requested, ite_true] at finished
  repeat' first | (split at finished) | (cases finished)
  all_goals simp_all

/-- The announcement check bounds retained Certificate frames independently of
all other handshake frames, before their bodies have arrived. -/
theorem checkRequestedMessageBound_limit {buffer : ByteArray}
    (header : buffer.size ≥ 4) (checked : checkRequestedMessageBound buffer = .ok ()) :
    buffer[1]!.toNat * 65536 + buffer[2]!.toNat * 256 + buffer[3]!.toNat ≤
      (if buffer[0]! == Handshake.certificateType then 262144 else 65536) := by
  unfold checkRequestedMessageBound checkHandshakeMessageBound at checked
  simp only [header, ite_true, Bool.true_and, show min 262144 1048576 = 262144 by decide, Bind.bind, Except.bind, Pure.pure, Except.pure] at checked
  split at checked <;> split at checked
  all_goals try cases checked
  all_goals simp_all
  all_goals omega

/-- A resumed certificate identity passes the provider, request mode, expiry
and RSA key checks before the PSK binder is checked. -/
theorem requestedTicketConfig_source {config : SessionTicket.Config} {requested : Bool}
    {maximum : Nat} {profile : CompatProfile}
    {ticket : ByteArray} {session : SessionTicket.Session}
    (opened : (requestedTicketConfig requested config maximum profile).open ticket = some session) :
    config.open ticket = some session ∧
      PeerCertificate.restorable (sessionPeerIdentity session) requested config.timeNanoseconds = true := by
  unfold requestedTicketConfig at opened
  simp only [Bind.bind, Option.bind] at opened
  split at opened
  · cases opened
  · dsimp only at opened
    split at opened
    · rename_i accepted
      cases opened
      exact ⟨by assumption, PeerCertificate.restorableWithPolicy_restorable accepted⟩
    · cases opened

/-- This statement retains the actual CertificateVerify parser, transcript
content, receiving scheme, pending leaf, SPKI restrictions and verifier result. Parsing
alone never suffices for the executable possession transition. -/
theorem acceptRequestedCertificate_possession {state next : State} {message : Handshake.Message}
    (accepted : acceptRequestedCertificate state message = .ok next)
    (received : state.requestedCertificateReceived = true) :
    ∃ verify scheme content prepared leaf,
      PeerCertificate.decodeCertificateVerify message = .ok verify ∧
      PeerCertificate.scheme? verify.algorithm = some scheme ∧
      TLS13.X509.Signature.clientCertificateVerifyContent
        (state.suite.hash.digest state.transcript) state.suite.hash = .ok content ∧
      PeerCertificate.tls13Prepared scheme content = some prepared ∧
      state.pendingPeerLeaf = some leaf ∧
      PeerCertificate.requestSPKICompatible leaf.tbsCertificate.subjectPublicKeyInfo = true ∧
      PeerCertificate.verifyPrepared scheme leaf.tbsCertificate.subjectPublicKeyInfo.key
        prepared verify.signature state.allowWeakRSA state.compatProfile = true ∧
      next.requestedCertificateVerified = true ∧ next.peerIdentity = state.peerIdentity := by
  unfold acceptRequestedCertificate at accepted
  split at accepted
  · simp only [received, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind] at accepted
    obtain ⟨_, accepted⟩ := guard_ok accepted
    obtain ⟨verify, parsed, accepted⟩ := bind_ok accepted
    split at accepted
    · rename_i scheme selected
      split at accepted
      · rename_i content preparedContent
        split at accepted
        · rename_i prepared preparedHash
          split at accepted
          · rename_i leaf pending
            obtain ⟨verified, accepted⟩ := guard_ok accepted
            obtain ⟨compatible, verified⟩ := Bool.and_eq_true_iff.mp verified
            cases accepted
            exact ⟨verify, scheme, content, prepared, leaf, requested_handshake_ok parsed, selected,
              preparedContent, preparedHash, pending, compatible, verified, rfl, rfl⟩
          · cases accepted
        · cases accepted
      · cases accepted
    · cases accepted
  · cases accepted

/-- A failed Finished reaches neither the ticket provider nor its sealer.
The normalized failure discards deferred material and retains only prior bytes. -/
theorem finishRequestedTicket_failed {state : State} {message : Handshake.Message}
    {cause : Error} (failed : acceptClientFinished state message = .error cause) :
    finishRequestedTicket state message = .error cause := by
  simp only [finishRequestedTicket, failed, Bind.bind, Except.bind]

theorem failureFromError_clientFinished (state : State) (pending : ByteArray) :
    let failed := failureFromError state .clientFinishedMismatch pending
    failed.wireBytes = pending ∧ failed.state.writeKeys? = state.writeKeys? ∧
      failed.state.pendingRequestedTicket = none ∧ failed.state.pendingPeerIdentity = none ∧
      failed.state.clientHandshakeSecret? = none ∧ failed.state.peerIdentity = state.peerIdentity := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fields shared by both successful server flights. The pending client epoch
is not installed for application reads until the actual Finished is accepted. -/
def CompletedHelloFrame (before after : State) : Prop :=
  after.phase = .waitingClientFinished ∧ after.suite = before.suite ∧
  after.clientAuth = before.clientAuth ∧
  after.clientCertificateReceived = before.clientCertificateReceived ∧
  after.clientCertificateVerified = before.clientCertificateVerified ∧
  after.pendingClientCertificates = before.pendingClientCertificates ∧
  after.peerCertificates = before.peerCertificates ∧
  after.ticketConfig = none ∧ after.x25519Private = .empty ∧
  after.p256Private = none ∧ after.p384Private = none ∧ after.p521Private = none ∧
  after.mlkemEntropy = none ∧ after.signingKey = none ∧
  after.clientAuthenticationComplete = before.clientAuthenticationComplete ∧
  after.pendingVerifiedChain? = before.pendingVerifiedChain? ∧
  after.verifiedPeerChain? = before.verifiedPeerChain?

theorem completeCertificateFlight_frame {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix serverPublic shared wire : ByteArray}
    (completed : completeCertificateFlight state hello group transcriptPrefix serverPublic shared =
      .ok (next, wire)) : CompletedHelloFrame state next := by
  unfold completeCertificateFlight at completed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at completed
  repeat' first | (split at completed) | (cases completed)
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem completeResumedClientHello_fields {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix serverPublic shared wire : ByteArray}
    {selection : SessionTicket.Selection}
    (completed : completeResumedClientHello state hello group transcriptPrefix serverPublic shared selection =
      .ok (next, wire)) :
    CompletedHelloFrame state next ∧ next.writeKeys?.isSome = true ∧
      next.resumed = true ∧ next.selectedIdentity = some selection.index ∧
      next.signatureSchemeSelected = none ∧ next.signingEntropy = {} := by
  unfold completeResumedClientHello at completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  simp only [pure_bind] at completed
  iterate 3 obtain ⟨_, completed⟩ := guard_ok completed
  iterate 7 obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  split at completed
  · obtain ⟨_, _, completed⟩ := bind_ok completed
    obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
    cases completed
    exact ⟨by simp only [CompletedHelloFrame, and_self], rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
    cases completed
    exact ⟨by simp only [CompletedHelloFrame, and_self], rfl, rfl, rfl, rfl, rfl⟩

theorem completeResumedClientHello_frame {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix serverPublic shared wire : ByteArray}
    {selection : SessionTicket.Selection}
    (completed : completeResumedClientHello state hello group transcriptPrefix serverPublic shared selection =
      .ok (next, wire)) : CompletedHelloFrame state next := by
  exact (completeResumedClientHello_fields completed).1

theorem completeClientHello_frame_shared {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (completed : completeClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    CompletedHelloFrame state next := by
  unfold completeClientHello at completed
  obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
  exact completeCertificateFlight_frame completed

theorem completeSelectedClientHello_frame {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (completed : completeSelectedClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    CompletedHelloFrame state next := by
  obtain ⟨_, _, _, full | ⟨_, _, resumed⟩⟩ := completeSelectedClientHello_source completed
  · exact completeClientHello_frame_shared full.2
  · exact completeResumedClientHello_frame resumed

theorem completeSelectedClientHello_certificate {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (configured : state.clientAuth.isSome = true)
    (completed : completeSelectedClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    completeClientHello state hello group transcriptPrefix = .ok (next, wire) := by
  obtain ⟨_, _, _, full | ⟨_, chosen, _⟩⟩ := completeSelectedClientHello_source completed
  · exact full.2
  · have anonymous := (selectResumption_source chosen).1
    rw [configured] at anonymous
    cases anonymous

theorem completeSelectedClientHello_not_ready {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (completed : completeSelectedClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    next.connected = false ∧ next.ticketConfig = none := by
  obtain ⟨phase, _, _, _, _, _, _, erased, _⟩ := completeSelectedClientHello_frame completed
  exact ⟨by rw [State.connected, phase]; rfl, erased⟩

theorem completeCertificateFlight_not_resumed {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix serverPublic shared wire : ByteArray}
    (completed : completeCertificateFlight state hello group transcriptPrefix serverPublic shared =
      .ok (next, wire)) : next.resumed = false := by
  unfold completeCertificateFlight at completed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at completed
  repeat' first | (split at completed) | (cases completed)
  all_goals rfl

theorem completeResumedClientHello_identity {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix serverPublic shared wire : ByteArray}
    {selection : SessionTicket.Selection}
    (completed : completeResumedClientHello state hello group transcriptPrefix serverPublic shared selection =
      .ok (next, wire)) :
    next.resumed = true ∧ next.selectedIdentity = some selection.index ∧
      next.signatureSchemeSelected = none ∧ next.signingEntropy = {} := by
  exact (completeResumedClientHello_fields completed).2.2

/-- Concrete derivation and publication evidence for a resumed server flight.
The application write epoch is the result of the actual ticket seal; its initial
sequence-zero keys are retained separately. All transcript inputs name the
messages produced by this very call. -/
structure ResumedKeySchedule (state next : State) (hello : Handshake.ClientHello)
    (group : Handshake.NamedGroup) (transcriptPrefix : ByteArray)
    (selection : SessionTicket.Selection) (serverPublic shared : ByteArray) where
  serverHello : Handshake.Message
  extensions : Handshake.Message
  serverFinished : Handshake.Message
  handshakeSecret : ByteArray
  clientHandshakeSecret : ByteArray
  serverHandshakeSecret : ByteArray
  masterSecret : ByteArray
  transcript : ByteArray
  expectedFinished : ByteArray
  readKeys : Record.TrafficKeys
  initialWriteKeys : Record.TrafficKeys
  writeKeys : Record.TrafficKeys
  pendingKeys : Record.TrafficKeys
  ticketWire : ByteArray
  helloEncoded : Handshake.encodeServerHelloPsk state.serverRandom hello.legacySessionId group
    serverPublic state.suite.code selection.index = .ok serverHello
  extensionsEncoded : Handshake.encodeEncryptedExtensions
    (FlightAlpn state hello) = .ok extensions
  handshakeDerived : handshakeSecret = TLS13.KeySchedule.handshakeSecretFor state.suite.hash
    (TLS13.KeySchedule.earlySecretFor state.suite.hash selection.session.secret) shared
    (state.suite.hash.digest .empty)
  clientHandshakeDerived : clientHandshakeSecret = TLS13.KeySchedule.deriveSecretFor state.suite.hash
    handshakeSecret "c hs traffic" (state.suite.hash.digest (transcriptPrefix ++ serverHello.encoded))
  serverHandshakeDerived : serverHandshakeSecret = TLS13.KeySchedule.deriveSecretFor state.suite.hash
    handshakeSecret "s hs traffic" (state.suite.hash.digest (transcriptPrefix ++ serverHello.encoded))
  finishedEncoded : Handshake.encodeFinished
    (FlightFinished serverHandshakeSecret
      (state.suite.hash.digest ((transcriptPrefix ++ serverHello.encoded) ++ extensions.encoded))
      state.suite.hash) state.suite.hash = .ok serverFinished
  transcriptEq : transcript = ((transcriptPrefix ++ serverHello.encoded) ++ extensions.encoded) ++
    serverFinished.encoded
  masterDerived : masterSecret = TLS13.KeySchedule.masterSecretFor state.suite.hash handshakeSecret
    (state.suite.hash.digest .empty)
  expectedDerived : expectedFinished = FlightFinished clientHandshakeSecret
    (state.suite.hash.digest transcript) state.suite.hash
  readDerived : Record.deriveTrafficKeys clientHandshakeSecret state.suite = .ok readKeys
  writeDerived : Record.deriveTrafficKeys
    (TLS13.KeySchedule.deriveSecretFor state.suite.hash masterSecret "s ap traffic"
      (state.suite.hash.digest transcript)) state.suite = .ok initialWriteKeys
  pendingDerived : Record.deriveTrafficKeys
    (TLS13.KeySchedule.deriveSecretFor state.suite.hash masterSecret "c ap traffic"
      (state.suite.hash.digest transcript)) state.suite = .ok pendingKeys
  ticketIssued : issueTicketFlight (ticketStateWithIdentity
    { state with ticketConfig := if state.requestClientCertificate then none else state.ticketConfig }
    (sessionPeerIdentity selection.session)
    (some selection.session.originalCreatedAt))
    hello masterSecret transcript expectedFinished initialWriteKeys =
    .ok (writeKeys, ticketWire)
  readInstalled : next.readKeys? = some readKeys
  writeInstalled : next.writeKeys? = some writeKeys
  pendingInstalled : next.clientApplicationKeys? = some pendingKeys
  expectedInstalled : next.expectedClientFinished? = some expectedFinished

theorem completeResumedClientHello_keySchedule {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix serverPublic shared wire : ByteArray}
    {selection : SessionTicket.Selection}
    (early : selection.earlySecret =
      TLS13.KeySchedule.earlySecretFor state.suite.hash selection.session.secret)
    (completed : completeResumedClientHello state hello group transcriptPrefix serverPublic shared selection =
      .ok (next, wire)) :
    Nonempty (ResumedKeySchedule state next hello group transcriptPrefix selection serverPublic shared) := by
  unfold completeResumedClientHello at completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  simp only [pure_bind] at completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨serverHello, encodedHello, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨readKeys, derivedRead, completed⟩ := bind_ok completed
  obtain ⟨extensions, encodedExtensions, completed⟩ := bind_ok completed
  obtain ⟨serverFinished, encodedFinished, completed⟩ := bind_ok completed
  obtain ⟨initialWriteKeys, derivedWrite, completed⟩ := bind_ok completed
  obtain ⟨pendingKeys, derivedPending, completed⟩ := bind_ok completed
  obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  split at completed
  · obtain ⟨_, _, completed⟩ := bind_ok completed
    obtain ⟨⟨writeKeys, ticketWire⟩, issued, completed⟩ := bind_ok completed
    cases completed
    exact ⟨⟨serverHello, extensions, serverFinished, _, _, _, _, _, _, readKeys,
      initialWriteKeys, writeKeys, pendingKeys, ticketWire,
      handshake_ok encodedHello, handshake_ok encodedExtensions,
      by rw [early]; rfl, rfl, rfl, handshake_ok encodedFinished, rfl, rfl, rfl,
      record_ok derivedRead, record_ok derivedWrite, record_ok derivedPending, issued,
      rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨⟨writeKeys, ticketWire⟩, issued, completed⟩ := bind_ok completed
    cases completed
    exact ⟨⟨serverHello, extensions, serverFinished, _, _, _, _, _, _, readKeys,
      initialWriteKeys, writeKeys, pendingKeys, ticketWire,
      handshake_ok encodedHello, handshake_ok encodedExtensions,
      by rw [early]; rfl, rfl, rfl, handshake_ok encodedFinished, rfl, rfl, rfl,
      record_ok derivedRead, record_ok derivedWrite, record_ok derivedPending, issued,
      rfl, rfl, rfl, rfl⟩⟩

/-- Resumption schedule evidence is obtained from the actual generic handler,
not from a free-standing hypothetical PSK model. Opener/binder origin follows
from `selectResumption_source` on the retained selection call. -/
theorem completeSelectedClientHello_resumed_keySchedule {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (completed : completeSelectedClientHello state hello group transcriptPrefix = .ok (next, wire))
    (resumed : next.resumed = true) :
    ∃ serverPublic shared selection,
      SelectedExchange state hello group serverPublic shared ∧
      selectResumption state hello
        (if state.phase == .waitingSecondClientHello then state.transcript else .empty) = .ok (some selection) ∧
      Nonempty (ResumedKeySchedule state next hello group transcriptPrefix selection serverPublic shared) := by
  obtain ⟨serverPublic, shared, exchanged, full | ⟨selection, chosen, call⟩⟩ :=
    completeSelectedClientHello_source completed
  · have call := full.2
    unfold completeClientHello at call
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_ok call
    have fresh := completeCertificateFlight_not_resumed call
    rw [resumed] at fresh
    cases fresh
  · obtain ⟨_, _, _, _, _, _, ⟨source⟩⟩ := selectResumption_source chosen
    exact ⟨serverPublic, shared, selection, exchanged, chosen,
      completeResumedClientHello_keySchedule source.early call⟩

end Tls.Server
