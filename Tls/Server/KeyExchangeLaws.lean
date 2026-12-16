module

public import Tls.Server
public import Tls.Server.SessionLaws
import all Tls.Server.SessionLaws
import all Tls.Server
import all Tls.Handshake

set_option backward.do.legacy true

public section

namespace Tls.Server

/-- The exact successful server-side exchange operation. -/
def ExchangeChecked (state : State) (hello : Handshake.ClientHello)
    (group : Handshake.NamedGroup) (publicShare shared : ByteArray) : Prop :=
  keyExchange state hello group = .ok (publicShare, shared)

def applicationTrafficSecret (shared transcript : ByteArray) (label : String)
    (suite : CipherSuite := .chacha20Poly1305Sha256)
    (psk : Option ByteArray := none) : ByteArray :=
  let hash := suite.hash
  TLS13.KeySchedule.deriveSecretFor hash
    (TLS13.KeySchedule.masterSecretFor hash
      (TLS13.KeySchedule.handshakeSecretFor hash
        (TLS13.KeySchedule.earlySecretFor hash (psk.getD (TLS13.KeySchedule.zerosFor hash))) shared
        (hash.digest ByteArray.empty)) (hash.digest ByteArray.empty))
    label (hash.digest transcript)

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

/-- Prefer a mutual hybrid group. Otherwise use the first present mutual
share, or the first mutual group when no such share was offered. -/
theorem selectGroup_choice {state : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} (selected : selectGroup state hello = .ok group) :
    (group = .x25519mlkem768 ∧ (mutualGroups state hello).contains .x25519mlkem768 = true) ∨
      ((mutualGroups state hello).contains .x25519mlkem768 = false ∧
        ((mutualGroups state hello).find? (fun candidate => (clientShare? hello candidate).isSome) = some group ∨
          ((mutualGroups state hello).find? (fun candidate => (clientShare? hello candidate).isSome) = none ∧
            (mutualGroups state hello).head? = some group))) := by
  unfold selectGroup at selected
  dsimp only at selected
  split at selected
  · rename_i hybrid
    cases selected
    exact .inl ⟨rfl, hybrid⟩
  · rename_i classical
    refine .inr ⟨by simpa using classical, ?_⟩
    cases found : (mutualGroups state hello).find?
        (fun candidate => (clientShare? hello candidate).isSome) with
    | some candidate =>
      simp only [found] at selected
      cases selected
      exact .inl rfl
    | none =>
      simp only [found] at selected
      cases head : (mutualGroups state hello).head? with
      | some candidate =>
        simp only [head] at selected
        cases selected
        exact .inr ⟨rfl, rfl⟩
      | none => simp [head] at selected

theorem selectGroup_mutual {state : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} (selected : selectGroup state hello = .ok group) :
    group ∈ availableGroups state ∧ hello.supportedGroups.contains group = true := by
  have member : group ∈ mutualGroups state hello := by
    rcases selectGroup_choice selected with ⟨rfl, hybrid⟩ | ⟨_, found | ⟨_, head⟩⟩
    · obtain ⟨candidate, member, same⟩ := List.contains_iff_exists_mem_beq.mp hybrid
      cases candidate <;> first | exact member | cases same
    · exact List.mem_of_find?_eq_some found
    · obtain ⟨tail, same⟩ := List.head?_eq_some_iff.mp head
      rw [same]
      exact List.mem_cons_self
  exact List.mem_filter.mp member

/-- A cookie challenge reuses the first offered share in mutual preference
order. With no cookie or no such share, `selectGroup_choice` governs selection. -/
theorem selectInitialGroup_choice {state : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} (selected : selectInitialGroup state hello = .ok group) :
    (state.retryCookie.isSome = true ∧
      (mutualGroups state hello).find? (fun candidate => (clientShare? hello candidate).isSome) = some group) ∨
    ((state.retryCookie.isSome = false ∨
      (mutualGroups state hello).find? (fun candidate => (clientShare? hello candidate).isSome) = none) ∧
      selectGroup state hello = .ok group) := by
  unfold selectInitialGroup at selected
  split at selected
  · rename_i cookie
    split at selected
    · rename_i found
      cases selected
      exact .inl ⟨cookie, found⟩
    · exact .inr ⟨.inr ‹_›, selected⟩
  · rename_i noCookie
    exact .inr ⟨.inl (by simpa using noCookie), selected⟩

theorem selectInitialGroup_mutual {state : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} (selected : selectInitialGroup state hello = .ok group) :
    group ∈ availableGroups state ∧ hello.supportedGroups.contains group = true := by
  rcases selectInitialGroup_choice selected with ⟨_, found⟩ | ⟨_, fallback⟩
  · exact List.mem_filter.mp (List.mem_of_find?_eq_some found)
  · exact selectGroup_mutual fallback

/-- Post-quantum preference precedes present classical shares. -/
theorem selectGroup_hybrid {state : State} {hello : Handshake.ClientHello}
    (available : (mutualGroups state hello).contains .x25519mlkem768 = true) :
    selectGroup state hello = .ok .x25519mlkem768 := by
  simp only [selectGroup, available, ite_true]
  rfl

/-- The selected hybrid exchange uses exactly the connection's supplied coins
and the first offered hybrid share. The composition audits both primitives. -/
theorem exchange_hybrid_source {state : State} {hello : Handshake.ClientHello}
    {publicShare shared : ByteArray}
    (checked : ExchangeChecked state hello .x25519mlkem768 publicShare shared) :
    ∃ coins peer, state.mlkemEntropy = some coins ∧
      clientShare? hello .x25519mlkem768 = some peer ∧
      Hybrid.encapsulate .native state.x25519Private coins peer = some (publicShare, shared) := by
  unfold ExchangeChecked keyExchange at checked
  split at checked
  · rename_i peer selected
    simp only at checked
    split at checked
    · rename_i coins configured
      obtain ⟨_, checked⟩ := guard_ok checked
      split at checked
      · rename_i output called
        have same := Except.ok.inj checked
        exact ⟨coins, peer, configured, selected, by simpa only [same] using called⟩
      · cases checked
    · cases checked
  · cases checked

/-- Successful production P384 exchange retains the exact scalar, first
selected peer share and primitive result. Native multiplication remains trusted. -/
theorem exchange_p384_source {state : State} {hello : Handshake.ClientHello}
    {publicShare shared : ByteArray}
    (checked : ExchangeChecked state hello .secp384r1 publicShare shared) :
    ∃ scalar peer, state.p384Private = some scalar ∧
      clientShare? hello .secp384r1 = some peer ∧
      HaclStar.ECDSA.publicKey .p384 scalar = some publicShare ∧
      HaclStar.ECDH.ecdh .p384 scalar peer = some shared ∧
      HaclStar.ECDH.Native.ecdh HaclStar.ECDSA.Curve.p384.tag scalar peer = some shared ∧
      shared.size = 48 := by
  unfold ExchangeChecked keyExchange at checked
  split at checked
  · rename_i peer selected
    simp only at checked
    split at checked
    · rename_i scalar configured
      obtain ⟨_, checked⟩ := guard_ok checked
      split at checked
      · rename_i publicKey generated
        split at checked
        · rename_i secret derived
          cases checked
          exact ⟨scalar, peer, configured, selected, generated, derived,
            HaclStar.ECDH.ecdh_native_source (by decide) derived,
            HaclStar.ECDH.ecdh_width derived⟩
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- Successful production P521 exchange retains the exact scalar, first
selected peer share and primitive result. Native multiplication remains trusted. -/
theorem exchange_p521_source {state : State} {hello : Handshake.ClientHello}
    {publicShare shared : ByteArray}
    (checked : ExchangeChecked state hello .secp521r1 publicShare shared) :
    ∃ scalar peer, state.p521Private = some scalar ∧
      clientShare? hello .secp521r1 = some peer ∧
      HaclStar.ECDSA.publicKey .p521 scalar = some publicShare ∧
      HaclStar.ECDH.ecdh .p521 scalar peer = some shared ∧
      HaclStar.ECDH.Native.ecdh HaclStar.ECDSA.Curve.p521.tag scalar peer = some shared ∧
      shared.size = 66 := by
  unfold ExchangeChecked keyExchange at checked
  split at checked
  · rename_i peer selected
    simp only at checked
    split at checked
    · rename_i scalar configured
      obtain ⟨_, checked⟩ := guard_ok checked
      split at checked
      · rename_i publicKey generated
        split at checked
        · rename_i secret derived
          cases checked
          exact ⟨scalar, peer, configured, selected, generated, derived,
            HaclStar.ECDH.ecdh_native_source (by decide) derived,
            HaclStar.ECDH.ecdh_width derived⟩
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- Both application directions are derived from the same actual ECDHE
result and the transcript through the server Finished. -/
theorem completeClientHello_application_key_source {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix wire : ByteArray}
    (completed : completeClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    ∃ publicShare shared transcript clientKeys serverKeys advanced,
      ExchangeChecked state hello group publicShare shared ∧
      Record.deriveTrafficKeys (applicationTrafficSecret shared transcript "c ap traffic" state.suite) state.suite = .ok clientKeys ∧
      Record.deriveTrafficKeys (applicationTrafficSecret shared transcript "s ap traffic" state.suite) state.suite = .ok serverKeys ∧
      next.clientApplicationKeys? = some clientKeys ∧ next.writeKeys? = some advanced ∧
      advanced.secret = serverKeys.secret ∧ advanced.key = serverKeys.key ∧
      advanced.iv = serverKeys.iv ∧ advanced.suite = serverKeys.suite := by
  unfold completeClientHello completeCertificateFlight at completed
  simp only [pure_bind] at completed
  obtain ⟨⟨publicShare, shared⟩, exchanged, completed⟩ := bind_ok completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  split at completed
  case h_2 => cases completed
  obtain ⟨serverHello, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨extensions, _, completed⟩ := bind_ok completed
  obtain ⟨request, _, completed⟩ := bind_ok completed
  obtain ⟨certificate, _, completed⟩ := bind_ok completed
  split at completed
  case h_2 => cases completed
  obtain ⟨signature, _, completed⟩ := bind_ok completed
  obtain ⟨verify, _, completed⟩ := bind_ok completed
  obtain ⟨finished, _, completed⟩ := bind_ok completed
  obtain ⟨serverKeys, serverDerived, completed⟩ := bind_ok completed
  obtain ⟨clientKeys, clientDerived, completed⟩ := bind_ok completed
  obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  split at completed
  · obtain ⟨⟨advanced, ticketWire⟩, issued, completed⟩ := bind_ok completed
    cases completed
    exact ⟨publicShare, shared, _, clientKeys, serverKeys, advanced, exchanged,
      record_ok clientDerived, record_ok serverDerived, rfl, rfl, issueTicketFlight_fields issued⟩
  · obtain ⟨_, _, completed⟩ := bind_ok completed
    obtain ⟨⟨advanced, ticketWire⟩, issued, completed⟩ := bind_ok completed
    cases completed
    exact ⟨publicShare, shared, _, clientKeys, serverKeys, advanced, exchanged,
      record_ok clientDerived, record_ok serverDerived, rfl, rfl, issueTicketFlight_fields issued⟩

/-- Successful handshake construction releases all retained ECDHE scalars.
This describes the returned state, not physical memory zeroization. -/
theorem completeClientHello_clears_ephemerals {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix wire : ByteArray}
    (completed : completeClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    next.x25519Private = ByteArray.empty ∧ next.p256Private = none ∧
      next.p384Private = none ∧ next.p521Private = none ∧ next.mlkemEntropy = none := by
  unfold completeClientHello completeCertificateFlight at completed
  simp only [pure_bind] at completed
  obtain ⟨⟨publicShare, shared⟩, exchanged, completed⟩ := bind_ok completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  split at completed
  case h_2 => cases completed
  obtain ⟨serverHello, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨extensions, _, completed⟩ := bind_ok completed
  obtain ⟨request, _, completed⟩ := bind_ok completed
  obtain ⟨certificate, _, completed⟩ := bind_ok completed
  split at completed
  case h_2 => cases completed
  obtain ⟨signature, _, completed⟩ := bind_ok completed
  obtain ⟨verify, _, completed⟩ := bind_ok completed
  obtain ⟨finished, _, completed⟩ := bind_ok completed
  obtain ⟨serverKeys, serverDerived, completed⟩ := bind_ok completed
  obtain ⟨clientKeys, clientDerived, completed⟩ := bind_ok completed
  obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  split at completed
  · obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
    cases completed; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, completed⟩ := bind_ok completed
    obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
    cases completed; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem completeClientHello_receiving_key_source {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix wire : ByteArray} {keys : Record.TrafficKeys}
    (completed : completeClientHello state hello group transcriptPrefix = .ok (next, wire))
    (selected : next.clientApplicationKeys? = some keys) :
    ∃ publicShare shared transcript,
      ExchangeChecked state hello group publicShare shared ∧
      Record.deriveTrafficKeys (applicationTrafficSecret shared transcript "c ap traffic" state.suite) state.suite = .ok keys := by
  obtain ⟨publicShare, shared, transcript, clientKeys, _, _, exchanged, clientDerived, _, selected', _⟩ :=
    completeClientHello_application_key_source completed
  have same := Option.some.inj (selected'.symm.trans selected)
  subst clientKeys
  exact ⟨publicShare, shared, transcript, exchanged, clientDerived⟩

/-- The PSK is taken from the same successful production selector, including
its original or retry binder prefix. `none` records an actual fallback. -/
def SelectedPSK (state : State) (hello : Handshake.ClientHello) (psk : Option ByteArray) : Prop :=
  ∃ selected,
    selectResumption state hello
      (if state.phase == .waitingSecondClientHello then state.transcript else .empty) = .ok selected ∧
    psk = selected.map (fun selected => selected.session.secret)

theorem completeResumedClientHello_receiving_key_source {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix serverPublic shared wire : ByteArray} {selection : SessionTicket.Selection}
    {keys : Record.TrafficKeys}
    (early : selection.earlySecret =
      TLS13.KeySchedule.earlySecretFor state.suite.hash selection.session.secret)
    (completed : completeResumedClientHello state hello group transcriptPrefix serverPublic shared selection =
      .ok (next, wire))
    (selected : next.clientApplicationKeys? = some keys) :
    ∃ transcript,
      Record.deriveTrafficKeys
        (applicationTrafficSecret shared transcript "c ap traffic" state.suite (some selection.session.secret))
        state.suite = .ok keys := by
  unfold completeResumedClientHello at completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  simp only [pure_bind] at completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨_, completed⟩ := guard_ok completed
  obtain ⟨serverHello, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨extensions, _, completed⟩ := bind_ok completed
  obtain ⟨finished, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  obtain ⟨clientKeys, derived, completed⟩ := bind_ok completed
  obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
  obtain ⟨_, _, completed⟩ := bind_ok completed
  have source := record_ok derived
  have typed : Record.deriveTrafficKeys
      (applicationTrafficSecret shared
        (((transcriptPrefix ++ serverHello.encoded) ++ extensions.encoded) ++ finished.encoded)
        "c ap traffic" state.suite (some selection.session.secret)) state.suite = .ok clientKeys := by
    simpa only [applicationTrafficSecret, Option.getD_some, emptyTranscriptHash, early] using source
  split at completed
  · obtain ⟨_, _, completed⟩ := bind_ok completed
    obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
    cases completed
    cases selected
    exact ⟨_, typed⟩
  · obtain ⟨⟨_, _⟩, _, completed⟩ := bind_ok completed
    cases completed
    cases selected
    exact ⟨_, typed⟩

/-- Every server receiving key, including resumed handshakes, comes from the
actual exchange, actual admission result, and actual server-Finished transcript. -/
theorem completeSelectedClientHello_receiving_key_source {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix wire : ByteArray} {keys : Record.TrafficKeys}
    (completed : completeSelectedClientHello state hello group transcriptPrefix = .ok (next, wire))
    (selected : next.clientApplicationKeys? = some keys) :
    ∃ publicShare shared transcript psk,
      ExchangeChecked state hello group publicShare shared ∧ SelectedPSK state hello psk ∧
      Record.deriveTrafficKeys (applicationTrafficSecret shared transcript "c ap traffic" state.suite psk)
        state.suite = .ok keys := by
  obtain ⟨serverPublic, shared, exchanged, full | resumed⟩ := completeSelectedClientHello_source completed
  · obtain ⟨publicShare, secret, transcript, exchanged', derived⟩ :=
      completeClientHello_receiving_key_source full.2 selected
    exact ⟨publicShare, secret, transcript, none, exchanged', ⟨none, full.1, rfl⟩, derived⟩
  · obtain ⟨selection, chosen, completed⟩ := resumed
    obtain ⟨_, config, offer, _, _, _, sources⟩ := selectResumption_source chosen
    obtain ⟨source⟩ := sources
    obtain ⟨transcript, derived⟩ :=
      completeResumedClientHello_receiving_key_source source.early completed selected
    exact ⟨serverPublic, shared, transcript, some selection.session.secret,
      exchanged, ⟨some selection, chosen, rfl⟩, derived⟩

end Tls.Server
