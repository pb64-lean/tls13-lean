module

public import Tls.SessionTicket
import all Tls.SessionTicket
import all TLS13.KeySchedule
import all Tls.CipherSuite
import Init.Data.Range.Lemmas
import Init.Data.List.Monadic

set_option backward.do.legacy true

public section

namespace Tls.SessionTicket

/-- This proves byte equality for the executable comparison. Runtime timing
and compiler preservation of its complete scan remain environmental boundaries. -/
theorem constantTimeEq_iff (left right : ByteArray) :
    constantTimeEq left right = true ↔ left = right :=
  HaclStar.ConstantTime.bytesEqual_iff left right

theorem expired_threshold (now : Int) (createdAt : UInt64) :
    expired now createdAt = true ↔ 604800000000000 < now - createdNanoseconds createdAt := by
  simp [expired]

theorem expired_future (now : Int) (createdAt : UInt64)
    (future : now ≤ createdNanoseconds createdAt) : expired now createdAt = false := by
  simp only [expired, decide_eq_false_iff_not]
  omega

/-- The built-in provider adds its clock and cumulative-lifetime checks
after successful authenticated decoding, before any binder is considered. -/
theorem authenticatedConfig_open_source {ring : KeyRing} {nonce age ticket : ByteArray}
    {now skew : Int} {session : Session}
    (opened : (authenticatedConfig ring nonce age now skew).open ticket = some session) :
    openAuthenticated ring ticket = some session ∧
      0 ≤ skew ∧ createdNanoseconds session.createdAt ≤ now + skew ∧
      createdNanoseconds session.originalCreatedAt ≤ now + skew ∧
      createdNanoseconds session.originalCreatedAt ≤ createdNanoseconds session.createdAt + skew ∧
      expired now session.createdAt = false ∧ expired now session.originalCreatedAt = false := by
  simp only [authenticatedConfig, Bind.bind] at opened
  obtain ⟨decoded, authenticated, opened⟩ := Option.bind_eq_some_iff.mp opened
  split at opened
  · rename_i valid
    cases opened
    exact ⟨authenticated, by simpa only [validTimes, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, and_assoc] using valid⟩
  · cases opened

theorem binder_construction (hash : TLS13.KeySchedule.Hash) (secret transcript : ByteArray) :
    binder hash secret transcript =
      hash.hmac
        (TLS13.KeySchedule.expandLabelFor hash
          (TLS13.KeySchedule.deriveSecretFor hash
            (TLS13.KeySchedule.earlySecretFor hash secret) "res binder" (hash.digest .empty))
          "finished" .empty hash.length)
        (hash.digest transcript) := by
  unfold binder
  rfl

theorem ageAddValue_source {bytes : ByteArray} {value : UInt32}
    (converted : ageAddValue bytes = some value) :
    bytes.size = 4 ∧ value = UInt32.ofNat
      (bytes[0]!.toNat + bytes[1]!.toNat*256 + bytes[2]!.toNat*65536 + bytes[3]!.toNat*16777216) := by
  unfold ageAddValue at converted
  split at converted
  · rename_i width
    cases converted
    exact ⟨by simpa using width, rfl⟩
  · cases converted

theorem admissible_source {config : Config} {suite : CipherSuite} {session : Session}
    (accepted : admissible config suite session = true) :
    session.secret.isEmpty = false ∧ session.secret.size ≤ 255 ∧
      session.version = Handshake.tls13Version ∧
      expired config.timeNanoseconds session.createdAt = false ∧
      ∃ previous, CipherSuite.ofCode? session.cipherSuite = some previous ∧ previous.hash = suite.hash := by
  simp only [admissible, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq] at accepted
  obtain ⟨⟨⟨⟨nonempty, width⟩, version⟩, fresh⟩, compatible⟩ := accepted
  refine ⟨nonempty, width, version, fresh, ?_⟩
  cases decoded : CipherSuite.ofCode? session.cipherSuite with
  | none => simp [decoded] at compatible
  | some previous =>
    refine ⟨previous, rfl, ?_⟩
    simp only [decoded, Option.any_some] at compatible
    cases previous <;> cases suite <;> first | rfl | contradiction

/-- An exact prefix of rejected identities followed by the accepted opener
result and binder. It accounts for every consumed candidate, not only the
eventually selected index. Authentication of the callback's returned state is
connected to the listener's ticket provider by the application adapter audit. -/
structure SelectionSource (config : Config) (suite : CipherSuite) (transcript : ByteArray)
    (fuel index : Nat) (candidates : List (Identity × ByteArray)) (selected : Selection) where
  skippedCandidates : List (Identity × ByteArray)
  identity : Identity
  offeredBinder : ByteArray
  suffix : List (Identity × ByteArray)
  candidates_eq : candidates = skippedCandidates ++ (identity, offeredBinder) :: suffix
  skipped : ∀ candidate ∈ skippedCandidates,
    config.open candidate.1.label = none ∨
      ∃ session, config.open candidate.1.label = some session ∧ admissible config suite session = false
  bounded : skippedCandidates.length < fuel
  selectedIndex : selected.index = (index + skippedCandidates.length).toUInt16
  opened : config.open identity.label = some selected.session
  admitted : admissible config suite selected.session = true
  matched : binder suite.hash selected.session.secret transcript = offeredBinder
  early : selected.earlySecret = TLS13.KeySchedule.earlySecretFor suite.hash selected.session.secret

private def SelectionSource.prepend {config : Config} {suite : CipherSuite} {transcript : ByteArray}
    {fuel index : Nat} {candidate : Identity × ByteArray} {rest : List (Identity × ByteArray)}
    {selected : Selection}
    (source : SelectionSource config suite transcript fuel (index+1) rest selected)
    (skipped : config.open candidate.1.label = none ∨
      ∃ session, config.open candidate.1.label = some session ∧ admissible config suite session = false) :
    SelectionSource config suite transcript (fuel+1) index (candidate :: rest) selected := by
  refine { source with
    skippedCandidates := candidate :: source.skippedCandidates
    candidates_eq := congrArg (List.cons candidate) source.candidates_eq
    skipped := ?_
    bounded := by simpa using Nat.succ_lt_succ source.bounded
    selectedIndex := ?_ }
  · intro item member
    rcases List.mem_cons.mp member with same | member
    · simpa only [same] using skipped
    · exact source.skipped item member
  · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using source.selectedIndex

theorem selectCandidates_source {config : Config} {suite : CipherSuite} {transcript : ByteArray}
    {fuel index : Nat} {candidates : List (Identity × ByteArray)} {selected : Selection}
    (success : selectCandidates config suite transcript fuel index candidates = .ok (some selected)) :
    Nonempty (SelectionSource config suite transcript fuel index candidates selected) := by
  induction fuel generalizing index candidates with
  | zero => cases success
  | succ fuel ih =>
    cases candidates with
    | nil => cases success
    | cons candidate rest =>
      obtain ⟨identity, offered⟩ := candidate
      simp only [selectCandidates] at success
      split at success
      · rename_i missing
        obtain ⟨source⟩ := ih success
        exact ⟨source.prepend (.inl missing)⟩
      · rename_i session opened
        split at success
        · rename_i rejected
          have rejected : admissible config suite session = false := by simpa using rejected
          obtain ⟨source⟩ := ih success
          exact ⟨source.prepend (.inr ⟨session, opened, rejected⟩)⟩
        · rename_i admitted
          have admitted : admissible config suite session = true := by simpa using admitted
          split at success
          · rename_i matched
            cases success
            exact ⟨⟨[], identity, offered, rest, rfl, by simp, Nat.zero_lt_succ _,
              by simp, opened, admitted, (constantTimeEq_iff _ _).mp matched, rfl⟩⟩
          · cases success

theorem select_source {config : Config} {suite : CipherSuite} {offer : Offer}
    {transcriptBeforeHello : ByteArray} {selected : Selection}
    (success : select config suite offer transcriptBeforeHello = .ok (some selected)) :
    offer.dhe = true ∧ offer.identities.size = offer.binders.size ∧
      Nonempty (SelectionSource config suite (transcriptBeforeHello ++ offer.truncated) 5 0
        (offer.identities.toList.zip offer.binders.toList) selected) := by
  unfold select at success
  split at success
  · cases success
  · rename_i dhe
    split at success
    · cases success
    · rename_i counts
      exact ⟨by simpa using dhe, by simpa using counts, selectCandidates_source success⟩

theorem select_ineligible (config : Config) (suite : CipherSuite) (offer : Offer)
    (transcriptBeforeHello : ByteArray) (disabled : offer.dhe = false) :
    select config suite offer transcriptBeforeHello = .ok none := by
  simp [select, disabled]

theorem selectCandidates_bad_binder {config : Config} {suite : CipherSuite} {transcript : ByteArray}
    {fuel index : Nat} {identity : Identity} {offered : ByteArray} {rest : List (Identity × ByteArray)}
    {session : Session} (opened : config.open identity.label = some session)
    (admitted : admissible config suite session = true)
    (mismatched : binder suite.hash session.secret transcript ≠ offered) :
    selectCandidates config suite transcript (fuel+1) index ((identity, offered) :: rest) =
      .error .binderMismatch := by
  have unequal : constantTimeEq (binder suite.hash session.secret transcript) offered = false := by
    apply Bool.eq_false_iff.mpr
    intro same
    exact mismatched ((constantTimeEq_iff _ _).mp same)
  simp [selectCandidates, opened, admitted, unequal]

theorem issueSession_source {config : Config} {suite : CipherSuite}
    {master transcript expectedFinished : ByteArray} {session : Session}
    (issued : issueSession config suite master transcript expectedFinished = some session) :
    ∃ finished, Handshake.encodeFinished expectedFinished suite.hash = .ok finished ∧
      session.version = Handshake.tls13Version ∧ session.cipherSuite = suite.code ∧
      session.createdAt = unixSeconds config.timeNanoseconds ∧ session.extMasterSecret = false ∧
      session.secret = TLS13.KeySchedule.expandLabelFor suite.hash
        (TLS13.KeySchedule.deriveSecretFor suite.hash master "res master"
          (suite.hash.digest (transcript ++ finished.encoded))) "resumption" .empty suite.hash.length := by
  unfold issueSession at issued
  simp only [Bind.bind, Pure.pure] at issued
  cases encoded : Handshake.encodeFinished expectedFinished suite.hash with
  | error error => simp [encoded, Except.toOption, Option.bind] at issued
  | ok finished =>
    simp only [encoded, Except.toOption, Option.bind_some, Option.some.injEq] at issued
    subst session
    exact ⟨finished, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The first issuance starts the lifetime clock at the current issue time.
The resumed server path restores the earlier origin before sealing. -/
theorem issueSession_originalCreatedAt {config : Config} {suite : CipherSuite}
    {master transcript expectedFinished : ByteArray} {session : Session}
    (issued : issueSession config suite master transcript expectedFinished = some session) :
    session.originalCreatedAt = session.createdAt := by
  simp only [issueSession, Bind.bind, Pure.pure] at issued
  obtain ⟨_, _, issued⟩ := Option.bind_eq_some_iff.mp issued
  cases issued
  rfl

theorem issue_source {config : Config} {suite : CipherSuite}
    {master transcript expectedFinished : ByteArray} {message : Handshake.Message}
    (issued : issue config suite master transcript expectedFinished = some message) :
    ∃ session ticket age,
      issueSession config suite master transcript expectedFinished = some session ∧
      config.seal session = some ticket ∧ ageAddValue config.ageAdd = some age ∧
      Handshake.encodeNewSessionTicket 604800 age .empty ticket = .ok message := by
  unfold issue at issued
  simp only [Bind.bind] at issued
  cases state : issueSession config suite master transcript expectedFinished with
  | none => simp [state] at issued
  | some session =>
    simp only [state, Option.bind_some] at issued
    cases sealed : config.seal session with
    | none => simp [sealed] at issued
    | some ticket =>
      simp only [sealed, Option.bind_some] at issued
      cases age : ageAddValue config.ageAdd with
      | none => simp [age] at issued
      | some value =>
        simp only [age, Option.bind_some] at issued
        cases encoded : Handshake.encodeNewSessionTicket 604800 value .empty ticket with
        | error error => simp only [encoded, Except.toOption] at issued; cases issued
        | ok result =>
          simp only [encoded, Except.toOption, Option.some.injEq] at issued
          subst message
          exact ⟨session, ticket, value, rfl, sealed, rfl, encoded⟩

end Tls.SessionTicket
