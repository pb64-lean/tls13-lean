module

public import Tls.Client
public import Tls.Record.Laws
import all Tls.Client
import all Tls.Record

set_option backward.do.legacy true

public section

namespace Tls
namespace Client

/-!
Kernel-checked laws about the executable client state machine in `Tls.Client`.

The headline is **nonce non-reuse across a connection**. `Tls.Record.Laws`
proves the arithmetic — one epoch, one sequence number per record, no wrap, and
an injective nonce — but it cannot rule out a caller sealing twice with a
retained copy of a `TrafficKeys`. This module supplies the missing half: every
record the *client engine itself* protects is sealed with the write traffic
keys its own state carries, and the advanced state is stored straight back.
Composing those two facts, `run_nonce_nodup` exposes the actual
`(AEAD key, nonce)` trace of a whole run and proves it has no repeats when the
concrete AEAD keys installed in that finite run are distinct. The trace
accounts for exactly the bytes emitted by `run`, including the optional
compatibility ChangeCipherSpec and any pre-key fatal alert.

Scope, stated honestly:

* The theorems are about this engine's own emissions along one chain of states.
  A caller that clones a `State` and drives two connections from it is outside
  their reach — Lean values are duplicable, and no theorem about a pure function
  can forbid that. Threading one state is the caller's obligation.
* Only the *write* direction is covered. Nonce reuse is a sender property;
  read-side nonces are the peer's.
* `run_nonce_nodup` tests distinctness on the concrete keys in
  `runWriteEpochs`. For fresh connections, `run_nonce_trace_spec` also proves
  that every key and IV is derived from its epoch's scheduled secret. Within
  one epoch, non-repetition requires no collision assumption.
-/

private theorem except_bind_ok_inv {α β : Type} {m : Except Error α}
    {f : α → Except Error β} {b : β} (h : (m >>= f) = .ok b) :
    ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem liftRecord_ok {α : Type} {r : Except Record.Error α} {v : α}
    (h : liftRecord r = .ok v) : r = .ok v := by
  unfold liftRecord at h
  cases r with
  | error e => cases h
  | ok a => cases h; rfl

private theorem requireWriteKeys_ok {state : State} {keys : Record.TrafficKeys}
    (h : requireWriteKeys state = .ok keys) : state.writeKeys? = some keys := by
  unfold requireWriteKeys at h
  cases hw : state.writeKeys? with
  | none => rw [hw] at h; cases h
  | some k => rw [hw] at h; cases h; rfl

private theorem Phase.awaitingHello_cases {p : Phase} (h : p.awaitingHello = true) :
    p = .waitingServerHello ∨ p = .waitingRetryServerHello := by
  cases p <;> cases h <;> decide

private theorem phase_eq_of_beq {p q : Phase} (h : (p == q) = true) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

private theorem unless_ok {α : Type} {c : Bool} {e : Error}
    {f : PUnit → Except Error α} {b : α}
    (h : (if c = true then (pure PUnit.unit : Except Error PUnit) >>= f
          else (throw e : Except Error PUnit) >>= f) = .ok b) :
    c = true ∧ f PUnit.unit = .ok b := by
  by_cases hc : c = true
  · rw [ite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; cases h

private theorem if_throw_ok {α : Type} {c : Bool} {e : Error}
    {f : PUnit → Except Error α} {b : α}
    (h : (if c = true then (throw e : Except Error PUnit) >>= f
          else (pure PUnit.unit : Except Error PUnit) >>= f) = .ok b) :
    c = false ∧ f PUnit.unit = .ok b := by
  by_cases hc : c = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h
    exact ⟨Bool.eq_false_iff.mpr hc, h⟩

/-- A header accepted for reassembly is bounded before any DER or
handshake body parsing, even when the body has not arrived yet. -/
theorem checkHandshakeMessageBound_limit {phase : Phase} {buffer : ByteArray}
    (header : buffer.size ≥ 4) (checked : checkHandshakeMessageBound phase buffer = .ok ()) :
    Handshake.uint24AtOne buffer ≤
      (if buffer.get! 0 == Handshake.certificateType then 1048576
       else if buffer.get! 0 == Handshake.keyUpdateType then 1
       else if buffer.get! 0 == Handshake.finishedType then 64
       else 65536) := by
  unfold checkHandshakeMessageBound at checked
  simp only [Nat.not_lt_of_ge header, ite_false, pure_bind] at checked
  apply Nat.le_of_not_gt
  intro tooLarge
  rw [ite_eq_left tooLarge] at checked
  obtain ⟨_, checked⟩ := unless_ok checked
  cases checked

/-- The write side of one engine step accounts for its entire output wire.
`Record.Extends.trans` concatenates those bytes in the order of the calls. -/
def WriteEffect (before after : State) (wire : ByteArray) : Prop :=
  Record.Extends before.writeKeys? after.writeKeys? wire

/-- Erasure can occur only at the end of a trace. The witness keeps the
post-seal epoch for the proof without retaining it in the returned state. -/
def Ending (effect : State → Prop) (after : State) : Prop :=
  ∃ last, effect last ∧ (after = last ∨ after = last.terminate)

private theorem Ending.keep {effect : State → Prop} {after : State} (h : effect after) :
    Ending effect after := ⟨after, h, .inl rfl⟩

def FinalWrite (before after : State) (wire : ByteArray) : Prop :=
  Ending (fun last => WriteEffect before last wire) after

theorem FinalWrite.run {before after : State} {wire : ByteArray} (h : FinalWrite before after wire) :
    ∃ secrets nonces, Record.WriteRun before.writeKeys? after.writeKeys? secrets nonces wire := by
  obtain ⟨last, hw, hend⟩ := h
  obtain ⟨secrets, nonces, trace⟩ := Record.Extends.run hw
  rcases hend with rfl | rfl
  · exact ⟨_, _, trace⟩
  · exact ⟨_, _, trace.eraseLast⟩

theorem no_step_after_terminate (state : State) (op : Op) (out : Output) :
    step state.terminate op ≠ .ok out := by
  cases op <;> simp [step, feed, feedWithFailure, sealApplication, closeNotify, sealFatalAlert,
    requestKeyUpdate, State.terminate] <;>
    first | rfl | (split <;> intro impossible <;> cases impossible)

theorem run_after_terminate {state : State} {ops : List Op} {out : Output}
    (h : run state.terminate ops = .ok out) : ops = [] ∧ out = { state := state.terminate } := by
  cases ops with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons op rest =>
    unfold run at h
    split at h
    · cases h
    · rename_i first hs
      exact absurd hs (no_step_after_terminate state op first)

theorem receiveEOF_iff (state : State) :
    receiveEOF state = .ok () ↔ state.peerClosed = true ∧ state.fatalClosed = false := by
  simp [receiveEOF]

private theorem sealFatalAlert_ok {state : State} {description : UInt8}
    {out : Output} (h : sealFatalAlert state description = .ok out) :
    out.state = state.terminate ∧ out.plaintext = ByteArray.empty ∧
    ((state.writeKeys? = none ∧
      Record.encodePlaintext .alert (ByteArray.mk #[2, description]) = .ok out.wireBytes) ∨
     ∃ before after, state.writeKeys? = some before ∧
      Record.«seal» before .alert (ByteArray.mk #[2, description]) = .ok (after, out.wireBytes)) := by
  unfold sealFatalAlert at h
  simp only [pure_bind] at h
  split at h
  · cases h
  · split at h
    · rename_i before hk
      obtain ⟨⟨after, wire⟩, hs, h⟩ := except_bind_ok_inv h
      cases h
      exact ⟨rfl, rfl, .inr ⟨before, after, hk, liftRecord_ok hs⟩⟩
    · rename_i hk
      split at h
      · obtain ⟨wire, hs, h⟩ := except_bind_ok_inv h
        cases h
        exact ⟨rfl, rfl, .inl ⟨hk, liftRecord_ok hs⟩⟩
      · cases h

theorem sealFatalAlert_terminated {state : State} {description : UInt8} {out : Output}
    (h : sealFatalAlert state description = .ok out) : out.state = state.terminate :=
  (sealFatalAlert_ok h).1

theorem sealFatalAlert_write {state : State} {description : UInt8} {out : Output}
    (h : sealFatalAlert state description = .ok out) :
    FinalWrite state out.state out.wireBytes := by
  obtain ⟨closed, _, hw⟩ := sealFatalAlert_ok h
  rcases hw with ⟨hk, hs⟩ | ⟨before, after, hk, hs⟩
  · refine ⟨state, ?_, .inr closed⟩
    show Record.Extends state.writeKeys? state.writeKeys? _
    rw [hk]
    exact Record.Extends.plain (.alert hs)
  · refine ⟨{state with writeKeys? := some after}, ?_, .inr closed⟩
    show Record.Extends state.writeKeys? (some after) _
    rw [hk]
    exact Record.Extends.of_seal hs

/-- Once `close_notify` has closed the local write direction, even a fatal alert
is suppressed: RFC 9846 requires that no further records be sent. -/
theorem sealFatalAlert_localClosed {state : State} {description : UInt8}
    (hclosed : state.localClosed = true) :
    sealFatalAlert state description = .error .connectionClosed := by
  simp [sealFatalAlert, hclosed]
  rfl


private theorem emitCloseNotify_write {state next : State} {wire : ByteArray}
    (h : emitCloseNotify state = .ok (next, wire)) : WriteEffect state next wire := by
  unfold emitCloseNotify at h
  split at h
  · cases h; exact Record.Extends.refl _
  · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨sealedKeys, wireBytes⟩ := sealed
    cases h
    show Record.Extends state.writeKeys? (some sealedKeys) wire
    rw [requireWriteKeys_ok hk]
    exact Record.Extends.of_seal (liftRecord_ok hs)

/-- The accumulator contains the prefix from earlier iterations. The remaining
records extend the write trace within one epoch, in the order they are copied
into the output buffer. -/
private theorem sealChunks_write {keys keys' : Record.TrafficKeys}
    {plaintext : ByteArray} {offset : Nat} {records records' : Array ByteArray}
    (h : sealChunks keys plaintext offset records = .ok (keys', records')) :
    ∃ wire, Record.concatWire records' = Record.concatWire records ++ wire ∧
      Record.Extends (some keys) (some keys') wire ∧
      ∀ H, Record.WithinEpoch H (some keys) (some keys') wire := by
  unfold sealChunks at h
  split at h
  · cases h
    exact ⟨.empty, ByteArray.append_empty.symm, Record.Extends.refl _,
      fun _ => Record.WithinEpoch.refl _⟩
  · simp only [] at h
    split at h
    · cases h
    · rename_i nextKeys wire hpair
      obtain ⟨rest, hrest, hw, he⟩ := sealChunks_write h
      have hs := liftRecord_ok hpair
      refine ⟨wire ++ rest, ?_, (Record.Extends.of_seal hs).trans hw,
        fun H => (Record.WithinEpoch.of_seal hs).trans (he H)⟩
      rw [hrest, Record.concatWire_push, ByteArray.append_assoc]
  termination_by plaintext.size - offset
  decreasing_by
    have : 0 < Record.maxPlaintextLength := by decide
    omega

/-- Expose the first application seal separately so a nonempty input always
has an explicit first key and nonce, including when the input is fragmented. -/
private theorem sealApplication_seals {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out) :
    (plaintext.isEmpty = true ∧ out = { state }) ∨
      ∃ keys next final chunk wire rest,
        state.writeKeys? = some keys ∧
        Record.«seal» keys .applicationData chunk = .ok (next, wire) ∧
        out = { state := { state with writeKeys? := some final, consecutiveKeyUpdates := 0, consecutiveEmptyRecords := 0 }, wireBytes := wire ++ rest } ∧
        Record.Extends (some next) (some final) rest ∧
        ∀ H, Record.WithinEpoch H (some next) (some final) rest := by
  unfold sealApplication at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  split at h
  case isTrue => cases h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · rename_i hne
    obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨⟨final, records⟩, hs, h⟩ := except_bind_ok_inv h
    cases h
    unfold sealChunks at hs
    split at hs
    · rename_i hzero
      exact absurd (by simp [ByteArray.isEmpty, Nat.eq_zero_of_le_zero hzero]) hne
    · simp only [] at hs
      split at hs
      · cases hs
      · rename_i next wire hpair
        obtain ⟨rest, hrest, hw, he⟩ := sealChunks_write hs
        rw [Record.concatWire_push, Record.concatWire_empty, ByteArray.empty_append] at hrest
        refine .inr ⟨keys, next, final, _, wire, rest, requireWriteKeys_ok hk,
          liftRecord_ok hpair, ?_, hw, he⟩
        rw [← hrest]
        rfl

/-- Application data is protected by a chain of seals under one epoch, one
record per 2^14-byte chunk, each with the state the previous seal returned. -/
theorem sealApplication_write {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out) :
    WriteEffect state out.state out.wireBytes := by
  rcases sealApplication_seals h with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, hk, hs, rfl, hw, _⟩
  · exact Record.Extends.refl _
  · unfold WriteEffect
    rw [hk]
    exact (Record.Extends.of_seal hs).trans hw

/-- A successful nonempty application write has a trace starting with the
actual current AEAD key and its current record nonce. -/
theorem sealApplication_nonce_nonempty {state : State} {plaintext : ByteArray}
    {out : Output} {keys : Record.TrafficKeys} (h : sealApplication state plaintext = .ok out)
    (hne : plaintext.isEmpty = false) (hk : state.writeKeys? = some keys) :
    ∃ aeadKeys keyNonces nonce, keys.nonce = .ok nonce ∧
      Record.AeadWriteRun (some keys) out.state.writeKeys? aeadKeys
        ((keys.key, nonce) :: keyNonces) out.wireBytes := by
  rcases sealApplication_seals h with ⟨hempty, _⟩ | ⟨_, _, _, _, _, _, hkeys, hs, rfl, hw, _⟩
  · simp [hne] at hempty
  · cases Option.some.inj (hkeys.symm.trans hk)
    exact Record.Extends.seal_mem_nonces hs hw

/-- `close_notify` protects at most one record (a repeated close is a no-op). -/
theorem closeNotify_write {state : State} {out : Output}
    (h : closeNotify state = .ok out) : WriteEffect state out.state out.wireBytes := by
  unfold closeNotify at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  obtain ⟨pair, hp, h⟩ := except_bind_ok_inv h
  obtain ⟨next, wire⟩ := pair
  cases h
  exact emitCloseNotify_write hp

private theorem processAlert_write {state next : State} {fragment : ByteArray}
    {duringHandshake : Bool} {wire : ByteArray}
    (h : processAlert state fragment duringHandshake = .ok (next, wire)) :
    WriteEffect state next wire := by
  unfold processAlert at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  split at h
  · split at h
    · cases h
    · cases h
      exact Record.Extends.refl _
  · split at h
    · split at h
      case isTrue => cases h
      cases h
      exact Record.Extends.refl _
    · cases h

/-- A KeyUpdate response seals its message under the *old* epoch, as RFC 8446
§7.2 requires, and only then rolls the write secret forward. -/
private theorem sendKeyUpdateResponse_write {state next : State} {wire : ByteArray}
    {request : Handshake.KeyUpdateRequest}
    (h : sendKeyUpdateResponse state request = .ok (next, wire)) :
    WriteEffect state next wire := by
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨advancedKeys, wireBytes⟩ := sealed
    obtain ⟨updatedKeys, hu, h⟩ := except_bind_ok_inv h
    cases h
    show Record.Extends state.writeKeys? (some updatedKeys) wire
    rw [requireWriteKeys_ok hk, ← ByteArray.append_empty (b := wire)]
    exact Record.Extends.trans (Record.Extends.of_seal (liftRecord_ok hs))
      (Record.Extends.rekey advancedKeys updatedKeys)
  · cases h
    exact Record.Extends.refl _

private theorem sendKeyUpdateResponse_readKeys {state next : State}
    {wire : ByteArray} (h : sendKeyUpdateResponse state = .ok (next, wire)) :
  next.readKeys? = state.readKeys? := by
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨advancedKeys, wireBytes⟩ := sealed
    obtain ⟨updatedKeys, hu, h⟩ := except_bind_ok_inv h
    cases h
    rfl
  · cases h
    rfl

private theorem acceptKeyUpdate_write {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    WriteEffect state next wire := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h; exact Record.Extends.refl _
  · simp only [] at h
    split at h
    · cases h; exact Record.Extends.refl _
    · have hw := sendKeyUpdateResponse_write h
      exact hw


private theorem extends_fresh (before : Option Record.TrafficKeys)
    (keys : Record.TrafficKeys) : Record.Extends before (some keys) .empty := by
  cases before with
  | none => exact Record.Extends.install keys
  | some k => exact Record.Extends.rekey k keys

private theorem acceptServerHello_write {state next : State}
    {message : Handshake.Message}
    (h : acceptServerHello state message = .ok next) : WriteEffect state next .empty := by
  unfold acceptServerHello at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨hello, parsed, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  next suite _ =>
    obtain ⟨shared, exchanged, h⟩ := except_bind_ok_inv h
    obtain ⟨hsize, h⟩ := unless_ok h
    obtain ⟨writeKeys, hw, h⟩ := except_bind_ok_inv h
    obtain ⟨readKeys, hr, h⟩ := except_bind_ok_inv h
    cases h
    exact extends_fresh _ writeKeys
  next => cases h


/-- Every record in the client certificate/Finished flight advances one shared
handshake epoch, including chains spanning multiple protected records. -/
private theorem sealClientFlight_write {keys keys' : Record.TrafficKeys}
    {flight : ByteArray} {offset : Nat} {wire wireOut : ByteArray}
    (h : sealClientFlight keys flight offset wire = .ok (keys', wireOut)) :
    ∃ suffix, wireOut = wire ++ suffix ∧ keys'.secret = keys.secret ∧
      Record.Extends (some keys) (some keys') suffix ∧
      ∀ H, Record.WithinEpoch H (some keys) (some keys') suffix := by
  unfold sealClientFlight at h
  split at h
  · cases h
    exact ⟨.empty, ByteArray.append_empty.symm, rfl, Record.Extends.refl _,
      fun _ => Record.WithinEpoch.refl _⟩
  · simp only [] at h
    split at h
    · cases h
    · rename_i nextKeys record hseal
      obtain ⟨rest, hrest, hsec, hw, he⟩ := sealClientFlight_write h
      have hs := liftRecord_ok hseal
      exact ⟨record ++ rest, hrest.trans ByteArray.append_assoc,
        hsec.trans (Record.seal_secret_eq hs), (Record.Extends.of_seal hs).trans hw,
        fun H => (Record.WithinEpoch.of_seal hs).trans (he H)⟩
  termination_by flight.size - offset
  decreasing_by omega

/-- Completing the handshake seals the client Finished under the handshake write
epoch and then installs the application epoch — both accounted for. -/
private theorem completeServerHandshake_write {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : completeServerHandshake state message = .ok (next, wire)) :
    WriteEffect state next wire := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, _, h⟩ := except_bind_ok_inv h
  split at h
  case isFalse => cases h
  obtain ⟨handshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientHandshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨authentication, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨handshakeWriteKeys, hk, h⟩ := except_bind_ok_inv h
  obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
  obtain ⟨advancedKeys, finishedWire⟩ := sealed
  obtain ⟨suffix, heq, _, hw, _⟩ := sealClientFlight_write hs
  rw [ByteArray.empty_append] at heq
  subst suffix
  have hgoal : Record.Extends state.writeKeys? (some clientApplicationKeys) finishedWire := by
    rw [requireWriteKeys_ok hk, ← ByteArray.append_empty (b := finishedWire)]
    exact hw.trans (Record.Extends.rekey advancedKeys clientApplicationKeys)
  split at h
  · cases h; exact (Record.Extends.refl _).trans hgoal
  · obtain ⟨compatibilityWire, hccs, h⟩ := except_bind_ok_inv h
    cases h
    exact (Record.Extends.plain (.of_ccs (liftRecord_ok hccs))).trans hgoal

private theorem processHandshakeBuffer_write {state next : State} {wire : ByteArray}
    (h : processHandshakeBuffer state = .ok (next, wire)) :
    WriteEffect state next wire := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact Record.Extends.refl _
  · rename_i message rest htake
    have hsize : rest.size < state.handshakeBuffer.front.size := takeHandshake?_size htake
    simp only [pure_bind] at h
    split at h
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      obtain ⟨alpn, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, h⟩ := unless_ok h
        have hw := processHandshakeBuffer_write h
        exact hw
      · have hw := processHandshakeBuffer_write h
        exact hw
    · split at h
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_write h
        exact hw
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_write h
        exact hw
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := unless_ok h
        have hw := processHandshakeBuffer_write h
        exact hw
      · cases h
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      have hw := completeServerHandshake_write h
      exact hw
    · split at h
      · obtain ⟨ticket, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_write h
        exact hw
      · split at h
        · obtain ⟨_, h⟩ := unless_ok h
          split at h
          · cases h
          · rename_i stateK wireK hacc
            split at h
            · cases h
            · rename_i stateF moreWire hnext
              cases h
              have h1 := acceptKeyUpdate_write hacc
              have hbuf : stateK.handshakeBuffer.front.size <
                  state.handshakeBuffer.front.size := by
                rw [acceptKeyUpdate_buffered hacc]; exact hsize
              have h2 := processHandshakeBuffer_write hnext
              exact Record.Extends.trans h1 h2
        · cases h
  termination_by state.handshakeBuffer.front.size
  decreasing_by
    all_goals first
      | exact hsize
      | exact hbuf


/-- All inputs and wire fragments of one successful retry. The updated state
retains the original key material, credentials and negotiation parameters. -/
private structure RetryResult (state next : State) (message : Handshake.Message)
    (wire : ByteArray) where
  hrr : Handshake.HelloRetryRequest
  offer : Handshake.ClientHelloConfig
  suite : CipherSuite
  ch2 : Handshake.Message
  synthetic : ByteArray
  ccs : ByteArray
  helloWire : ByteArray
  initial : state.phase = .waitingServerHello
  idle : state.writeKeys? = none ∧ state.readKeys? = none
  parsed : Handshake.parseHelloRetryRequest message = .ok hrr
  suiteSelected : CipherSuite.ofCode? hrr.cipherSuite = some suite
  retained : state.initialHello? = some offer
  checked : Handshake.checkedMessageHash suite.hash state.transcript = .ok synthetic
  encoded : Handshake.encodeClientHello
    (retryOffer state offer hrr suite (synthetic ++ message.encoded)) = .ok ch2
  framed : Record.encodePlaintextHandshake ch2.encoded = .ok helloWire
  compatibility : ccs = .empty ∨ Record.encodePlaintext .changeCipherSpec (ByteArray.mk #[1]) = .ok ccs
  emitted : wire = ccs ++ helloWire
  updated : next = { state with
    phase := .waitingRetryServerHello
    handshakeBuffer := {}
    transcript := synthetic ++ message.encoded ++ ch2.encoded
    offeredKeyShareGroups := (hrr.selectedGroup.map (fun g => #[g])).getD state.offeredKeyShareGroups
    hrrCipherSuite? := some suite
    hrrSelectedGroup? := hrr.selectedGroup
    offeredTicket? := match (retryOffer state offer hrr suite (synthetic ++ message.encoded)).pskOffer with
      | .identity _ => state.offeredTicket?
      | _ => none }

private theorem liftServerHandshake_ok {α : Type} {phase : Phase}
    {result : Except Handshake.ServerHandshakeError α} {value : α}
    (h : liftServerHandshake phase result = .ok value) : result = .ok value := by
  cases result <;> cases h
  rfl

private theorem retryResult {state next : State} {message : Handshake.Message} {wire : ByteArray}
    (h : acceptHelloRetryRequest state message = .ok (next, wire)) :
    Nonempty (RetryResult state next message wire) := by
  unfold acceptHelloRetryRequest at h
  simp only [pure_bind] at h
  obtain ⟨phase, h⟩ := unless_ok h
  obtain ⟨_, h⟩ := if_throw_ok h
  obtain ⟨idle, h⟩ := unless_ok h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at idle
  obtain ⟨hrr, parsed, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  next suite suiteSelected =>
    split at h
    next offer retained =>
      obtain ⟨synthetic, checked, h⟩ := except_bind_ok_inv h
      obtain ⟨ch2, encoded, h⟩ := except_bind_ok_inv h
      obtain ⟨helloWire, framed, h⟩ := except_bind_ok_inv h
      split at h
      · cases h
        exact ⟨⟨hrr, offer, suite, ch2, synthetic, .empty, helloWire, phase_eq_of_beq phase,
          idle, Handshake.parseHelloRetryRequest_of_detailed (liftServerHandshake_ok parsed),
          suiteSelected, retained, liftHandshake_ok checked,
          liftHandshake_ok encoded, liftRecord_ok framed, .inl rfl, rfl, rfl⟩⟩
      · obtain ⟨ccs, compatibility, h⟩ := except_bind_ok_inv h
        cases h
        exact ⟨⟨hrr, offer, suite, ch2, synthetic, ccs, helloWire, phase_eq_of_beq phase,
          idle, Handshake.parseHelloRetryRequest_of_detailed (liftServerHandshake_ok parsed),
          suiteSelected, retained, liftHandshake_ok checked,
          liftHandshake_ok encoded, liftRecord_ok framed, .inr (liftRecord_ok compatibility), rfl, rfl⟩⟩
    next => cases h
  next => cases h

/-- The synthetic prefix uses the hash of the suite selected in the HRR.
CH2 is the actual encoding of the original offer with just the requested
share substitution (if any) and cookie. -/
theorem acceptHelloRetryRequest_messageHash {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptHelloRetryRequest state message = .ok (next, wire)) :
    ∃ hrr suite offer ch2,
      Handshake.parseHelloRetryRequest message = .ok hrr ∧
      CipherSuite.ofCode? hrr.cipherSuite = some suite ∧
      state.initialHello? = some offer ∧
      Handshake.encodeClientHello (retryOffer state offer hrr suite
        (Handshake.messageHash suite.hash state.transcript ++ hrr.encoded)) = .ok ch2 ∧
      next.transcript = Handshake.messageHash suite.hash state.transcript ++ hrr.encoded ++ ch2.encoded ∧
      next.phase = .waitingRetryServerHello ∧ next.hrrCipherSuite? = some suite ∧
      next.hrrSelectedGroup? = hrr.selectedGroup := by
  obtain ⟨step⟩ := retryResult h
  refine ⟨step.hrr, step.suite, step.offer, step.ch2, step.parsed, step.suiteSelected, step.retained, ?_, ?_⟩
  · simpa only [(Handshake.checkedMessageHash_ok step.checked).1,
      Handshake.parseHelloRetryRequest_encoded step.parsed] using step.encoded
  simp only [step.updated, (Handshake.checkedMessageHash_ok step.checked).1,
    Handshake.parseHelloRetryRequest_encoded step.parsed, and_self]

/-- Even a malformed second request with the HRR sentinel is rejected at
dispatch, before any retry parsing or key installation. -/
theorem secondHelloRetryRequest_rejected {state : State} {message : Handshake.Message}
    (waiting : state.phase = .waitingRetryServerHello)
    (retry : Handshake.isHelloRetryRequest message = true) :
    acceptPlaintextHello state message =
      .error (.unexpectedHandshake .waitingRetryServerHello Handshake.serverHelloType) := by
  unfold acceptPlaintextHello
  rw [ite_eq_left retry]
  unfold acceptHelloRetryRequest
  rw [waiting]
  rfl

/-- The final ServerHello matches the HRR suite and any requested group,
and its key share is one of the shares actually sent in CH2. -/
theorem acceptServerHello_after_hrr_continuity {state next : State}
    {message : Handshake.Message} (waiting : state.phase = .waitingRetryServerHello)
    (h : acceptServerHello state message = .ok next) :
    ∃ hello, Handshake.parseServerHello message = .ok hello ∧
      CipherSuite.ofCode? hello.cipherSuite = some next.suite ∧
      state.hrrCipherSuite? = some next.suite ∧
      (∀ g, state.hrrSelectedGroup? = some g → hello.selectedGroup = g) ∧
      state.offeredKeyShareGroups.contains hello.selectedGroup = true ∧
      next.hrrCipherSuite? = state.hrrCipherSuite? ∧ next.hrrSelectedGroup? = state.hrrSelectedGroup? := by
  unfold acceptServerHello at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨hello, parsed, h⟩ := except_bind_ok_inv h
  obtain ⟨_, checks, h⟩ := except_bind_ok_inv h
  unfold checkServerHello at checks
  simp only [pure_bind, waiting, show (Phase.waitingRetryServerHello == .waitingRetryServerHello)
    = true from rfl, ↓reduceIte] at checks
  obtain ⟨_, _, checks⟩ := except_bind_ok_inv checks
  obtain ⟨_, checks⟩ := unless_ok checks
  obtain ⟨_, checks⟩ := unless_ok checks
  split at checks
  case isFalse => cases checks
  rename_i suiteEq
  split at checks
  case isFalse => cases checks
  rename_i groupEq
  split at checks
  case isFalse => cases checks
  rename_i offered
  split at h
  next suite selected =>
    obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨_, h⟩ := unless_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    cases h
    refine ⟨hello, Handshake.parseServerHello_of_detailed (liftServerHandshake_ok parsed),
      selected, suiteEq.trans selected, ?_, offered, rfl, rfl⟩
    intro g hg
    rcases groupEq with absent | same
    · rw [absent] at hg; cases hg
    · exact Option.some.inj (same.symm.trans hg)
  next => cases h

private theorem feedPlaintextHandshake_cases {state next : State} {fragment wire : ByteArray}
    (h : feedPlaintextHandshake state fragment = .ok (next, wire)) :
    (next = { state with handshakeBuffer := state.handshakeBuffer.push fragment } ∧ wire = .empty) ∨
    ∃ message, Handshake.frame message.msgType message.body = .ok message ∧
      (acceptHelloRetryRequest state message = .ok (next, wire) ∨
        (acceptServerHello state message = .ok next ∧ wire = .empty)) := by
  unfold feedPlaintextHandshake at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := if_throw_ok h
  obtain ⟨_, taken, h⟩ := except_bind_ok_inv h
  split at h
  · rename_i message rest
    split at h
    · refine .inr ⟨message, Handshake.takeMessage?_canonical (takeHandshake?_ok taken), ?_⟩
      unfold acceptPlaintextHello at h
      split at h
      · exact .inl h
      · obtain ⟨_, accepted, h⟩ := except_bind_ok_inv h
        cases h
        exact .inr ⟨accepted, rfl⟩
    · cases h
  · cases h; exact .inl ⟨rfl, rfl⟩

private theorem feedPlaintextHandshake_write {state next : State}
    {fragment wire : ByteArray}
    (h : feedPlaintextHandshake state fragment = .ok (next, wire)) :
    WriteEffect state next wire := by
  rcases feedPlaintextHandshake_cases h with ⟨rfl, rfl⟩ | ⟨_, _, retry | ⟨hello, rfl⟩⟩
  · exact Record.Extends.refl _
  · obtain ⟨step⟩ := retryResult retry
    simp only [step.updated, step.emitted]
    change Record.Extends state.writeKeys? state.writeKeys? _
    rw [step.idle.1]
    apply Record.Extends.trans _ (Record.encodePlaintextHandshake_write step.framed)
    rcases step.compatibility with empty | sent
    · rw [empty]; exact .refl _
    · exact .plain (.of_ccs sent)
  · exact acceptServerHello_write hello

private theorem processProtectedRecord_write {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire)) :
    WriteEffect state next wire := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨readKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨opened, _, h⟩ := except_bind_ok_inv h
  obtain ⟨nextReadKeys, plaintext⟩ := opened
  split at h
  · split at h
    · cases h
      exact Record.Extends.refl _
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := if_throw_ok h
        cases h
        exact Record.Extends.refl _
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
        obtain ⟨stateH, wireH⟩ := pair
        cases h
        have hw := processHandshakeBuffer_write hpb
        exact hw
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
        obtain ⟨stateA, wireA⟩ := pair
        cases h
        have hw := processAlert_write hpa
        exact hw
      · cases h
  · split at h
    · obtain ⟨_, h⟩ := if_throw_ok h
      obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
      obtain ⟨stateH, wireH⟩ := pair
      cases h
      have hw := processHandshakeBuffer_write hpb
      exact hw
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
      obtain ⟨stateA, wireA⟩ := pair
      cases h
      have hw := processAlert_write hpa
      exact hw
    · cases h

private theorem processRecord_write {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire)) :
    WriteEffect state next wire := by
  unfold processRecord at h
  simp only [pure_bind] at h
  split at h <;> split at h <;>
    first
      | (obtain ⟨_, h⟩ := unless_ok h
         cases h
         exact Record.Extends.refl _)
      | (obtain ⟨⟨stateP, _⟩, hfp, h⟩ := except_bind_ok_inv h
         cases h
         have hw := feedPlaintextHandshake_write hfp
         exact hw)
      | (obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
         obtain ⟨stateA, wireA⟩ := pair
         cases h
         have hw := processAlert_write hpa
         exact hw)
      | exact processProtectedRecord_write h
      | cases h

private theorem processRecords_write {state : State}
    {records : List Record.RawRecord} {plaintext wireBytes : ByteArray}
    {out : Output}
    (h : processRecords state records plaintext wireBytes = .ok out) :
    ∃ wire, out.wireBytes = wireBytes ++ wire ∧
      WriteEffect state out.state wire := by
  induction records generalizing state plaintext wireBytes with
  | nil =>
      unfold processRecords at h
      cases h
      exact ⟨.empty, ByteArray.append_empty.symm, Record.Extends.refl _⟩
  | cons record rest ih =>
      unfold processRecords at h
      split at h
      · cases h
        exact ⟨.empty, ByteArray.append_empty.symm, Record.Extends.refl _⟩
      · split at h
        · cases h
        · rename_i stateN cleartext outbound hpr
          have h1 := processRecord_write hpr
          obtain ⟨restWire, heq, h2⟩ := ih h
          exact ⟨outbound ++ restWire, heq.trans ByteArray.append_assoc, Record.Extends.trans h1 h2⟩

private theorem processRecords_write_error {state : State}
    {records : List Record.RawRecord} {plaintext wireBytes : ByteArray}
    {failure : Failure}
    (h : processRecords state records plaintext wireBytes = .error failure) :
    ∃ wire, failure.wireBytes = wireBytes ++ wire ∧
      FinalWrite state failure.state wire := by
  induction records generalizing state plaintext wireBytes with
  | nil => unfold processRecords at h; cases h
  | cons record rest ih =>
      unfold processRecords at h
      split at h
      · cases h
      · split at h
        · cases h
          refine ⟨.empty, ByteArray.append_empty.symm, state, Record.Extends.refl _, ?_⟩
          simp only
          split <;> simp
        · rename_i stateN cleartext outbound hpr
          have h1 := processRecord_write hpr
          obtain ⟨restWire, heq, last, h2, eq⟩ := ih h
          exact ⟨outbound ++ restWire, heq.trans ByteArray.append_assoc, last, Record.Extends.trans h1 h2, eq⟩


/-- A successful feed is exactly the output of processing a framed prefix.
A peer already closed processes the empty prefix. -/
private theorem feedWithFailure_ok {initial : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure initial chunk = .ok out) :
    ∃ decoder records, processRecords { initial with decoder } records .empty .empty = .ok out := by
  unfold feedWithFailure at h
  split at h
  case isTrue => cases h
  split at h
  · cases h
    exact ⟨initial.decoder, [], rfl⟩
  · split at h
    rename_i decoder records trailing _
    split at h
    · cases h
    · rename_i result hp
      refine ⟨decoder, records.toList, ?_⟩
      split at h
      · cases h; exact hp
      · split at h
        · cases h; exact hp
        · cases h

/-- Everything a successful `feed` protects — a client Finished or reciprocal
KeyUpdate — is accounted for. Local `close_notify` is covered separately by
`closeNotify_write`. -/
theorem feedWithFailure_write {initial : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure initial chunk = .ok out) :
    WriteEffect initial out.state out.wireBytes := by
  obtain ⟨_, _, hp⟩ := feedWithFailure_ok h
  obtain ⟨wire, heq, hw⟩ := processRecords_write hp
  rw [ByteArray.empty_append] at heq
  subst wire
  exact hw

/-- The same holds for the state a failed `feed` hands back for sealing a fatal
alert: it is reachable from the input by the engine's own seals, so the alert
does not reuse a nonce either. -/
theorem feedWithFailure_write_error {initial : State} {chunk : ByteArray}
    {failure : Failure} (h : feedWithFailure initial chunk = .error failure) :
    FinalWrite initial failure.state failure.wireBytes := by
  unfold feedWithFailure at h
  split at h
  case isTrue => cases h; exact Ending.keep (Record.Extends.refl _)
  split at h
  · cases h
  · split at h
    split at h
    · rename_i failed hp
      cases h
      obtain ⟨wire, heq, hw⟩ := processRecords_write_error hp
      rw [ByteArray.empty_append] at heq
      subst wire
      exact hw
    · rename_i result hp
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          obtain ⟨wire, heq, hw⟩ := processRecords_write hp
          rw [ByteArray.empty_append] at heq
          subst wire
          exact Ending.keep hw

theorem feed_write {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) : WriteEffect state out.state out.wireBytes := by
  unfold feed at h
  split at h
  · rename_i output hfeed
    cases h
    exact feedWithFailure_write hfeed
  · cases h

private theorem requestKeyUpdate_ok {state : State} {peer : Bool} {out : Output}
    (h : requestKeyUpdate state peer = .ok out) :
    state.phase = .connected ∧ state.localClosed = false ∧
    state.sendingKeyUpdates < maxSendingKeyUpdates ∧
    sendKeyUpdateResponse state (if peer then .updateRequested else .updateNotRequested) =
      .ok (out.state, out.wireBytes) ∧ out.plaintext = ByteArray.empty := by
  unfold requestKeyUpdate at h
  obtain ⟨_, h⟩ := if_throw_ok h
  obtain ⟨phase, h⟩ := unless_ok h
  obtain ⟨active, h⟩ := if_throw_ok h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  by_cases limit : state.sendingKeyUpdates < maxSendingKeyUpdates <;> simp only [limit, ite_true, ite_false] at h
  · obtain ⟨⟨next, wire⟩, sent, h⟩ := except_bind_ok_inv h
    cases h
    exact ⟨phase_eq_of_beq phase, active, limit, sent, rfl⟩
  · cases h

/-- Initiation seals the specified request under the old keys and installs
exactly one successor, preserving all read and exporter state. -/
theorem requestKeyUpdate_epoch {state : State} {peer : Bool} {out : Output}
    (h : requestKeyUpdate state peer = .ok out) :
    state.phase = .connected ∧ state.localClosed = false ∧
    state.sendingKeyUpdates < maxSendingKeyUpdates ∧
    ∃ message keys advanced updated,
      Handshake.encodeKeyUpdate (if peer then .updateRequested else .updateNotRequested) = .ok message ∧
      state.writeKeys? = some keys ∧
      Record.«seal» keys .handshake message.encoded = .ok (advanced, out.wireBytes) ∧
      advanced.update = .ok updated ∧
      out.state = { state with
        writeKeys? := some updated
        sendingKeyUpdates := state.sendingKeyUpdates + 1
        peerKeyUpdatePending := peer || state.peerKeyUpdatePending } ∧ out.plaintext = ByteArray.empty := by
  obtain ⟨phase, active, limit, sent, empty⟩ := requestKeyUpdate_ok h
  unfold sendKeyUpdateResponse at sent
  rw [ite_eq_left limit] at sent
  obtain ⟨message, encoded, sent⟩ := except_bind_ok_inv sent
  obtain ⟨keys, selected, sent⟩ := except_bind_ok_inv sent
  obtain ⟨⟨advanced, wire⟩, sealed, sent⟩ := except_bind_ok_inv sent
  obtain ⟨updated, installed, sent⟩ := except_bind_ok_inv sent
  have eq := Prod.mk.inj (Except.ok.inj sent)
  rw [eq.2] at sealed
  refine ⟨phase, active, limit, message, keys, advanced, updated, liftHandshake_ok encoded,
    requireWriteKeys_ok selected, liftRecord_ok sealed, liftRecord_ok installed, ?_, empty⟩
  cases peer <;> exact eq.1.symm

theorem step_write {state : State} {op : Op} {out : Output}
    (h : step state op = .ok out) : FinalWrite state out.state out.wireBytes := by
  unfold step at h
  split at h
  · exact Ending.keep (feed_write h)
  · exact Ending.keep (sealApplication_write h)
  · exact Ending.keep (closeNotify_write h)
  · exact sealFatalAlert_write h
  · exact Ending.keep (sendKeyUpdateResponse_write (requestKeyUpdate_ok h).2.2.2.1)

/-- **Every record a run protects is threaded through the engine's own state.**
-/
theorem run_write {ops : List Op} : ∀ {state : State} {out : Output},
    run state ops = .ok out → FinalWrite state out.state out.wireBytes := by
  induction ops with
  | nil =>
      intro state out h
      unfold run at h; cases h; exact Ending.keep (Record.Extends.refl _)
  | cons op rest ih =>
      intro state out h
      unfold run at h
      split at h
      · cases h
      · rename_i out1 hstep
        split at h
        · cases h
        · rename_i final hrun
          obtain ⟨mid, first, hend⟩ := step_write hstep
          rcases hend with same | terminal
          · obtain ⟨last, tail, finalEq⟩ := ih hrun
            cases h
            rw [same] at tail
            exact ⟨last, Record.Extends.trans first tail, finalEq⟩
          · rw [terminal] at hrun
            obtain ⟨rfl, rfl⟩ := run_after_terminate hrun
            cases h
            exact ⟨mid, by simpa using first, .inr rfl⟩

/-! ## Handshake state invariants -/

/-- A live established connection holds both application traffic epochs, with the
handshake secrets and transcript erased. A fatal shutdown drops both epochs.
In either plaintext ServerHello phase
there are no traffic keys, so the client cannot decrypt application data.
After a retry it also remembers which suite the final ServerHello must use.

Only `acceptServerHello` installs the first write epoch. This anchors the
schedule trace in `run_nonce_trace_spec` at `none`. The complementary delivery
laws `feed_plaintext_connected` and `run_plaintext_connected` show that any
feed or run delivering plaintext ends in the connected phase. -/
def State.WellFormed (state : State) : Prop :=
  (state.phase = .connected →
    (state.writeKeys?.isSome = true ∨ state.fatalClosed = true) ∧ (state.readKeys?.isSome = true ∨ state.fatalClosed = true) ∧
      state.handshakeSecret? = none ∧
      state.clientHandshakeTrafficSecret? = none ∧
      state.serverHandshakeTrafficSecret? = none ∧
      state.transcript = ByteArray.empty) ∧
  (state.phase.awaitingHello = true →
    state.readKeys? = none ∧ state.writeKeys? = none) ∧
  (state.phase = .waitingRetryServerHello → state.hrrCipherSuite?.isSome = true)

/-- The established-connection clause, as a projection. -/
theorem State.WellFormed.connected {state : State} (h : state.WellFormed)
    (hc : state.phase = .connected) :
    (state.writeKeys?.isSome = true ∨ state.fatalClosed = true) ∧ (state.readKeys?.isSome = true ∨ state.fatalClosed = true) ∧
      state.handshakeSecret? = none ∧
      state.clientHandshakeTrafficSecret? = none ∧
      state.serverHandshakeTrafficSecret? = none ∧
      state.transcript = ByteArray.empty := h.1 hc

/-- **A client waiting for the ServerHello holds no read epoch**, so it can
decrypt nothing and therefore deliver nothing. -/
theorem State.WellFormed.noReadKeys {state : State} (h : state.WellFormed)
    (hp : state.phase = .waitingServerHello) : state.readKeys? = none := (h.2.1 (by rw [hp]; rfl)).1

/-- **A client waiting for the ServerHello holds no write epoch either.** The
mirror of `noReadKeys`, and what makes the ServerHello the *first* epoch of the
connection: `acceptServerHello` cannot be replacing one (see
`run_nonce_trace_spec`, where that is exactly what anchors the schedule
trace). -/
theorem State.WellFormed.noWriteKeys {state : State} (h : state.WellFormed)
    (hp : state.phase = .waitingServerHello) : state.writeKeys? = none := (h.2.1 (by rw [hp]; rfl)).2

/-- Opening a record needs a read epoch, so a successful `requireReadKeys`
witnesses that the state holds one. -/
private theorem requireReadKeys_isSome {state : State}
    {keys : Record.TrafficKeys} (h : requireReadKeys state = .ok keys) :
    state.readKeys?.isSome = true := by
  unfold requireReadKeys at h
  split at h
  · rename_i hk; rw [hk]; rfl
  · cases h

/-- Opening a record uses the read epoch the state carries. -/
private theorem requireReadKeys_ok {state : State} {keys : Record.TrafficKeys}
    (h : requireReadKeys state = .ok keys) : state.readKeys? = some keys := by
  unfold requireReadKeys at h
  cases hk : state.readKeys? with
  | none => rw [hk] at h; cases h
  | some k => rw [hk] at h; cases h; rfl

/-- Protecting a record needs a write epoch, so a successful `requireWriteKeys`
witnesses that the state holds one. -/
private theorem requireWriteKeys_isSome {state : State}
    {keys : Record.TrafficKeys} (h : requireWriteKeys state = .ok keys) :
    state.writeKeys?.isSome = true := by
  rw [requireWriteKeys_ok h]; rfl

/-- Transfer the invariant across a state update that changes no field it
mentions, except by installing traffic keys. A *new* epoch — in either
direction — is only ever derived from an existing one, so the second disjunct of
`hread` / `hwrite` carries the witness that `s` already had one, which is what
keeps the `waitingServerHello` clause true of `t`. -/
private theorem wellFormed_transfer {s t : State} (hinv : s.WellFormed)
    (hfatal : t.fatalClosed = s.fatalClosed)
    (hphase : t.phase = s.phase) (hsuite : t.hrrCipherSuite? = s.hrrCipherSuite?)
    (hwrite : t.writeKeys? = s.writeKeys? ∨
      (∃ k, t.writeKeys? = some k) ∧ s.writeKeys?.isSome = true)
    (hread : t.readKeys? = s.readKeys? ∨
      (∃ k, t.readKeys? = some k) ∧ s.readKeys?.isSome = true)
    (h1 : t.handshakeSecret? = s.handshakeSecret?)
    (h2 : t.clientHandshakeTrafficSecret? = s.clientHandshakeTrafficSecret?)
    (h3 : t.serverHandshakeTrafficSecret? = s.serverHandshakeTrafficSecret?)
    (h4 : t.transcript = s.transcript) : t.WellFormed := by
  refine ⟨fun hc => ?_, fun hp => ⟨?_, ?_⟩, fun hp => ?_⟩
  · obtain ⟨a, b, c, d, e, f⟩ := hinv.1 (hphase ▸ hc)
    refine ⟨?_, ?_, by rw [h1]; exact c, by rw [h2]; exact d,
      by rw [h3]; exact e, by rw [h4]; exact f⟩
    · cases hwrite with
      | inl hw => rw [hw, hfatal]; exact a
      | inr hw => obtain ⟨⟨k, hk⟩, -⟩ := hw; rw [hk]; exact .inl rfl
    · cases hread with
      | inl hr => rw [hr, hfatal]; exact b
      | inr hr => obtain ⟨⟨k, hk⟩, -⟩ := hr; rw [hk]; exact .inl rfl
  · cases hread with
    | inl hr => rw [hr]; exact (hinv.2.1 (hphase ▸ hp)).1
    | inr hr =>
        obtain ⟨-, hs⟩ := hr
        rw [(hinv.2.1 (hphase ▸ hp)).1] at hs
        exact absurd hs (by decide)
  · cases hwrite with
    | inl hw => rw [hw]; exact (hinv.2.1 (hphase ▸ hp)).2
    | inr hw =>
        obtain ⟨-, hs⟩ := hw
        rw [(hinv.2.1 (hphase ▸ hp)).2] at hs
        exact absurd hs (by decide)
  · rw [hsuite]; exact hinv.2.2 (hphase ▸ hp)

/-- A fresh client connection is waiting for the ServerHello and holds neither
traffic epoch. -/
private theorem start_phase_readKeys {config : Config} {out : Output}
    (h : start config = .ok out) :
    out.state.phase = .waitingServerHello ∧ out.state.readKeys? = none ∧
      out.state.writeKeys? = none := by
  unfold start at h
  simp only [pure_bind] at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, h⟩ := unless_ok h
  split at h <;>
    first
      | (obtain ⟨_, h⟩ := unless_ok h
         split at h <;>
           first
             | cases h
             | (obtain ⟨_, h⟩ := unless_ok h
                split at h <;>
                  first
                    | (obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                       obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                       obtain ⟨hello, _, h⟩ := except_bind_ok_inv h
                       obtain ⟨wire, _, h⟩ := except_bind_ok_inv h
                       obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                       cases h
                       exact ⟨rfl, rfl, rfl⟩)
                    | (split at h <;>
                        first
                          | cases h
                          | (obtain ⟨_, h⟩ := unless_ok h
                             obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                             obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                             obtain ⟨hello, _, h⟩ := except_bind_ok_inv h
                             obtain ⟨wire, _, h⟩ := except_bind_ok_inv h
                             obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                             cases h
                             exact ⟨rfl, rfl, rfl⟩))))
      | (split at h <;>
          first
            | cases h
            | (obtain ⟨_, h⟩ := unless_ok h
               split at h <;>
                 first
                   | (obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                      obtain ⟨hello, _, h⟩ := except_bind_ok_inv h
                      obtain ⟨wire, _, h⟩ := except_bind_ok_inv h
                      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                      cases h
                      exact ⟨rfl, rfl, rfl⟩)
                   | (split at h <;>
                       first
                         | cases h
                         | (obtain ⟨_, h⟩ := unless_ok h
                            obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                            obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                            obtain ⟨hello, _, h⟩ := except_bind_ok_inv h
                            obtain ⟨wire, _, h⟩ := except_bind_ok_inv h
                            obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                            cases h
                            exact ⟨rfl, rfl, rfl⟩))))
/-- A fresh client connection is waiting for the ServerHello. -/
theorem start_phase {config : Config} {out : Output}
    (h : start config = .ok out) :
    out.state.phase = .waitingServerHello := (start_phase_readKeys h).1

/-- A fresh connection awaits its first hello and has no traffic keys. -/
theorem start_wellFormed {config : Config} {out : Output}
    (h : start config = .ok out) : out.state.WellFormed := by
  refine ⟨fun hc => ?_, fun _ => (start_phase_readKeys h).2, fun hr => ?_⟩
  · rw [start_phase h] at hc; cases hc
  · rw [start_phase h] at hr; cases hr

theorem sealFatalAlert_wellFormed {state : State} {description : UInt8}
    {out : Output} (h : sealFatalAlert state description = .ok out)
    (hinv : state.WellFormed) : out.state.WellFormed := by
  rw [sealFatalAlert_terminated h]
  exact ⟨fun _ => ⟨.inr rfl, .inr rfl, rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩, hinv.2.2⟩

private theorem emitCloseNotify_wellFormed {state next : State} {wire : ByteArray}
    (h : emitCloseNotify state = .ok (next, wire)) (hinv : state.WellFormed) :
    next.WellFormed := by
  unfold emitCloseNotify at h
  split at h
  · cases h; exact hinv
  · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨sealedKeys, wireBytes⟩ := sealed
    cases h
    exact wellFormed_transfer hinv rfl rfl rfl (.inr ⟨⟨_, rfl⟩, requireWriteKeys_isSome hk⟩)
      (.inl rfl) rfl rfl
      rfl rfl

theorem sealApplication_wellFormed {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out)
    (hinv : state.WellFormed) : out.state.WellFormed := by
  unfold sealApplication at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h; exact hinv
      · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
        obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
        obtain ⟨nextKeys, records⟩ := sealed
        cases h
        exact wellFormed_transfer hinv rfl rfl rfl
          (.inr ⟨⟨_, rfl⟩, requireWriteKeys_isSome hk⟩) (.inl rfl) rfl rfl rfl rfl
  · cases h

theorem closeNotify_wellFormed {state : State} {out : Output}
    (h : closeNotify state = .ok out) (hinv : state.WellFormed) :
    out.state.WellFormed := by
  unfold closeNotify at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  obtain ⟨pair, hp, h⟩ := except_bind_ok_inv h
  obtain ⟨next, wire⟩ := pair
  cases h
  exact emitCloseNotify_wellFormed hp hinv

private theorem processAlert_wellFormed {state next : State} {fragment : ByteArray}
    {duringHandshake : Bool} {wire : ByteArray}
    (h : processAlert state fragment duringHandshake = .ok (next, wire))
    (hinv : state.WellFormed) : next.WellFormed := by
  unfold processAlert at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  split at h
  · split at h
    · cases h
    · cases h
      exact wellFormed_transfer hinv rfl rfl rfl (.inl rfl) (.inl rfl) rfl rfl rfl rfl
  · split at h
    · split at h
      case isTrue => cases h
      cases h
      exact hinv
    · cases h

private theorem sendKeyUpdateResponse_wellFormed {state next : State}
    {wire : ByteArray} {request : Handshake.KeyUpdateRequest}
    (h : sendKeyUpdateResponse state request = .ok (next, wire))
    (hinv : state.WellFormed) : next.WellFormed := by
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨advancedKeys, wireBytes⟩ := sealed
    obtain ⟨updatedKeys, hu, h⟩ := except_bind_ok_inv h
    cases h
    exact wellFormed_transfer hinv rfl rfl rfl
      (.inr ⟨⟨_, rfl⟩, requireWriteKeys_isSome hk⟩)
      (.inl rfl) rfl rfl rfl rfl
  · cases h
    exact hinv

private theorem acceptKeyUpdate_wellFormed {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire))
    (hinv : state.WellFormed) : next.WellFormed := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, hrk, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  have hsome := requireReadKeys_isSome hrk
  split at h
  · cases h
    exact wellFormed_transfer hinv rfl rfl rfl (.inl rfl) (.inr ⟨⟨_, rfl⟩, hsome⟩)
      rfl rfl rfl rfl
  · simp only [] at h
    split at h
    · cases h
      exact wellFormed_transfer hinv rfl rfl rfl (.inl rfl)
        (.inr ⟨⟨_, rfl⟩, hsome⟩) rfl rfl rfl rfl
    · exact sendKeyUpdateResponse_wellFormed h
        (wellFormed_transfer hinv rfl rfl rfl (.inl rfl)
          (.inr ⟨⟨_, rfl⟩, hsome⟩) rfl rfl rfl rfl)

/-- The client consumes its retained KEM private key and the received hybrid
share in the same computation whose result enters the key schedule. -/
theorem keyExchange_hybrid_source {state : State} {hello : Handshake.ServerHello} {shared : ByteArray}
    (group : hello.selectedGroup = .x25519mlkem768)
    (exchanged : keyExchange state hello = .ok shared) :
    ∃ keys, state.mlkemKeys = some keys ∧
      Hybrid.decapsulate .native state.x25519Private keys.privateKey hello.keyExchange = some shared := by
  unfold keyExchange at exchanged
  simp only [group] at exchanged
  split at exchanged
  · rename_i keys retained
    split at exchanged
    · rename_i output called
      cases exchanged
      exact ⟨keys, retained, called⟩
    · cases exchanged
  · cases exchanged

private theorem acceptServerHello_wellFormed {state next : State}
    {message : Handshake.Message}
    (h : acceptServerHello state message = .ok next) : next.WellFormed := by
  unfold acceptServerHello at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨hello, parsed, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  next suite _ =>
    obtain ⟨shared, exchanged, h⟩ := except_bind_ok_inv h
    obtain ⟨hsize, h⟩ := unless_ok h
    obtain ⟨writeKeys, hw, h⟩ := except_bind_ok_inv h
    obtain ⟨readKeys, hr, h⟩ := except_bind_ok_inv h
    cases h
    exact ⟨fun hc => (by cases hc), fun hp => (by cases hp), fun hr => (by cases hr)⟩
  next => cases h


/-- **The client reaches `connected` only by verifying the server Finished**,
and the established state carries application keys with the handshake secrets
and transcript dropped. -/
private theorem completeServerHandshake_wellFormed {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : completeServerHandshake state message = .ok (next, wire)) :
    next.WellFormed := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, _, h⟩ := except_bind_ok_inv h
  split at h
  case isFalse => cases h
  obtain ⟨handshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientHandshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨authentication, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨handshakeWriteKeys, hk, h⟩ := except_bind_ok_inv h
  obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
  obtain ⟨advancedKeys, finishedWire⟩ := sealed
  have hgoal : ∀ (st : State), st.phase = .connected →
      st.writeKeys? = some clientApplicationKeys →
      st.readKeys? = some serverApplicationKeys → st.handshakeSecret? = none →
      st.clientHandshakeTrafficSecret? = none →
      st.serverHandshakeTrafficSecret? = none →
      st.transcript = ByteArray.empty → st.WellFormed := by
    intro st hph a b c d e f
    exact ⟨fun _ => ⟨by rw [a]; exact .inl rfl, by rw [b]; exact .inl rfl, c, d, e, f⟩,
      fun hp => (by rw [hph] at hp; cases hp), fun hr => absurd (hph.symm.trans hr) (by decide)⟩
  split at h
  · cases h
    exact hgoal _ rfl rfl rfl rfl rfl rfl rfl
  · obtain ⟨compatibilityWire, _, h⟩ := except_bind_ok_inv h
    cases h
    exact hgoal _ rfl rfl rfl rfl rfl rfl rfl

/-- The connected client state releases every retained ECDHE scalar. -/
theorem completeServerHandshake_clears_ephemerals {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : completeServerHandshake state message = .ok (next, wire)) :
    next.x25519Private = ByteArray.empty ∧ next.p256Private = none ∧
      next.p384Private = none ∧ next.p521Private = none ∧ next.mlkemKeys = none := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, _, h⟩ := except_bind_ok_inv h
  split at h
  case isFalse => cases h
  obtain ⟨handshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientHandshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨authentication, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨handshakeWriteKeys, hk, h⟩ := except_bind_ok_inv h
  obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
  obtain ⟨advancedKeys, finishedWire⟩ := sealed
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem feedPlaintextHandshake_wellFormed {state next : State}
    {fragment wire : ByteArray}
    (h : feedPlaintextHandshake state fragment = .ok (next, wire))
    (hinv : state.WellFormed) : next.WellFormed := by
  rcases feedPlaintextHandshake_cases h with ⟨rfl, _⟩ | ⟨_, _, retry | ⟨hello, _⟩⟩
  · exact hinv
  · obtain ⟨step⟩ := retryResult retry
    rw [step.updated]
    exact ⟨fun hc => (by cases hc), fun _ => ⟨step.idle.2, step.idle.1⟩, fun _ => rfl⟩
  · exact acceptServerHello_wellFormed hello

private theorem processHandshakeBuffer_wellFormed {state next : State}
    {wire : ByteArray} (h : processHandshakeBuffer state = .ok (next, wire))
    (hinv : state.WellFormed) : next.WellFormed := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact hinv
  · rename_i message rest htake
    have hsize : rest.size < state.handshakeBuffer.front.size := takeHandshake?_size htake
    simp only [pure_bind] at h
    split at h
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      obtain ⟨alpn, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, h⟩ := unless_ok h
        apply processHandshakeBuffer_wellFormed h
        cases state.resumed <;> simp [State.WellFormed, appendTranscript, postExtensionsPhase, Phase.awaitingHello]
      · apply processHandshakeBuffer_wellFormed h
        cases state.resumed <;> simp [State.WellFormed, appendTranscript, postExtensionsPhase, Phase.awaitingHello]
    · split at h
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        exact processHandshakeBuffer_wellFormed h ⟨fun hc => (by cases hc), fun hp => (by cases hp), fun hr => (by cases hr)⟩
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        exact processHandshakeBuffer_wellFormed h ⟨fun hc => (by cases hc), fun hp => (by cases hp), fun hr => (by cases hr)⟩
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := unless_ok h
        exact processHandshakeBuffer_wellFormed h ⟨fun hc => (by cases hc), fun hp => (by cases hp), fun hr => (by cases hr)⟩
      · cases h
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      exact completeServerHandshake_wellFormed h
    · split at h
      · obtain ⟨ticket, _, h⟩ := except_bind_ok_inv h
        exact processHandshakeBuffer_wellFormed h hinv
      · split at h
        · obtain ⟨_, h⟩ := unless_ok h
          split at h
          · cases h
          · rename_i stateK wireK hacc
            split at h
            · cases h
            · rename_i stateF moreWire hnext
              have hbuf : stateK.handshakeBuffer.front.size <
                  state.handshakeBuffer.front.size := by
                rw [acceptKeyUpdate_buffered hacc]; exact hsize
              have h2 := processHandshakeBuffer_wellFormed hnext
                (acceptKeyUpdate_wellFormed hacc hinv)
              cases h
              exact h2
        · cases h
  termination_by state.handshakeBuffer.front.size
  decreasing_by
    all_goals first
      | exact hsize
      | exact hbuf

private theorem processProtectedRecord_wellFormed {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire))
    (hinv : state.WellFormed) : next.WellFormed := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨readKeys, hrk, h⟩ := except_bind_ok_inv h
  obtain ⟨opened, _, h⟩ := except_bind_ok_inv h
  obtain ⟨nextReadKeys, plaintext⟩ := opened
  have hinv' : ({ state with readKeys? := some nextReadKeys } : State).WellFormed :=
    wellFormed_transfer hinv rfl rfl rfl (.inl rfl)
      (.inr ⟨⟨_, rfl⟩, requireReadKeys_isSome hrk⟩) rfl rfl rfl rfl
  split at h
  · split at h
    · cases h
      exact hinv'
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := if_throw_ok h
        cases h
        exact hinv'
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
        obtain ⟨stateH, wireH⟩ := pair
        cases h
        exact processHandshakeBuffer_wellFormed hpb hinv'
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
        obtain ⟨stateA, wireA⟩ := pair
        cases h
        exact processAlert_wellFormed hpa hinv'
      · cases h
  · split at h
    · obtain ⟨_, h⟩ := if_throw_ok h
      obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
      obtain ⟨stateH, wireH⟩ := pair
      cases h
      exact processHandshakeBuffer_wellFormed hpb
        hinv'
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
      obtain ⟨stateA, wireA⟩ := pair
      cases h
      exact processAlert_wellFormed hpa hinv'
    · cases h

private theorem processRecord_wellFormed {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (hinv : state.WellFormed) : next.WellFormed := by
  unfold processRecord at h
  simp only [pure_bind] at h
  split at h <;> split at h <;>
    first
      | (obtain ⟨_, h⟩ := unless_ok h
         cases h
         exact hinv)
      | (obtain ⟨⟨stateP, _⟩, hfp, h⟩ := except_bind_ok_inv h
         cases h
         exact feedPlaintextHandshake_wellFormed hfp hinv)
      | (obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
         obtain ⟨stateA, wireA⟩ := pair
         cases h
         exact processAlert_wellFormed hpa hinv)
      | exact processProtectedRecord_wellFormed h hinv
      | cases h

private theorem processRecords_wellFormed {records : List Record.RawRecord} :
    ∀ {state : State} {plaintext wireBytes : ByteArray} {out : Output},
      processRecords state records plaintext wireBytes = .ok out →
        state.WellFormed → out.state.WellFormed := by
  induction records with
  | nil =>
      intro state plaintext wireBytes out h hinv
      unfold processRecords at h
      cases h
      exact hinv
  | cons record rest ih =>
      intro state plaintext wireBytes out h hinv
      unfold processRecords at h
      split at h
      · cases h
        exact hinv
      · split at h
        · cases h
        · rename_i stateN cleartext outbound hpr
          exact ih h (processRecord_wellFormed hpr hinv)

theorem feedWithFailure_wellFormed {initial : State} {chunk : ByteArray}
    {out : Output} (h : feedWithFailure initial chunk = .ok out)
    (hinv : initial.WellFormed) : out.state.WellFormed := by
  obtain ⟨_, _, hp⟩ := feedWithFailure_ok h
  exact processRecords_wellFormed hp hinv

theorem feed_wellFormed {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) (hinv : state.WellFormed) :
    out.state.WellFormed := by
  unfold feed at h
  split at h
  · rename_i output hfeed
    cases h
    exact feedWithFailure_wellFormed hfeed hinv
  · cases h

theorem step_wellFormed {state : State} {op : Op} {out : Output}
    (h : step state op = .ok out) (hinv : state.WellFormed) :
    out.state.WellFormed := by
  unfold step at h
  split at h
  · exact feed_wellFormed h hinv
  · exact sealApplication_wellFormed h hinv
  · exact closeNotify_wellFormed h hinv
  · exact sealFatalAlert_wellFormed h hinv
  · exact sendKeyUpdateResponse_wellFormed (requestKeyUpdate_ok h).2.2.2.1 hinv

/-- **The invariant survives a whole run.** -/
theorem run_wellFormed {ops : List Op} : ∀ {state : State} {out : Output},
    run state ops = .ok out → state.WellFormed → out.state.WellFormed := by
  induction ops with
  | nil =>
      intro state out h hinv
      unfold run at h; cases h; exact hinv
  | cons op rest ih =>
      intro state out h hinv
      unfold run at h
      split at h
      · cases h
      · rename_i out1 hstep
        split at h
        · cases h
        · rename_i final hrun
          have h2 := ih hrun (step_wellFormed hstep hinv)
          cases h
          exact h2

/-! ## Transition laws

The conjuncts of `State.WellFormed` are the facts that survive every step. These
are the facts about *individual* transitions: what must have been checked for a
step to be taken at all. -/

/-- **Application data is protected only by an established connection whose
local write direction is open.** A peer `close_notify` does not close this
direction. -/
theorem sealApplication_connected {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out) :
    state.phase = .connected ∧ state.localClosed = false := by
  unfold sealApplication at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  obtain ⟨hp, h⟩ := unless_ok h
  obtain ⟨hcl, h⟩ := if_throw_ok h
  exact ⟨phase_eq_of_beq hp, by simpa using hcl⟩

/-- **`close_notify` is sent only by an established connection.** -/
theorem closeNotify_connected {state : State} {out : Output}
    (h : closeNotify state = .ok out) : state.phase = .connected := by
  unfold closeNotify at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  obtain ⟨hp, h⟩ := unless_ok h
  exact phase_eq_of_beq hp

/-- **Inbound transport is ignored after the peer half-closes.** Once the
peer's `close_notify` has been received, feeding any later chunk returns the
same state and no plaintext or outbound bytes. The local write direction stays
available until the caller sends its own `close_notify`. -/
theorem feedWithFailure_peerClosed_ignored {state : State} {chunk : ByteArray}
    (hclosed : state.peerClosed = true) (live : state.fatalClosed = false) :
    feedWithFailure state chunk = .ok { state } := by
  simp [feedWithFailure, live, hclosed]

/-! ### Inbound application data

The mirror of `sealApplication_connected`: outbound, the engine refuses to
protect application data unless the connection is established; inbound, this is
the statement that the caller never *receives* application-data plaintext from
any other state. One lemma per level, each in the combined form "either we were
already connected, or this level produced plaintext — then the successor state
is connected", which is what lets a single induction cover a whole feed, since
`processRecords` accumulates plaintext across records. -/

private theorem emitCloseNotify_phase {state next : State} {wire : ByteArray}
    (h : emitCloseNotify state = .ok (next, wire)) : next.phase = state.phase := by
  unfold emitCloseNotify at h
  split at h
  · cases h; rfl
  · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨sealedKeys, wireBytes⟩ := sealed
    cases h
    rfl

private theorem processAlert_phase {state next : State} {fragment : ByteArray}
    {duringHandshake : Bool} {wire : ByteArray}
    (h : processAlert state fragment duringHandshake = .ok (next, wire)) :
    next.phase = state.phase := by
  unfold processAlert at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  split at h
  · split at h
    · cases h
    · cases h
      rfl
  · split at h
    · split at h
      case isTrue => cases h
      cases h
      rfl
    · cases h

private theorem sendKeyUpdateResponse_phase {state next : State} {wire : ByteArray}
    (h : sendKeyUpdateResponse state = .ok (next, wire)) :
  next.phase = state.phase := by
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨advancedKeys, wireBytes⟩ := sealed
    obtain ⟨updatedKeys, hu, h⟩ := except_bind_ok_inv h
    cases h
    rfl
  · cases h
    rfl

private theorem acceptKeyUpdate_phase {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    next.phase = state.phase := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h; rfl
  · simp only [] at h
    split at h
    · cases h; rfl
    · have hp := sendKeyUpdateResponse_phase h
      exact hp

/-- Post-handshake messages do not leave `connected`: the only ones the engine
accepts there are NewSessionTicket (retained) and KeyUpdate (an epoch change,
not a phase change). -/
private theorem processHandshakeBuffer_connected {state next : State}
    {wire : ByteArray} (h : processHandshakeBuffer state = .ok (next, wire))
    (hc : state.phase = .connected) : next.phase = .connected := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact hc
  · rename_i message rest htake
    have hsize : rest.size < state.handshakeBuffer.front.size := takeHandshake?_size htake
    simp only [pure_bind] at h
    split at h
    · cases h
    · cases h
    · rename_i hph
      have hph' : state.phase = Phase.waitingEncryptedExtensions := hph
      rw [hc] at hph'; cases hph'
    · rename_i hph
      have hph' : state.phase = Phase.waitingCertificate := hph
      rw [hc] at hph'; cases hph'
    · rename_i hph
      have hph' : state.phase = Phase.waitingCertificateVerify := hph
      rw [hc] at hph'; cases hph'
    · rename_i hph
      have hph' : state.phase = Phase.waitingServerFinished := hph
      rw [hc] at hph'; cases hph'
    · split at h
      · obtain ⟨ticket, _, h⟩ := except_bind_ok_inv h
        have h2 := processHandshakeBuffer_connected h hc
        exact h2
      · split at h
        · obtain ⟨_, h⟩ := unless_ok h
          split at h
          · cases h
          · rename_i stateK wireK hacc
            split at h
            · cases h
            · rename_i stateF moreWire hnext
              have hbuf : stateK.handshakeBuffer.front.size <
                  state.handshakeBuffer.front.size := by
                rw [acceptKeyUpdate_buffered hacc]; exact hsize
              have hck : stateK.phase = Phase.connected := by
                rw [acceptKeyUpdate_phase hacc]; exact hc
              have h2 := processHandshakeBuffer_connected hnext hck
              cases h
              exact h2
        · cases h
  termination_by state.handshakeBuffer.front.size
  decreasing_by
    all_goals first
      | exact hsize
      | exact hbuf

/-- The delivery point: a protected record hands plaintext up only from the
`applicationData` arm of the `connected` branch. -/
private theorem processProtectedRecord_plaintext {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire))
    (hp : state.phase = .connected ∨ plain.isEmpty = false) :
    next.phase = .connected := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨readKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨opened, _, h⟩ := except_bind_ok_inv h
  obtain ⟨nextReadKeys, plaintext⟩ := opened
  split at h
  · rename_i hph
    have hc : state.phase = Phase.connected := phase_eq_of_beq hph
    split at h
    · cases h
      exact hc
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := if_throw_ok h
        cases h
        exact hc
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
        obtain ⟨stateH, wireH⟩ := pair
        cases h
        have h2 := processHandshakeBuffer_connected hpb hc
        exact h2
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
        obtain ⟨stateA, wireA⟩ := pair
        cases h
        have h2 := processAlert_phase hpa
        exact h2.trans hc
      · cases h
  · rename_i hph
    have hph' : (state.phase == Phase.connected) = false :=
      Bool.eq_false_iff.mpr hph
    split at h
    · obtain ⟨_, h⟩ := if_throw_ok h
      obtain ⟨pair, _, h⟩ := except_bind_ok_inv h
      obtain ⟨stateH, wireH⟩ := pair
      cases h
      rcases hp with hc | hne
      · rw [hc] at hph'; exact absurd hph' (by decide)
      · exact absurd hne (by decide)
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨pair, _, h⟩ := except_bind_ok_inv h
      obtain ⟨stateA, wireA⟩ := pair
      cases h
      rcases hp with hc | hne
      · rw [hc] at hph'; exact absurd hph' (by decide)
      · exact absurd hne (by decide)
    · cases h

private theorem processRecord_plaintext {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (hp : state.phase = .connected ∨ plain.isEmpty = false) :
    next.phase = .connected := by
  unfold processRecord at h
  simp only [pure_bind] at h
  split at h <;> rename_i phase <;> split at h <;>
    first
      | exact processProtectedRecord_plaintext h hp
      | cases h
      | (have nonempty := hp.resolve_left (by rw [phase]; decide)
         first
           | (obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h
              cases h
              cases nonempty)
           | (obtain ⟨_, h⟩ := unless_ok h
              first
                | (cases h; cases nonempty)
                | (obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h
                   cases h
                   cases nonempty)))

private theorem append_isEmpty_false {a b : ByteArray}
    (h : (a ++ b).isEmpty = false) : a.isEmpty = false ∨ b.isEmpty = false := by
  simp only [ByteArray.isEmpty, beq_iff_eq, Bool.eq_false_iff, ne_eq,
    ByteArray.size_append] at h ⊢
  omega

/-- `connected` is absorbing across a whole feed. -/
private theorem processRecords_connected {records : List Record.RawRecord} :
    ∀ {state : State} {plaintext wireBytes : ByteArray} {out : Output},
      processRecords state records plaintext wireBytes = .ok out →
        state.phase = .connected → out.state.phase = .connected := by
  induction records with
  | nil =>
      intro state plaintext wireBytes out h hc
      unfold processRecords at h
      cases h
      exact hc
  | cons record rest ih =>
      intro state plaintext wireBytes out h hc
      unfold processRecords at h
      split at h
      · cases h
        exact hc
      · split at h
        · cases h
        · rename_i stateN cleartext outbound hpr
          exact ih h (processRecord_plaintext hpr (.inl hc))

private theorem processRecords_plaintext {records : List Record.RawRecord} :
    ∀ {state : State} {plaintext wireBytes : ByteArray} {out : Output},
      processRecords state records plaintext wireBytes = .ok out →
        (plaintext.isEmpty = false → state.phase = .connected) →
        out.plaintext.isEmpty = false → out.state.phase = .connected := by
  induction records with
  | nil =>
      intro state plaintext wireBytes out h hacc hne
      unfold processRecords at h
      cases h
      exact hacc hne
  | cons record rest ih =>
      intro state plaintext wireBytes out h hacc hne
      unfold processRecords at h
      split at h
      · cases h
        exact hacc hne
      · split at h
        · cases h
        · rename_i stateN cleartext outbound hpr
          refine ih h (fun hcat => ?_) hne
          rcases append_isEmpty_false hcat with hpl | hcl
          · exact processRecord_plaintext hpr (.inl (hacc hpl))
          · exact processRecord_plaintext hpr (.inr hcl)

/-- **Application-data plaintext reaches the caller only from an established
connection** — the inbound counterpart of `sealApplication_connected`. If a feed
hands back any plaintext at all, the state it hands back with it is
`connected`. -/
theorem feedWithFailure_plaintext_connected {initial : State} {chunk : ByteArray}
    {out : Output} (h : feedWithFailure initial chunk = .ok out)
    (hne : out.plaintext.isEmpty = false) : out.state.phase = .connected := by
  obtain ⟨_, _, hp⟩ := feedWithFailure_ok h
  exact processRecords_plaintext hp (fun hemp => absurd hemp (by decide)) hne

/-- `feed` never leaves an established connection. -/
theorem feedWithFailure_connected {initial : State} {chunk : ByteArray}
    {out : Output} (h : feedWithFailure initial chunk = .ok out)
    (hc : initial.phase = .connected) : out.state.phase = .connected := by
  obtain ⟨_, _, hp⟩ := feedWithFailure_ok h
  exact processRecords_connected hp hc

theorem feed_plaintext_connected {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) (hne : out.plaintext.isEmpty = false) :
    out.state.phase = .connected := by
  unfold feed at h
  cases hf : feedWithFailure state chunk with
  | error failure => rw [hf] at h; cases h
  | ok output =>
      rw [hf] at h
      cases h
      exact feedWithFailure_plaintext_connected hf hne

theorem feed_connected {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) (hc : state.phase = .connected) :
    out.state.phase = .connected := by
  unfold feed at h
  cases hf : feedWithFailure state chunk with
  | error failure => rw [hf] at h; cases h
  | ok output =>
      rw [hf] at h
      cases h
      exact feedWithFailure_connected hf hc

private theorem sealApplication_phase {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out) :
    out.state.phase = state.phase := by
  unfold sealApplication at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h; rfl
      · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
        obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
        obtain ⟨nextKeys, records⟩ := sealed
        cases h
        rfl
  · cases h

private theorem sealApplication_plaintext {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out) :
    out.plaintext = ByteArray.empty := by
  unfold sealApplication at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h; rfl
      · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
        obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
        obtain ⟨nextKeys, records⟩ := sealed
        cases h
        rfl
  · cases h

private theorem closeNotify_phase {state : State} {out : Output}
    (h : closeNotify state = .ok out) : out.state.phase = state.phase := by
  unfold closeNotify at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  obtain ⟨pair, hp, h⟩ := except_bind_ok_inv h
  obtain ⟨next, wire⟩ := pair
  cases h
  exact emitCloseNotify_phase hp

private theorem closeNotify_plaintext {state : State} {out : Output}
    (h : closeNotify state = .ok out) : out.plaintext = ByteArray.empty := by
  unfold closeNotify at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  obtain ⟨pair, hp, h⟩ := except_bind_ok_inv h
  obtain ⟨next, wire⟩ := pair
  cases h
  rfl

private theorem sealFatalAlert_phase {state : State} {description : UInt8}
    {out : Output} (h : sealFatalAlert state description = .ok out) :
    out.state.phase = state.phase := by
  rw [sealFatalAlert_terminated h]; rfl

private theorem sealFatalAlert_plaintext {state : State} {description : UInt8}
    {out : Output} (h : sealFatalAlert state description = .ok out) :
    out.plaintext = ByteArray.empty := by
  exact (sealFatalAlert_ok h).2.1

/-- Only `feed` produces plaintext; the send/close/alert operations return
none, so the law lifts to a single step unchanged. -/
theorem step_plaintext_connected {state : State} {op : Op} {out : Output}
    (h : step state op = .ok out) (hne : out.plaintext.isEmpty = false) :
    out.state.phase = .connected := by
  unfold step at h
  split at h
  · exact feed_plaintext_connected h hne
  · rw [sealApplication_plaintext h] at hne; cases hne
  · rw [closeNotify_plaintext h] at hne; cases hne
  · rw [sealFatalAlert_plaintext h] at hne; cases hne
  · rw [(requestKeyUpdate_ok h).2.2.2.2] at hne; cases hne

theorem step_connected {state : State} {op : Op} {out : Output}
    (h : step state op = .ok out) (hc : state.phase = .connected) :
    out.state.phase = .connected := by
  unfold step at h
  split at h
  · exact feed_connected h hc
  · rw [sealApplication_phase h]; exact hc
  · rw [closeNotify_phase h]; exact hc
  · rw [sealFatalAlert_phase h]; exact hc
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, eq, _⟩ := requestKeyUpdate_epoch h
    rw [eq]; exact hc

theorem run_connected {ops : List Op} : ∀ {state : State} {out : Output},
    run state ops = .ok out → state.phase = .connected →
      out.state.phase = .connected := by
  induction ops with
  | nil =>
      intro state out h hc
      unfold run at h; cases h; exact hc
  | cons op rest ih =>
      intro state out h hc
      unfold run at h
      split at h
      · cases h
      · rename_i out1 hstep
        split at h
        · cases h
        · rename_i final hrun
          have h2 := ih hrun (step_connected hstep hc)
          cases h
          exact h2

/-- **Over a whole run, too**: any plaintext the caller receives comes back
alongside an established connection. -/
theorem run_plaintext_connected {ops : List Op} : ∀ {state : State} {out : Output},
    run state ops = .ok out → out.plaintext.isEmpty = false →
      out.state.phase = .connected := by
  induction ops with
  | nil =>
      intro state out h hne
      unfold run at h; cases h; cases hne
  | cons op rest ih =>
      intro state out h hne
      unfold run at h
      split at h
      · cases h
      · rename_i out1 hstep
        split at h
        · cases h
        · rename_i final hrun
          cases h
          rcases append_isEmpty_false hne with h1 | h2
          · have hc := step_plaintext_connected hstep h1
            have h3 := run_connected hrun hc
            exact h3
          · have h3 := ih hrun h2
            exact h3

/-- **The client becomes connected only by verifying the server Finished**
against the transcript through the server's last handshake message, under the
server handshake traffic secret. This is the only transition into
`Phase.connected`. -/
theorem completeServerHandshake_verified {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : completeServerHandshake state message = .ok (next, wire)) :
    ∃ finished secret,
      Handshake.parseFinished message state.suite.hash = .ok finished ∧
        state.serverHandshakeTrafficSecret? = some secret ∧
        constantTimeEq (finishedVerifyData secret (state.suite.hash.digest state.transcript) state.suite.hash)
            finished.verifyData = true := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, hfin, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, hsec, h⟩ := except_bind_ok_inv h
  obtain ⟨hverify, h⟩ := unless_ok h
  refine ⟨finished, serverSecret, liftHandshake_ok hfin, ?_, hverify⟩
  unfold requireServerHandshakeTrafficSecret at hsec
  cases hs : state.serverHandshakeTrafficSecret? with
  | none => rw [hs] at hsec; cases hsec
  | some s => rw [hs] at hsec; cases hsec; rfl

/-- The client publishes exactly the path selected by its configured policy,
or no path when chain and hostname validation were disabled. -/
def VerifiedPeerPath (policy : Option PeerAuthPolicy)
    (certificates : Array TLS13.X509.Certificate)
    (published : Option TLS13.X509.Chain.VerifiedChain) : Prop :=
  match policy with
  | none => published = none
  | some configured => ∃ leaf verified,
      certificates[0]? = some leaf ∧
      TLS13.X509.Chain.validate configured.now leaf
        (certificates.extract 1 certificates.size) configured.trustStore
        10 128 .serverAuth configured.requireExplicitPurpose = .ok verified ∧
      TLS13.X509.Hostname.verifyHostname configured.hostname verified.leaf = .ok () ∧
      published = some verified

private theorem verifyServerIdentity_path {state : State}
    {path : Option TLS13.X509.Chain.VerifiedChain}
    (accepted : verifyServerIdentity state = .ok path) :
    VerifiedPeerPath state.peerAuth state.peerCertificates path := by
  unfold verifyServerIdentity at accepted
  split at accepted
  · rename_i absent
    cases accepted
    simp only [VerifiedPeerPath, absent]
  · rename_i policy configured
    split at accepted
    · rename_i leaf selected
      split at accepted
      · rename_i verified validated
        simp only [pure_bind] at accepted
        split at accepted
        · rename_i hostname
          cases accepted
          rw [configured]
          exact ⟨leaf, verified, selected, validated, hostname, rfl⟩
        · cases accepted
      · cases accepted
    · cases accepted

/-- Publishing a validated server path also releases the local identity and
its per-connection signing entropy. -/
theorem completeServerHandshake_verifiedChain {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (completed : completeServerHandshake state message = .ok (next, wire)) :
    VerifiedPeerPath state.peerAuth state.peerCertificates next.verifiedPeerChain? ∧
      next.identity = none ∧ next.clientSigningEntropy = {} := by
  unfold completeServerHandshake at completed
  simp only [pure_bind] at completed
  obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
  obtain ⟨_, completed⟩ := unless_ok completed
  obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
  obtain ⟨_, checked, completed⟩ := except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
  obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
  obtain ⟨⟨_, _⟩, _, completed⟩ := except_bind_ok_inv completed
  split at completed
  · cases completed
    exact ⟨verifyServerIdentity_path checked, rfl, rfl⟩
  · obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
    cases completed
    exact ⟨verifyServerIdentity_path checked, rfl, rfl⟩

/-- **A KeyUpdate installs the structural §7.2 successor epoch**: the peer's
new read traffic secret is derived from the old one by `"traffic upd"`, and its
record sequence number restarts at zero. This does not claim byte inequality
under a hypothetical HKDF collision. -/
theorem acceptKeyUpdate_epoch {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    ∃ keys keys', state.readKeys? = some keys ∧ next.readKeys? = some keys' ∧
      Record.updateTrafficSecret keys.secret keys.suite = .ok keys'.secret ∧
      keys'.seq = 0 := by
  unfold acceptKeyUpdate at h
  obtain ⟨update, _, h⟩ := except_bind_ok_inv h
  obtain ⟨readKeys, hread, h⟩ := except_bind_ok_inv h
  obtain ⟨updated, hupd, h⟩ := except_bind_ok_inv h
  have hread' : state.readKeys? = some readKeys := by
    unfold requireReadKeys at hread
    cases hs : state.readKeys? with
    | none => rw [hs] at hread; cases hread
    | some k => rw [hs] at hread; cases hread; rfl
  have hupd' := liftRecord_ok hupd
  refine ⟨readKeys, updated, hread', ?_, Record.TrafficKeys.secret_update hupd',
    Record.TrafficKeys.seq_update hupd'⟩
  split at h
  · cases h; rfl
  · simp only [] at h
    split at h
    · cases h; rfl
    · rw [sendKeyUpdateResponse_readKeys h]

/-- **The RFC 9846 sending-generation limit is inductive.** Starting at or
below the `2^48 - 1` cap, accepting a KeyUpdate cannot move the client above
it: a requested reciprocal update increments below the cap, and is suppressed
at the cap. The peer's read-side update is independent (see
`acceptKeyUpdate_epoch`). -/
theorem acceptKeyUpdate_sendingKeyUpdates_le {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (hbound : state.sendingKeyUpdates ≤ maxSendingKeyUpdates)
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    next.sendingKeyUpdates ≤ maxSendingKeyUpdates := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h
    exact hbound
  · simp only [] at h
    split at h
    · cases h
      exact hbound
    · unfold sendKeyUpdateResponse at h
      simp only [] at h
      split at h
      · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨sealed, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, _⟩ := sealed
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        cases h
        change state.sendingKeyUpdates + 1 ≤ maxSendingKeyUpdates
        omega
      · cases h
        exact hbound

/-- **Reciprocal KeyUpdate is suppressed at the RFC 9846 cap.** Once the
client has installed `2^48 - 1` sending generations, accepting any valid
KeyUpdate leaves the write keys and counter untouched and emits no response.
The read epoch still advances, as `acceptKeyUpdate_epoch` proves. -/
theorem acceptKeyUpdate_response_suppressed_at_limit {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (hlimit : maxSendingKeyUpdates ≤ state.sendingKeyUpdates)
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    next.writeKeys? = state.writeKeys? ∧
      next.sendingKeyUpdates = state.sendingKeyUpdates ∧
      wire = ByteArray.empty := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · simp only [] at h
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · unfold sendKeyUpdateResponse at h
      simp only [] at h
      split at h
      · omega
      · cases h
        exact ⟨rfl, rfl, rfl⟩

/-- Every reciprocal KeyUpdate that actually emits a record increments the
client's sending counter exactly once, and the resulting count remains within
the RFC 9846 limit. -/
theorem acceptKeyUpdate_response_increments {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire))
    (hemitted : wire ≠ ByteArray.empty) :
    next.sendingKeyUpdates = state.sendingKeyUpdates + 1 ∧
      next.sendingKeyUpdates ≤ maxSendingKeyUpdates := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨updatedReadKeys, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h
    exact absurd rfl hemitted
  · simp only [] at h
    split at h
    · cases h
      exact absurd rfl hemitted
    · change sendKeyUpdateResponse
        ({ state with readKeys? := some updatedReadKeys, peerKeyUpdatePending := false, consecutiveKeyUpdates := state.consecutiveKeyUpdates + 1 }) =
          .ok (next, wire) at h
      unfold sendKeyUpdateResponse at h
      split at h
      · rename_i hbelow
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨sealed, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, _⟩ := sealed
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        cases h
        constructor
        · rfl
        · change state.sendingKeyUpdates + 1 ≤ maxSendingKeyUpdates
          exact Nat.succ_le_of_lt hbelow
      · cases h
        exact absurd rfl hemitted

/-- A KeyUpdate crossing the local `close_notify` still advances the peer/read
epoch, but it cannot reopen the local write direction or emit a reciprocal
update. -/
theorem acceptKeyUpdate_localClosed_suppresses_response {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (hclosed : state.localClosed = true)
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    next.localClosed = true ∧
      next.writeKeys? = state.writeKeys? ∧
      next.sendingKeyUpdates = state.sendingKeyUpdates ∧
      wire = ByteArray.empty := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h
    exact ⟨hclosed, rfl, rfl, rfl⟩
  · simp [hclosed] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- A syntactically well-framed KeyUpdate whose request byte is neither zero
nor one is an RFC 9846 `illegal_parameter`, not a generic decode error. -/
theorem acceptKeyUpdate_invalid_request_illegalParameter (state : State)
    (message : Handshake.Message)
    (htype : message.msgType = Handshake.keyUpdateType)
    (hsize : message.body.size = 1)
    (hvalue : Handshake.KeyUpdateRequest.ofUInt8? (message.body.get! 0) = none) :
    acceptKeyUpdate state message = .error (.illegalParameter
      s!"invalid KeyUpdate request value {message.body.get! 0}") := by
  have hp : parseKeyUpdateForClient state message = .error (.illegalParameter
      s!"invalid KeyUpdate request value {message.body.get! 0}") := by
    unfold parseKeyUpdateForClient
    simp [htype, hsize, hvalue]
  unfold acceptKeyUpdate
  rw [hp]
  rfl

/-- **Accepting the ServerHello extends the transcript by exactly that
message.** -/
theorem acceptServerHello_transcript {state next : State}
    {message : Handshake.Message}
    (h : acceptServerHello state message = .ok next) :
    next.transcript = state.transcript ++ message.encoded := by
  unfold acceptServerHello at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨hello, parsed, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  next suite _ =>
    obtain ⟨shared, exchanged, h⟩ := except_bind_ok_inv h
    obtain ⟨hsize, h⟩ := unless_ok h
    obtain ⟨writeKeys, hw, h⟩ := except_bind_ok_inv h
    obtain ⟨readKeys, hr, h⟩ := except_bind_ok_inv h
    cases h
    rfl
  next => cases h


/-- The handshake stage and the number of reciprocal KeyUpdates distinguish
installations even if two derived keys happen to have identical bytes. -/
private def State.writeGeneration (s : State) : Nat × Nat :=
  (match s.phase with
   | .waitingServerHello | .waitingRetryServerHello => 0
   | .connected => 2
   | _ => 1, s.sendingKeyUpdates)

/-- A client record can install keys on ServerHello, Finished, or a reciprocal
KeyUpdate. Each ends its record, so the returned keys are the installed keys. -/
private def recordInstalls (s t : State) : List Record.TrafficKeys :=
  if s.writeGeneration = t.writeGeneration then [] else t.writeKeys?.toList

private theorem recordInstalls_same {s t : State} (h : s.writeGeneration = t.writeGeneration) :
    recordInstalls s t = [] := by simp [recordInstalls, h]

/-! Write installations and authenticated deliveries use the same replay.
Each observation is indexed by the exact state, input record and successor.
The successful-run theorems below and in `Authentication` relate both projections
to the executable loops, including termination at peer closure. -/

section
variable {α : Type} (observe : State → Record.RawRecord → State → List α)

private def replayRecords (state : State) (records : List Record.RawRecord) : List α :=
  match records with
  | [] => []
  | record :: rest =>
    if state.peerClosed then [] else
    match processRecord state record with
    | .error _ => []
    | .ok (next, _, _) => observe state record next ++ replayRecords next rest

private def replayFeed (state : State) (chunk : ByteArray) : List α :=
  if state.peerClosed then [] else
  let (decoder, records, _) := state.decoder.feedIncremental chunk
  replayRecords observe { state with decoder } records.toList

variable (localUpdate : State → Bool → List α)

private def replayStep (state : State) : Op → List α
  | .feed chunk => replayFeed observe state chunk
  | .requestKeyUpdate peer => localUpdate state peer
  | _ => []

private def replayRun (state : State) (ops : List Op) : List α :=
  match ops with
  | [] => []
  | op :: rest =>
    match step state op with
    | .error _ => []
    | .ok out => replayStep observe localUpdate state op ++ replayRun out.state rest

end

def feedInstalls (state : State) (chunk : ByteArray) : List Record.TrafficKeys :=
  replayFeed (fun s _ t => recordInstalls s t) state chunk

private def proactiveInstalls (state : State) (peer : Bool) : List Record.TrafficKeys :=
  match requestKeyUpdate state peer with
  | .ok out => recordInstalls state out.state
  | .error _ => []

def stepInstalls (state : State) (op : Op) : List Record.TrafficKeys :=
  replayStep (fun s _ t => recordInstalls s t) proactiveInstalls state op

/-- Every newly installed write epoch in order, excluding any existing keys. -/
def runInstalls (state : State) (ops : List Op) : List Record.TrafficKeys :=
  replayRun (fun s _ t => recordInstalls s t) proactiveInstalls state ops

/-- Existing write epoch, if any, followed by each installation during `run`. -/
def runWriteEpochs (state : State) (ops : List Op) : List Record.TrafficKeys :=
  state.writeKeys?.toList ++ runInstalls state ops

/-- Existing write epoch and the installations observed while feeding a chunk. -/
def feedWriteEpochs (state : State) (chunk : ByteArray) : List Record.TrafficKeys :=
  state.writeKeys?.toList ++ feedInstalls state chunk

/-- Sending data or alerts never creates another epoch, regardless of how
many records are sealed. The distinct-key premise is automatic in this case. -/
theorem runWriteEpochs_no_feed (state : State) {ops : List Op}
    (h : ∀ chunk, Op.feed chunk ∉ ops)
    (hu : ∀ peer, Op.requestKeyUpdate peer ∉ ops) :
    runWriteEpochs state ops = state.writeKeys?.toList := by
  suffices runInstalls state ops = [] by simp [runWriteEpochs, this]
  unfold runInstalls
  induction ops generalizing state with
  | nil => rfl
  | cons op rest ih =>
    have tail : ∀ chunk, Op.feed chunk ∉ rest :=
      fun chunk mem => h chunk (.tail _ mem)
    have head : replayStep (fun s _ t => recordInstalls s t) proactiveInstalls state op = [] := by
      cases op with
      | feed chunk => exact (h chunk (.head _)).elim
      | requestKeyUpdate peer => exact (hu peer (.head _)).elim
      | send | close | fatalAlert => rfl
    rw [replayRun]
    split
    · rfl
    · rw [head, ih _ tail (fun peer mem => hu peer (.tail _ mem))]; rfl

theorem feedWriteEpochs_eq {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) :
    feedWriteEpochs state chunk = runWriteEpochs state [.feed chunk] := by
  simp only [feedWriteEpochs, runWriteEpochs, runInstalls, replayRun, step, h,
    replayStep, feedInstalls, List.append_nil]

/-! ## The engine installs the RFC 8446 §7.1 epochs

The laws below tie the client's actual key installations to the specification in
`TLS13.KeySchedule.Spec`: at each transition, the epoch secrets the engine
stores are the specification's, derived from the right parent secret, under the
right label, over the right transcript.

As everywhere else, this is *structural* refinement. It is stated for an
arbitrary `Spec.Hkdf` the HACL\* bindings implement, so it says nothing about
what HKDF computes — only that the engine applies it in the RFC's shape. The
empirical half is `Test/HaclKat.lean`'s RFC 8448 vectors; if the two ever
disagree, the vectors are right. -/

open TLS13.KeySchedule

private theorem requireHandshakeSecret_ok {state : State} {secret : ByteArray}
    (h : requireHandshakeSecret state = .ok secret) :
    state.handshakeSecret? = some secret := by
  unfold requireHandshakeSecret at h
  cases hs : state.handshakeSecret? with
  | none => rw [hs] at h; cases h
  | some s => rw [hs] at h; cases h; rfl

/-- The handshake-traffic branch of the diagram, for the values the engine
holds at `acceptServerHello`. -/
private theorem hsEpoch_spec {hash : Hash} {H : Spec.Hkdf} (hi : ImplementsFor hash H) (inp : Spec.Inputs)
    (shared transcriptHash : ByteArray)
    {psk : ByteArray} (hpsk : inp.psk = psk) (hecdhe : inp.ecdhe = shared)
    (hempty : inp.hash .empty = hash.digest ByteArray.empty)
    (hsh : inp.hash .serverHello = transcriptHash) :
    handshakeSecretFor hash (earlySecretFor hash psk) shared (hash.digest ByteArray.empty)
        = Spec.secret H inp .handshake ∧
    deriveSecretFor hash (handshakeSecretFor hash (earlySecretFor hash psk) shared (hash.digest ByteArray.empty))
        "c hs traffic" transcriptHash = Spec.derived H inp .cHsTraffic ∧
    deriveSecretFor hash (handshakeSecretFor hash (earlySecretFor hash psk) shared (hash.digest ByteArray.empty))
        "s hs traffic" transcriptHash = Spec.derived H inp .sHsTraffic :=
  have hhs : handshakeSecretFor hash (earlySecretFor hash psk) shared (hash.digest .empty) =
      Spec.secret H inp .handshake := by
    have hs := handshakeSecretFor_spec hi inp
    rw [hpsk, hecdhe, hempty] at hs
    exact hs
  ⟨hhs, deriveSecretFor_node_spec hi inp .cHsTraffic hhs hsh,
    deriveSecretFor_node_spec hi inp .sHsTraffic hhs hsh⟩

/-- The application-traffic branch, for the values the engine holds at
`completeServerHandshake`. -/
private theorem apEpoch_spec {hash : Hash} {H : Spec.Hkdf} (hi : ImplementsFor hash H) (inp : Spec.Inputs)
    (handshake transcriptHash : ByteArray)
    (hhandshake : handshake = Spec.secret H inp .handshake)
    (hempty : inp.hash .empty = hash.digest ByteArray.empty)
    (hfin : inp.hash .serverFinished = transcriptHash) :
    deriveSecretFor hash (masterSecretFor hash handshake (hash.digest ByteArray.empty))
        "c ap traffic" transcriptHash = Spec.derived H inp .cApTraffic ∧
    deriveSecretFor hash (masterSecretFor hash handshake (hash.digest ByteArray.empty))
        "s ap traffic" transcriptHash = Spec.derived H inp .sApTraffic :=
  have hms := masterSecretFor_node_spec hi inp hhandshake hempty
  ⟨deriveSecretFor_node_spec hi inp .cApTraffic hms hfin,
    deriveSecretFor_node_spec hi inp .sApTraffic hms hfin⟩

/-- **The Finished MAC is keyed by RFC 8446 §4.4.4's `finished_key`**:
`HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)` — an *empty* context,
not a transcript hash — and the transcript hash is the HMAC message. -/
theorem finishedVerifyData_spec {hash : Hash} {H : Spec.Hkdf}
    (hi : ImplementsFor hash H) (trafficSecret transcriptHash : ByteArray) :
    finishedVerifyData trafficSecret transcriptHash hash =
      hash.hmac (Spec.finishedKey H trafficSecret) transcriptHash := by
  have he : expandLabelFor hash trafficSecret (Spec.Label.finished).text ByteArray.empty
      hash.length = Spec.finishedKey H trafficSecret := by
    rw [show hash.length = H.hashLen from hi.hashLen_eq.symm]
    exact expandLabelFor_spec hi trafficSecret .finished ByteArray.empty H.hashLen
  exact congrArg (fun k => hash.hmac k transcriptHash) he

/-- **Accepting the ServerHello installs the RFC 8446 §7.1 handshake-traffic
epochs.** There is an (EC)DHE 32-byte shared secret such that, for any
key-schedule inputs with the selected PSK (or zeros), that shared secret, and these transcript
hashes, the three secrets the client stores are exactly the specification's
`Handshake Secret`, `client_handshake_traffic_secret` and
`server_handshake_traffic_secret`, and the write and read epochs are their §7.3
record-protection states.

Note which transcript goes where: the `"derived"` step feeding the Handshake
Secret binds the **empty** message sequence, while `"c hs traffic"` and
`"s hs traffic"` bind ClientHello…ServerHello — which
`acceptServerHello_transcript` independently identifies as
`state.transcript ++ message.encoded`. -/
theorem acceptServerHello_keySchedule {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {message : Handshake.Message}
    (h : acceptServerHello state message = .ok next) :
    ∃ hello : Handshake.ServerHello, ∃ ecdhe : ByteArray,
      Handshake.parseServerHello message = .ok hello ∧
      ecdhe.size = hello.selectedGroup.sharedBytes ∧
      ∀ inp : Spec.Inputs,
        inp.psk = (state.selectedPSK hello).getD (zerosFor next.suite.hash) →
        inp.ecdhe = ecdhe →
        inp.hash .empty = next.suite.hash.digest ByteArray.empty →
        inp.hash .serverHello = next.suite.hash.digest (state.transcript ++ message.encoded) →
        next.handshakeSecret? = some (Spec.secret (H next.suite) inp .handshake) ∧
        next.clientHandshakeTrafficSecret? = some (Spec.derived (H next.suite) inp .cHsTraffic) ∧
        next.serverHandshakeTrafficSecret? = some (Spec.derived (H next.suite) inp .sHsTraffic) ∧
        (∃ wk, next.writeKeys? = some wk ∧
          Record.TrafficKeys.DerivedFrom (H next.suite) wk (Spec.derived (H next.suite) inp .cHsTraffic)) ∧
        (∃ rk, next.readKeys? = some rk ∧
          Record.TrafficKeys.DerivedFrom (H next.suite) rk (Spec.derived (H next.suite) inp .sHsTraffic)) := by
  unfold acceptServerHello at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨hello, parsed, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  next suite _ =>
    obtain ⟨shared, exchanged, h⟩ := except_bind_ok_inv h
    obtain ⟨hsize, h⟩ := unless_ok h
    obtain ⟨writeKeys, hw, h⟩ := except_bind_ok_inv h
    obtain ⟨readKeys, hr, h⟩ := except_bind_ok_inv h
    cases h
    refine ⟨hello, shared, Handshake.parseServerHello_of_detailed (liftServerHandshake_ok parsed),
      eq_of_beq hsize, fun inp hpsk hecdhe hempty hsh => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsEpoch_spec (hi suite) inp shared _ hpsk hecdhe hempty hsh
    refine ⟨congrArg some h1, congrArg some h2, congrArg some h3,
      ⟨writeKeys, rfl, ?_⟩, ⟨readKeys, rfl, ?_⟩⟩
    · rw [← h2]; exact Record.deriveTrafficKeys_spec (hi suite) (liftRecord_ok hw)
    · rw [← h3]; exact Record.deriveTrafficKeys_spec (hi suite) (liftRecord_ok hr)
  next => cases h


/-- **Becoming `connected` installs the RFC 8446 §7.1 application-traffic
epochs.** `completeServerHandshake` is the only transition into
`Phase.connected` (`completeServerHandshake_verified`), so this says: at the
moment the client is established, its write epoch is
`client_application_traffic_secret_0` and its read epoch is
`server_application_traffic_secret_0` — each `Derive-Secret` of the **Master**
Secret (not the Handshake Secret) over the ClientHello…server Finished
transcript, with their §7.3 key/IV/sequence state.

The hypotheses pin the inputs: `hhs` is the handshake secret the engine stored,
which `acceptServerHello_keySchedule` identifies as the specification's, so the
two laws compose into a statement about the whole handshake. -/
theorem completeServerHandshake_keySchedule {H : Spec.Hkdf}
    {state next : State} (hi : ImplementsFor state.suite.hash H) {message : Handshake.Message} {wire : ByteArray}
    (inp : Spec.Inputs)
    (hempty : inp.hash .empty = state.suite.hash.digest ByteArray.empty)
    (hfin : inp.hash .serverFinished =
      state.suite.hash.digest (state.transcript ++ message.encoded))
    (hhs : state.handshakeSecret? = some (Spec.secret H inp .handshake))
    (h : completeServerHandshake state message = .ok (next, wire)) :
    (∃ wk, next.writeKeys? = some wk ∧ wk.suite = state.suite ∧
      Record.TrafficKeys.DerivedFrom H wk (Spec.derived H inp .cApTraffic)) ∧
    (∃ rk, next.readKeys? = some rk ∧ rk.suite = state.suite ∧
      Record.TrafficKeys.DerivedFrom H rk (Spec.derived H inp .sApTraffic)) := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, _, h⟩ := except_bind_ok_inv h
  split at h
  case isFalse => cases h
  obtain ⟨handshake, hhsec, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, hcak, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, hsak, h⟩ := except_bind_ok_inv h
  obtain ⟨clientHandshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨authentication, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨handshakeWriteKeys, hk, h⟩ := except_bind_ok_inv h
  obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
  obtain ⟨advancedKeys, finishedWire⟩ := sealed
  have hhandshake : handshake = Spec.secret H inp .handshake := by
    rw [requireHandshakeSecret_ok hhsec] at hhs
    exact Option.some.inj hhs
  obtain ⟨hc, hsv⟩ := apEpoch_spec hi inp handshake _ hhandshake hempty hfin
  have hgoal : ∀ n : State, n.writeKeys? = some clientApplicationKeys →
      n.readKeys? = some serverApplicationKeys →
      (∃ wk, n.writeKeys? = some wk ∧ wk.suite = state.suite ∧
        Record.TrafficKeys.DerivedFrom H wk (Spec.derived H inp .cApTraffic)) ∧
      (∃ rk, n.readKeys? = some rk ∧ rk.suite = state.suite ∧
        Record.TrafficKeys.DerivedFrom H rk (Spec.derived H inp .sApTraffic)) := by
    refine fun n hw hr => ⟨⟨clientApplicationKeys, hw, Record.deriveTrafficKeys_suite (liftRecord_ok hcak), ?_⟩,
      ⟨serverApplicationKeys, hr, Record.deriveTrafficKeys_suite (liftRecord_ok hsak), ?_⟩⟩
    · rw [← hc]; exact Record.deriveTrafficKeys_spec hi (liftRecord_ok hcak)
    · rw [← hsv]; exact Record.deriveTrafficKeys_spec hi (liftRecord_ok hsak)
  split at h
  · cases h; exact hgoal _ rfl rfl
  · obtain ⟨compatibilityWire, _, h⟩ := except_bind_ok_inv h
    cases h
    exact hgoal _ rfl rfl

/-- **The exporter master secret is RFC 8446 §7.1's `exp master`**: when the
client becomes established it keeps `Derive-Secret` of the **Master** Secret
under `"exp master"` over the ClientHello…server Finished transcript — the same
parent and transcript as the application traffic secrets, under the negotiated
suite's hash. `exportKeyingMaterial` derives every RFC 8446 §7.5 exporter value
from it. -/
theorem completeServerHandshake_exporterMasterSecret {H : Spec.Hkdf}
    {state next : State} (hi : ImplementsFor state.suite.hash H) {message : Handshake.Message} {wire : ByteArray}
    (inp : Spec.Inputs)
    (hempty : inp.hash .empty = state.suite.hash.digest ByteArray.empty)
    (hfin : inp.hash .serverFinished =
      state.suite.hash.digest (state.transcript ++ message.encoded))
    (hhs : state.handshakeSecret? = some (Spec.secret H inp .handshake))
    (h : completeServerHandshake state message = .ok (next, wire)) :
    next.exporterMasterSecret? = some (Spec.derived H inp .expMaster) := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, _, h⟩ := except_bind_ok_inv h
  split at h
  case isFalse => cases h
  obtain ⟨handshake, hhsec, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientHandshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨authentication, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨handshakeWriteKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨sealed, _, h⟩ := except_bind_ok_inv h
  obtain ⟨advancedKeys, finishedWire⟩ := sealed
  have hhandshake : handshake = Spec.secret H inp .handshake := by
    rw [requireHandshakeSecret_ok hhsec] at hhs
    exact Option.some.inj hhs
  have hexp := deriveSecretFor_node_spec hi inp .expMaster
    (masterSecretFor_node_spec hi inp hhandshake hempty) hfin
  split at h
  · cases h; exact congrArg some hexp
  · obtain ⟨compatibilityWire, _, h⟩ := except_bind_ok_inv h
    cases h
    exact congrArg some hexp

/-- **Client exporter derivation refines RFC 8446 §7.5**: a successful
`exportKeyingMaterial` call only occurs on an open established connection,
checks context/label/length bounds, returns `length` bytes, and computes
`Spec.exporter` from the connection's stored exporter master secret under the
negotiated cipher suite's hash. -/
theorem exportKeyingMaterial_spec {H : Spec.Hkdf}
    {state : State} (hi : ImplementsFor state.suite.hash H)
    {label : String} {length : Nat} {context out : ByteArray}
    (h : exportKeyingMaterial state label length context = .ok out) :
    state.phase = .connected ∧
    state.closed = false ∧
    context.size ≤ UInt32.size - 1 ∧
    TLS13.KeySchedule.validExporterLabel label = true ∧
    length ≤ TLS13.KeySchedule.maxExporterLength state.suite.hash ∧
    out.size = length ∧
    ∃ secret, state.exporterMasterSecret? = some secret ∧
      secret.size = state.suite.hash.length ∧
      out = Spec.exporter H secret label.toUTF8
        (state.suite.hash.digest ByteArray.empty) (state.suite.hash.digest context) length := by
  unfold exportKeyingMaterial at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  case isFalse => cases h
  rename_i hconn
  split at h
  case isTrue => cases h
  rename_i hnotclosed
  cases hexp : state.exporterMasterSecret? with
  | none =>
      rw [hexp] at h
      simp only [] at h
      split at h <;> cases h
  | some secret =>
      rw [hexp] at h
      simp only [] at h
      split at h
      case isFalse => cases h
      rename_i hctx
      split at h
      case isFalse => cases h
      rename_i hlbl
      split at h
      case isFalse => cases h
      rename_i hlen
      split at h
      · rename_i res hres
        cases h
        obtain ⟨hsec, hlbl', _, _, hlen', hout, heq⟩ := exporterFor_spec hi hres
        have hphase : state.phase = .connected := by
          unfold State.connected at hconn
          cases hp : state.phase <;> rw [hp] at hconn <;>
            first | rfl | exact absurd hconn (by decide)
        have hclosed : state.closed = false := by
          cases hc : state.closed <;> simp_all
        refine ⟨hphase, hclosed, hctx, hlbl', hlen', hout, secret, rfl, hsec, ?_⟩
        simpa [emptyTranscriptHash] using heq
      · cases h

/-- Sealing a fatal alert clears the retained exporter master secret. -/
theorem sealFatalAlert_clears_exporterMasterSecret {state : State} {description : UInt8}
    {out : Output} (h : sealFatalAlert state description = .ok out) :
    out.state.exporterMasterSecret? = none := by
  rw [sealFatalAlert_terminated h]; rfl

private theorem sendKeyUpdateResponse_exporterMasterSecret {state next : State}
    {wire : ByteArray} (h : sendKeyUpdateResponse state = .ok (next, wire)) :
    next.exporterMasterSecret? = state.exporterMasterSecret? := by
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h
    obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    cases h
    rfl
  · cases h
    rfl

/-- Post-handshake `KeyUpdate` leaves the connection's exporter master secret
unchanged (RFC 8446 §7.2 / §7.5). -/
theorem acceptKeyUpdate_exporterMasterSecret {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    next.exporterMasterSecret? = state.exporterMasterSecret? := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h; rfl
  · simp only [] at h
    split at h
    · cases h; rfl
    · rw [sendKeyUpdateResponse_exporterMasterSecret h]

private theorem sendKeyUpdateResponse_handshakeSecret {state next : State}
    {wire : ByteArray} (h : sendKeyUpdateResponse state = .ok (next, wire)) :
    next.handshakeSecret? = state.handshakeSecret? := by
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨keys, _, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, _, h⟩ := except_bind_ok_inv h
    obtain ⟨advancedKeys, wireBytes⟩ := sealed
    obtain ⟨updatedKeys, _, h⟩ := except_bind_ok_inv h
    cases h
    rfl
  · cases h
    rfl

private theorem acceptKeyUpdate_handshakeSecret {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    next.handshakeSecret? = state.handshakeSecret? := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h; rfl
  · simp only [] at h
    split at h
    · cases h; rfl
    · rw [sendKeyUpdateResponse_handshakeSecret h]

/-- **The client's whole encrypted server flight installs the RFC 8446 §7.1
application epochs.** `processHandshakeBuffer` consumes EncryptedExtensions,
Certificate, CertificateVerify and the server Finished in one call. Either it
did not reach the Finished — and the handshake secret is untouched, so the
epochs are unchanged — or it did, and there is a definite transcript (the
ClientHello…server Finished sequence the engine accumulated) such that for any
key-schedule inputs agreeing with the engine on the empty and
ClientHello…server Finished transcript hashes and on the handshake secret the
state carried, the installed write and read epochs are
`client_application_traffic_secret_0` and
`server_application_traffic_secret_0`.

Composed with `acceptServerHello_keySchedule` — which supplies exactly that
handshake secret, as the specification's — this links a real run of the client
from ServerHello to established connection to the RFC's derivation tree. What
is still not mechanised is the transport plumbing between `feed` and this
function (record framing, decryption and dispatch), which moves bytes and
touches no key state. -/
private theorem sendKeyUpdateResponse_suite {state next : State}
    {wireBytes : ByteArray}
    (h : sendKeyUpdateResponse state = .ok (next, wireBytes)) :
  next.suite = state.suite := by
  unfold sendKeyUpdateResponse at h
  split at h
  case isFalse =>
    cases h
    rfl
  case isTrue =>
    cases h1 : liftHandshake (Handshake.encodeKeyUpdate .updateNotRequested) with
    | error e => rw [h1, except_bind_error] at h; cases h
    | ok message =>
        rw [h1, except_bind_ok] at h
        cases h2 : requireWriteKeys state with
        | error e => rw [h2, except_bind_error] at h; cases h
        | ok writeKeys =>
            rw [h2, except_bind_ok] at h
            cases h3 : liftRecord
                (Record.«seal» writeKeys .handshake message.encoded) with
            | error e => rw [h3, except_bind_error] at h; cases h
            | ok sealed =>
                obtain ⟨advancedKeys, sealedBytes⟩ := sealed
                rw [h3, except_bind_ok] at h
                cases h4 : liftRecord advancedKeys.update with
                | error e =>
                    simp only [h4, except_bind_error] at h
                    cases h
                | ok updatedKeys =>
                    simp only [h4, except_bind_ok, except_pure,
                      Except.ok.injEq, Prod.mk.injEq] at h
                    rw [← h.1]

private theorem acceptKeyUpdate_suite {state next : State}
    {message : Handshake.Message} {wireBytes : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wireBytes)) :
  next.suite = state.suite := by
  unfold acceptKeyUpdate at h
  cases h1 : parseKeyUpdateForClient state message with
  | error e => rw [h1, except_bind_error] at h; cases h
  | ok update =>
      rw [h1, except_bind_ok] at h
      cases h2 : requireReadKeys state with
      | error e => rw [h2, except_bind_error] at h; cases h
      | ok readKeys =>
          rw [h2, except_bind_ok] at h
          cases h3 : liftRecord readKeys.update with
          | error e => rw [h3, except_bind_error] at h; cases h
          | ok updatedReadKeys =>
              rw [h3, except_bind_ok] at h
              cases hreq : update.request with
              | updateNotRequested =>
                  simp only [hreq, except_pure, Except.ok.injEq,
                    Prod.mk.injEq] at h
                  rw [← h.1]
              | updateRequested =>
                  simp only [hreq] at h
                  split at h
                  · cases h
                    rfl
                  · rw [sendKeyUpdateResponse_suite h]


theorem processHandshakeBuffer_keySchedule {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {wire : ByteArray}
    (h : processHandshakeBuffer state = .ok (next, wire)) :
    next.handshakeSecret? = state.handshakeSecret? ∨
    ∃ transcript : ByteArray, ∀ inp : Spec.Inputs,
      inp.hash .empty = state.suite.hash.digest ByteArray.empty →
      inp.hash .serverFinished = state.suite.hash.digest transcript →
      state.handshakeSecret? = some (Spec.secret (H state.suite) inp .handshake) →
      (∃ wk, next.writeKeys? = some wk ∧ wk.suite = state.suite ∧
        Record.TrafficKeys.DerivedFrom (H state.suite) wk (Spec.derived (H state.suite) inp .cApTraffic)) ∧
      (∃ rk, next.readKeys? = some rk ∧ rk.suite = state.suite ∧
        Record.TrafficKeys.DerivedFrom (H state.suite) rk (Spec.derived (H state.suite) inp .sApTraffic)) := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact Or.inl rfl
  · rename_i message rest htake
    have hsize : rest.size < state.handshakeBuffer.front.size := takeHandshake?_size htake
    simp only [pure_bind] at h
    split at h
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      obtain ⟨alpn, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, h⟩ := unless_ok h
        have hw := processHandshakeBuffer_keySchedule hi h
        exact hw
      · have hw := processHandshakeBuffer_keySchedule hi h
        exact hw
    · split at h
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_keySchedule hi h
        exact hw
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_keySchedule hi h
        exact hw
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := unless_ok h
        have hw := processHandshakeBuffer_keySchedule hi h
        exact hw
      · cases h
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      exact Or.inr ⟨state.transcript ++ message.encoded, fun inp h1 h2 h3 =>
        completeServerHandshake_keySchedule (hi _) inp h1 h2 h3 h⟩
    · split at h
      · obtain ⟨ticket, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_keySchedule hi h
        exact hw
      · split at h
        · obtain ⟨_, h⟩ := unless_ok h
          split at h
          · cases h
          · rename_i stateK wireK hacc
            split at h
            · cases h
            · rename_i stateF moreWire hnext
              cases h
              have hbuf : stateK.handshakeBuffer.front.size <
                  state.handshakeBuffer.front.size := by
                rw [acceptKeyUpdate_buffered hacc]; exact hsize
              have hk := acceptKeyUpdate_handshakeSecret hacc
              have hsuite := acceptKeyUpdate_suite hacc
              rcases processHandshakeBuffer_keySchedule hi hnext with hl | ⟨t, ht⟩
              · exact Or.inl (by rw [hl, hk])
              · exact Or.inr ⟨t, fun inp h1 h2 h3 => by
                  simpa only [hsuite] using ht inp
                    (by simpa only [hsuite] using h1) (by simpa only [hsuite] using h2)
                    (by simpa only [hsuite, hk] using h3)⟩
        · cases h
  termination_by state.handshakeBuffer.front.size
  decreasing_by
    all_goals first
      | exact hsize
      | exact hbuf

/-- **A KeyUpdate installs the RFC 8446 §7.2 successor epoch.** The new read
epoch's secret is `HKDF-Expand-Label(old, "traffic upd", "", Hash.length)` —
empty context, not a transcript hash — and its key, IV and sequence number are
that secret's §7.3 record-protection state. -/
theorem acceptKeyUpdate_keySchedule {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    ∃ keys keys', state.readKeys? = some keys ∧ next.readKeys? = some keys' ∧
      Record.TrafficKeys.DerivedFrom (H keys.suite) keys'
        (Spec.nextTrafficSecret (H keys.suite) keys.secret) := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨readKeys, hread, h⟩ := except_bind_ok_inv h
  obtain ⟨updated, hupd, h⟩ := except_bind_ok_inv h
  have hread' : state.readKeys? = some readKeys := by
    unfold requireReadKeys at hread
    cases hs : state.readKeys? with
    | none => rw [hs] at hread; cases hread
    | some k => rw [hs] at hread; cases hread; rfl
  refine ⟨readKeys, updated, hread', ?_,
    Record.TrafficKeys.update_spec (hi _) (liftRecord_ok hupd)⟩
  split at h
  · cases h; rfl
  · simp only [] at h
    split at h
    · cases h; rfl
    · rw [sendKeyUpdateResponse_readKeys h]

/-! ## A finite AEAD nonce trace refined by the key schedule

`acceptServerHello` installs `client_handshake_traffic_secret` and
`completeServerHandshake` replaces it with `client_application_traffic_secret_0`.
Each reciprocal KeyUpdate advances that node under `"traffic upd"`. The
resulting descriptors are strictly increasing nodes of the RFC 8446 §7.1 /
§7.2 schedule (`Record.Epoch.Lt`).

`run_nonce_trace_spec` projects the traffic secrets and AEAD keys from the
same execution. Both traces contain the same nonce sequence. Non-repetition
across epochs depends on distinct concrete keys in this finite execution. -/

/-- The label a client's write epoch is derived under in a given phase: RFC 8446
§7.1's `"c hs traffic"` while the handshake runs, `"c ap traffic"` once the
connection is established. -/
def writeEpochLabel : Phase → Spec.Label
  | .connected => .cApTraffic
  | _ => .cHsTraffic

theorem writeEpochLabel_valid (p : Phase) :
    writeEpochLabel p ≠ Spec.Label.trafficUpd := by
  cases p <;> (intro hc; cases hc)

theorem writeEpochLabel_of_ne_connected {p : Phase} (h : p ≠ .connected) :
    writeEpochLabel p = Spec.Label.cHsTraffic := by
  cases p <;> first | rfl | exact absurd rfl h

/-- **Which node of the key schedule a client's write state is in.** `none`
before the first epoch is installed; otherwise the §7.1 derivation the write
traffic secret came from, plus the number of §7.2 KeyUpdates since. The phase
fixes the label: a handshake-phase client writes under `"c hs traffic"`, an
established one under `"c ap traffic"`. -/
def State.WriteEpoch (H : CipherSuite → Spec.Hkdf) (state : State) (o : Option Record.Epoch) : Prop :=
  Record.EpochOf H o state.writeKeys? ∧
    ∀ e, o = some e → e.label = writeEpochLabel state.phase

theorem State.WriteEpoch.valid {H : CipherSuite → Spec.Hkdf} {state : State}
    {o : Option Record.Epoch} (h : state.WriteEpoch H o) :
    ∀ e, o = some e → e.Valid := by
  intro e he
  show e.label ≠ Spec.Label.trafficUpd
  rw [h.2 e he]
  exact writeEpochLabel_valid _

/-- A write path and its refinement use the very same installation list. -/
structure SpecEffect (H : CipherSuite → Spec.Hkdf) (before after : State)
    (wire : ByteArray) (installed : List Record.TrafficKeys) : Prop where
  traced : Record.Traced before.writeKeys? after.writeKeys? wire installed
  refines : ∀ o, before.WriteEpoch H o →
    ∃ o', after.WriteEpoch H o' ∧
      Record.SpecExtends H o o' before.writeKeys? after.writeKeys? wire installed

theorem SpecEffect.trans {H : CipherSuite → Spec.Hkdf} {a b c : State}
    {first rest : ByteArray} {xs ys : List Record.TrafficKeys}
    (h1 : SpecEffect H a b first xs) (h2 : SpecEffect H b c rest ys) :
    SpecEffect H a c (first ++ rest) (xs ++ ys) := by
  refine ⟨h1.traced.trans h2.traced, ?_⟩
  intro o ho
  obtain ⟨o', ho', hx⟩ := h1.refines o ho
  obtain ⟨o'', ho'', hx'⟩ := h2.refines o' ho'
  exact ⟨o'', ho'', hx.trans hx'⟩

theorem SpecEffect.within {H : CipherSuite → Spec.Hkdf} {before after : State}
    {wire : ByteArray} (hp : writeEpochLabel after.phase = writeEpochLabel before.phase)
    (hx : Record.WithinEpoch H before.writeKeys? after.writeKeys? wire) :
    SpecEffect H before after wire [] := by
  refine ⟨hx.traced, ?_⟩
  intro o ho
  obtain ⟨ha, hs⟩ := hx.apply ho.1
  exact ⟨o, ⟨ha, fun e he => by rw [hp]; exact ho.2 e he⟩, hs⟩

theorem SpecEffect.of_eq {H : CipherSuite → Spec.Hkdf} {a b c : State}
    {wire : ByteArray} {xs : List Record.TrafficKeys} (h : SpecEffect H b c wire xs)
    (hw : b.writeKeys? = a.writeKeys?)
    (hp : writeEpochLabel b.phase = writeEpochLabel a.phase) :
    SpecEffect H a c wire xs := by
  refine ⟨by rw [← hw]; exact h.traced, ?_⟩
  intro o ho
  have ho' : b.WriteEpoch H o :=
    ⟨by rw [hw]; exact ho.1, fun e he => by rw [hp]; exact ho.2 e he⟩
  obtain ⟨o', ho'', hx⟩ := h.refines o ho'
  rw [hw] at hx
  exact ⟨o', ho'', hx⟩

private theorem SpecEffect.buffer {H : CipherSuite → Spec.Hkdf} {a b c : State}
    {wire : ByteArray} (h : SpecEffect H b c wire (recordInstalls b c))
    (hw : b.writeKeys? = a.writeKeys?)
    (hp : writeEpochLabel b.phase = writeEpochLabel a.phase)
    (hg : b.writeGeneration = a.writeGeneration) :
    SpecEffect H a c wire (recordInstalls a c) := by
  unfold recordInstalls at *
  rw [hg] at h
  exact h.of_eq hw hp

/-- A successful client run always has a concrete trace. Only the additional
schedule refinement needs the invariant excluding pre-existing ServerHello keys. -/
private structure WritePath (H : CipherSuite → Spec.Hkdf) (a b : State)
    (wire : ByteArray) (installed : List Record.TrafficKeys) : Prop where
  traced : Record.Traced a.writeKeys? b.writeKeys? wire installed
  spec : a.WellFormed → SpecEffect H a b wire installed

private theorem SpecEffect.path {H : CipherSuite → Spec.Hkdf} {a b : State}
    {wire : ByteArray} {xs : List Record.TrafficKeys} (h : SpecEffect H a b wire xs) :
    WritePath H a b wire xs := ⟨h.traced, fun _ => h⟩

private theorem WritePath.trans {H : CipherSuite → Spec.Hkdf} {a b c : State}
    {first rest : ByteArray} {xs ys : List Record.TrafficKeys}
    (h1 : WritePath H a b first xs) (h2 : WritePath H b c rest ys)
    (wf : a.WellFormed → b.WellFormed) :
    WritePath H a c (first ++ rest) (xs ++ ys) :=
  ⟨h1.traced.trans h2.traced, fun ha => (h1.spec ha).trans (h2.spec (wf ha))⟩

theorem sealFatalAlert_epochs {H : CipherSuite → Spec.Hkdf} {state : State} {description : UInt8}
    {out : Output} (h : sealFatalAlert state description = .ok out) :
    Ending (fun last => SpecEffect H state last out.wireBytes []) out.state := by
  obtain ⟨closed, _, hw⟩ := sealFatalAlert_ok h
  rcases hw with ⟨hk, hs⟩ | ⟨before, after, hk, hs⟩
  · refine ⟨state, SpecEffect.within rfl ?_, .inr closed⟩
    rw [hk]
    exact Record.WithinEpoch.plain (.alert hs)
  · refine ⟨{state with writeKeys? := some after}, SpecEffect.within rfl ?_, .inr closed⟩
    show Record.WithinEpoch H state.writeKeys? (some after) _
    rw [hk]
    exact Record.WithinEpoch.of_seal hs

private theorem emitCloseNotify_epochs {H : CipherSuite → Spec.Hkdf} {state next : State}
    {wire : ByteArray} (h : emitCloseNotify state = .ok (next, wire)) :
    SpecEffect H state next wire [] := by
  unfold emitCloseNotify at h
  split at h
  · cases h; exact SpecEffect.within rfl (Record.WithinEpoch.refl _)
  · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨sealedKeys, wireBytes⟩ := sealed
    cases h
    refine SpecEffect.within rfl ?_
    show Record.WithinEpoch H state.writeKeys? (some sealedKeys) wire
    rw [requireWriteKeys_ok hk]
    exact Record.WithinEpoch.of_seal (liftRecord_ok hs)

theorem sealApplication_epochs {H : CipherSuite → Spec.Hkdf} {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out) :
    SpecEffect H state out.state out.wireBytes [] := by
  rcases sealApplication_seals h with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, hk, hs, rfl, _, he⟩
  · exact SpecEffect.within rfl (Record.WithinEpoch.refl _)
  · refine SpecEffect.within rfl ?_
    rw [hk]
    exact (Record.WithinEpoch.of_seal hs).trans (he H)

theorem closeNotify_epochs {H : CipherSuite → Spec.Hkdf} {state : State} {out : Output}
    (h : closeNotify state = .ok out) : SpecEffect H state out.state out.wireBytes [] := by
  unfold closeNotify at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  obtain ⟨pair, hp, h⟩ := except_bind_ok_inv h
  obtain ⟨next, wire⟩ := pair
  cases h
  exact emitCloseNotify_epochs hp

private theorem SpecEffect.noInstall {H : CipherSuite → Spec.Hkdf} {s t : State}
    (hw : s.writeKeys? = t.writeKeys?) (hp : t.phase = s.phase)
    (hg : s.writeGeneration = t.writeGeneration) :
    SpecEffect H s t .empty (recordInstalls s t) := by
  rw [recordInstalls_same hg]
  exact SpecEffect.within (by rw [hp]) (by rw [hw]; exact .refl _)

private theorem processAlert_epochs {H : CipherSuite → Spec.Hkdf} {state next : State}
    {fragment : ByteArray} {duringHandshake : Bool} {wire : ByteArray}
    (h : processAlert state fragment duringHandshake = .ok (next, wire)) :
    SpecEffect H state next wire (recordInstalls state next) := by
  unfold processAlert at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  split at h
  · split at h
    · cases h
    · cases h
      exact SpecEffect.noInstall rfl rfl rfl
  · split at h
    · split at h
      case isTrue => cases h
      cases h
      exact SpecEffect.noInstall rfl rfl rfl
    · cases h

/-- **A KeyUpdate response moves the write side to the §7.2 successor epoch.**
The reciprocal KeyUpdate is sealed under the old epoch — so that record is
accounted for in the old epoch's nonce budget — and only then is the traffic
secret rolled forward, to `HKDF-Expand-Label(old, "traffic upd", "", Hash.length)`, which
is a strictly later node of the schedule. -/
private theorem sendKeyUpdateResponse_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {wire : ByteArray}
    {request : Handshake.KeyUpdateRequest}
    (h : sendKeyUpdateResponse state request = .ok (next, wire)) : SpecEffect H state next wire (recordInstalls state next) := by
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨advancedKeys, wireBytes⟩ := sealed
    obtain ⟨updatedKeys, hu, h⟩ := except_bind_ok_inv h
    cases h
    have hw : state.writeKeys? = some keys := requireWriteKeys_ok hk
    rw [recordInstalls, ite_eq_right (by simp [State.writeGeneration])]
    refine ⟨?_, ?_⟩
    · rw [hw, ← ByteArray.append_empty (b := wire)]
      exact (Record.Traced.of_seal (liftRecord_ok hs)).trans (.rekey advancedKeys updatedKeys)
    intro o ho
    have hE : Record.EpochOf H o (some keys) := by rw [← hw]; exact ho.1
    obtain ⟨e, rfl, hsec, hsuite⟩ := Record.EpochOf.some_inv hE
    have hadv : advancedKeys.secret = e.secret H := by
      rw [Record.seal_secret_eq (liftRecord_ok hs)]; exact hsec
    have hadvSuite : advancedKeys.suite = e.suite := by
      rw [Record.seal_keys (liftRecord_ok hs)]
      exact hsuite
    have hupd := Record.TrafficKeys.update_spec (hi _) (liftRecord_ok hu)
    refine ⟨some e.next, ⟨Record.EpochOf.intro ?_ ?_, fun e' he' => ?_⟩, ?_⟩
    · rw [hupd.secret_eq, hadv, hadvSuite, Record.Epoch.secret_next]
    · exact (Record.TrafficKeys.update_suite (liftRecord_ok hu)).trans hadvSuite
    · cases he'
      exact ho.2 e rfl
    · rw [hw, ← ByteArray.append_empty (b := wire)]
      exact (Record.SpecExtends.of_seal (liftRecord_ok hs)).trans
        (Record.SpecExtends.rekey hadv (ho.valid e rfl) (Record.Epoch.lt_next e)
          (Record.protects_update hi (liftRecord_ok hu)))
  · cases h
    exact SpecEffect.noInstall rfl rfl rfl

private theorem acceptKeyUpdate_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    SpecEffect H state next wire (recordInstalls state next) := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h
    exact SpecEffect.noInstall rfl rfl rfl
  · simp only [] at h
    split at h
    · cases h
      exact SpecEffect.noInstall rfl rfl rfl
    · have hw := sendKeyUpdateResponse_epochs hi h
      exact SpecEffect.of_eq hw rfl rfl

/-- **Accepting the ServerHello installs the connection's first write epoch.**
In either plaintext phase `State.WellFormed` rules out any prior epoch. -/
private theorem acceptServerHello_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {message : Handshake.Message}
    (h : acceptServerHello state message = .ok next) :
    WritePath H state next .empty (recordInstalls state next) := by
  unfold acceptServerHello at h
  simp only [pure_bind] at h
  obtain ⟨hph, h⟩ := unless_ok h
  have phase := Phase.awaitingHello_cases hph
  have hgoal : ∀ (suite : CipherSuite) (parent ctx : ByteArray) (wk : Record.TrafficKeys) (n : State),
      Record.deriveTrafficKeys
          (TLS13.KeySchedule.deriveSecretFor suite.hash parent "c hs traffic" ctx) suite = .ok wk →
      n.writeKeys? = some wk →
      n.phase = .waitingEncryptedExtensions →
      WritePath H state n .empty (recordInstalls state n) := by
    intro suite parent ctx wk n hd hwk hn
    have diff : state.writeGeneration ≠ n.writeGeneration := by
      rcases phase with hp | hp <;> simp [State.writeGeneration, hp, hn]
    rw [recordInstalls, ite_eq_right diff, hwk]
    have trace : Record.Traced state.writeKeys? n.writeKeys? .empty [wk] := by
      rw [hwk]
      cases state.writeKeys? with
      | none => exact .install _
      | some _ => exact .rekey _ _
    refine ⟨trace, fun hinv => ⟨trace, ?_⟩⟩
    intro o ho
    have hnone := (hinv.2.1 hph).2
    have ho' : o = none := Record.EpochOf.none_inv (by rw [← hnone]; exact ho.1)
    subst ho'
    refine ⟨some ⟨parent, .cHsTraffic, ctx, 0, suite⟩, ⟨?_, fun e he => ?_⟩, ?_⟩
    · rw [hwk]
      exact Record.EpochOf.intro
        ((Record.deriveTrafficKeys_spec (hi suite) hd).secret_eq.trans
          (TLS13.KeySchedule.deriveSecretFor_spec (hi suite) parent .cHsTraffic ctx))
        (Record.deriveTrafficKeys_suite hd)
    · cases he
      rw [hn]; rfl
    · rw [hnone, hwk]
      exact Record.SpecExtends.install (Record.protects_derive hi hd)
  obtain ⟨hello, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  next suite _ =>
    obtain ⟨shared, _, h⟩ := except_bind_ok_inv h
    obtain ⟨_, h⟩ := unless_ok h
    obtain ⟨writeKeys, hw, h⟩ := except_bind_ok_inv h
    obtain ⟨readKeys, _, h⟩ := except_bind_ok_inv h
    cases h
    exact hgoal suite _ _ _ _ (liftRecord_ok hw) rfl rfl
  next => cases h


/-- **Becoming established moves the write side from the handshake epoch to the
application epoch.** `"c ap traffic"` sits at a later stage of the schedule than
`"c hs traffic"` (`Spec.Label.stage`), so the new epoch is strictly later than
the old one however many records the handshake epoch protected. The Finished
branch of the handshake parser fixes the source phase. -/
private theorem completeServerHandshake_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {message : Handshake.Message} {wire : ByteArray}
    (h : completeServerHandshake state message = .ok (next, wire))
    (phase : state.phase = .waitingServerFinished) :
    SpecEffect H state next wire (recordInstalls state next) := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, _, h⟩ := except_bind_ok_inv h
  split at h
  case isFalse => cases h
  obtain ⟨handshake, hhsec, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, hcak, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, hsak, h⟩ := except_bind_ok_inv h
  obtain ⟨clientHandshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨authentication, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨handshakeWriteKeys, hk, h⟩ := except_bind_ok_inv h
  obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
  obtain ⟨advancedKeys, finishedWire⟩ := sealed
  obtain ⟨suffix, heq, hsecret, _, he⟩ := sealClientFlight_write hs
  rw [ByteArray.empty_append] at heq
  subst suffix
  have hnc : state.phase ≠ .connected := by rw [phase]; intro h; cases h
  have hgoal : ∀ (parent ctx : ByteArray) (wk : Record.TrafficKeys) (n : State),
      Record.deriveTrafficKeys
          (TLS13.KeySchedule.deriveSecretFor state.suite.hash parent "c ap traffic" ctx) state.suite = .ok wk →
      n.writeKeys? = some wk →
      n.phase = .connected → SpecEffect H state n finishedWire (recordInstalls state n) := by
    intro parent ctx wk n hd hwk hn
    have hw : state.writeKeys? = some handshakeWriteKeys := requireWriteKeys_ok hk
    have diff : state.writeGeneration ≠ n.writeGeneration := by
      simp [State.writeGeneration, phase, hn]
    rw [recordInstalls, ite_eq_right diff, hwk]
    refine ⟨?_, ?_⟩
    · rw [hw, hwk, ← ByteArray.append_empty (b := finishedWire)]
      exact (he H).traced.trans (.rekey advancedKeys wk)
    intro o ho
    have hE : Record.EpochOf H o (some handshakeWriteKeys) := by rw [← hw]; exact ho.1
    obtain ⟨e, rfl, hsec, hsuite⟩ := Record.EpochOf.some_inv hE
    have hadv : advancedKeys.secret = e.secret H := hsecret.trans hsec
    have hlt : e.Lt ⟨parent, Spec.Label.cApTraffic, ctx, 0, state.suite⟩ := by
      refine Or.inl ?_
      rw [show e.label = Spec.Label.cHsTraffic from
        (ho.2 e rfl).trans (writeEpochLabel_of_ne_connected hnc)]
      exact (by decide : (1 : Nat) < 2)
    refine ⟨some ⟨parent, .cApTraffic, ctx, 0, state.suite⟩, ⟨?_, fun e' he' => ?_⟩, ?_⟩
    · rw [hwk]
      exact Record.EpochOf.intro
        ((Record.deriveTrafficKeys_spec (hi state.suite) hd).secret_eq.trans
          (TLS13.KeySchedule.deriveSecretFor_spec (hi state.suite) parent .cApTraffic ctx))
        (Record.deriveTrafficKeys_suite hd)
    · cases he'
      rw [hn]; rfl
    · rw [hw, hwk, ← ByteArray.append_empty (b := finishedWire)]
      exact ((he H).apply (Record.EpochOf.intro hsec hsuite)).2.trans
        (Record.SpecExtends.rekey hadv (ho.valid e rfl) hlt (Record.protects_derive hi hd))
  split at h
  · cases h
    exact SpecEffect.trans (b := state) (SpecEffect.within rfl (Record.WithinEpoch.refl _))
      (hgoal _ _ _ _ (liftRecord_ok hcak) rfl rfl)
  · obtain ⟨compatibilityWire, hccs, h⟩ := except_bind_ok_inv h
    cases h
    exact SpecEffect.trans (b := state)
      (SpecEffect.within rfl (Record.WithinEpoch.plain (.of_ccs (liftRecord_ok hccs))))
      (hgoal _ _ _ _ (liftRecord_ok hcak) rfl rfl)

/-- KeyUpdate must end its record. The recursive call on the empty remainder
therefore cannot install a second generation. -/
private theorem processHandshakeBuffer_no_more {s t : State} {wire : ByteArray}
    (h : processHandshakeBuffer s = .ok (t, wire)) (empty : s.handshakeBuffer.front.size = 0) :
    t = s ∧ wire = .empty := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩
  · rename_i message rest take
    have := takeHandshake?_size take
    omega

private theorem processHandshakeBuffer_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {wire : ByteArray}
    (h : processHandshakeBuffer state = .ok (next, wire)) :
    SpecEffect H state next wire (recordInstalls state next) := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact SpecEffect.noInstall rfl rfl rfl
  · rename_i message rest htake
    have hsize : rest.size < state.handshakeBuffer.front.size := takeHandshake?_size htake
    simp only [pure_bind] at h
    split at h
    · cases h
    · cases h
    · rename_i hph
      have hph' : writeEpochLabel state.phase = Spec.Label.cHsTraffic := by
        rw [show state.phase = Phase.waitingEncryptedExtensions from hph]; rfl
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      obtain ⟨alpn, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, h⟩ := unless_ok h
        have hw := processHandshakeBuffer_epochs hi h
        apply SpecEffect.buffer (a := state) hw rfl
        · cases state.resumed <;> simp [appendTranscript, postExtensionsPhase, hph, writeEpochLabel]
        · cases state.resumed <;> simp [State.writeGeneration, appendTranscript, postExtensionsPhase, hph]
      · have hw := processHandshakeBuffer_epochs hi h
        apply SpecEffect.buffer (a := state) hw rfl
        · cases state.resumed <;> simp [appendTranscript, postExtensionsPhase, hph, writeEpochLabel]
        · cases state.resumed <;> simp [State.writeGeneration, appendTranscript, postExtensionsPhase, hph]
    · rename_i hph
      have hph' : writeEpochLabel state.phase = Spec.Label.cHsTraffic := by
        rw [show state.phase = Phase.waitingCertificate from hph]; rfl
      split at h
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_epochs hi h
        exact SpecEffect.buffer hw rfl hph'.symm (by simp [State.writeGeneration, appendTranscript, hph])
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_epochs hi h
        exact SpecEffect.buffer hw rfl hph'.symm (by simp [State.writeGeneration, appendTranscript, hph])
    · rename_i hph
      have hph' : writeEpochLabel state.phase = Spec.Label.cHsTraffic := by
        rw [show state.phase = Phase.waitingCertificateVerify from hph]; rfl
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := unless_ok h
        have hw := processHandshakeBuffer_epochs hi h
        exact SpecEffect.buffer hw rfl hph'.symm (by simp [State.writeGeneration, appendTranscript, hph])
      · cases h
    · rename_i hph
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      have hw := completeServerHandshake_epochs hi h hph
      exact SpecEffect.of_eq hw rfl rfl
    · split at h
      · obtain ⟨ticket, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_epochs hi h
        exact SpecEffect.of_eq hw rfl rfl
      · split at h
        · obtain ⟨empty, h⟩ := unless_ok h
          split at h
          · cases h
          · rename_i stateK wireK hacc
            split at h
            · cases h
            · rename_i stateF moreWire hnext
              cases h
              have hempty : stateK.handshakeBuffer.front.size = 0 := by
                rw [acceptKeyUpdate_buffered hacc]
                simpa [ByteArray.isEmpty] using empty
              obtain ⟨rfl, rfl⟩ := processHandshakeBuffer_no_more hnext hempty
              rw [ByteArray.append_empty]
              exact (acceptKeyUpdate_epochs hi hacc).of_eq rfl rfl
        · cases h
  termination_by state.handshakeBuffer.front.size
  decreasing_by all_goals exact hsize

private theorem feedPlaintextHandshake_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {fragment wire : ByteArray}
    (h : feedPlaintextHandshake state fragment = .ok (next, wire)) :
    WritePath H state next wire (recordInstalls state next) := by
  rcases feedPlaintextHandshake_cases h with ⟨rfl, rfl⟩ | ⟨_, _, retry | ⟨hello, rfl⟩⟩
  · apply SpecEffect.path
    exact SpecEffect.noInstall rfl rfl rfl
  · obtain ⟨step⟩ := retryResult retry
    simp only [step.updated, step.emitted]
    rw [recordInstalls_same (by simp [State.writeGeneration, step.initial])]
    apply SpecEffect.path
    apply SpecEffect.within (by rw [step.initial]; rfl)
    change Record.WithinEpoch H state.writeKeys? state.writeKeys? _
    rw [step.idle.1]
    apply Record.WithinEpoch.trans _ (Record.encodePlaintextHandshake_epochs step.framed)
    rcases step.compatibility with empty | sent
    · rw [empty]; exact .refl _
    · exact .plain (.of_ccs sent)
  · exact acceptServerHello_epochs hi hello

private theorem processProtectedRecord_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire)) :
    SpecEffect H state next wire (recordInstalls state next) := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨readKeys, hrk, h⟩ := except_bind_ok_inv h
  obtain ⟨opened, _, h⟩ := except_bind_ok_inv h
  obtain ⟨nextReadKeys, plaintext⟩ := opened
  refine SpecEffect.buffer (b := { state with readKeys? := some nextReadKeys }) ?_ rfl rfl rfl
  split at h
  · split at h
    · cases h
      exact SpecEffect.noInstall rfl rfl rfl
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := if_throw_ok h
        cases h
        exact SpecEffect.noInstall rfl rfl rfl
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
        obtain ⟨stateH, wireH⟩ := pair
        cases h
        have hw := processHandshakeBuffer_epochs hi hpb
        exact SpecEffect.of_eq hw rfl rfl
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
        obtain ⟨stateA, wireA⟩ := pair
        cases h
        have hw := processAlert_epochs (H := H) hpa
        exact hw
      · cases h
  · split at h
    · obtain ⟨_, h⟩ := if_throw_ok h
      obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
      obtain ⟨stateH, wireH⟩ := pair
      cases h
      have hw := processHandshakeBuffer_epochs hi hpb
      exact SpecEffect.of_eq hw rfl rfl
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
      obtain ⟨stateA, wireA⟩ := pair
      cases h
      have hw := processAlert_epochs (H := H) hpa
      exact hw
    · cases h

private theorem processRecord_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire)) :
    WritePath H state next wire (recordInstalls state next) := by
  unfold processRecord at h
  simp only [pure_bind] at h
  split at h <;> split at h <;>
    first
      | (obtain ⟨_, h⟩ := unless_ok h
         cases h
         apply SpecEffect.path
         exact SpecEffect.noInstall rfl rfl rfl)
      | (obtain ⟨⟨stateP, _⟩, hfp, h⟩ := except_bind_ok_inv h
         cases h
         have hw := feedPlaintextHandshake_epochs hi hfp
         exact hw)
      | (obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
         obtain ⟨stateA, wireA⟩ := pair
         cases h
         exact (processAlert_epochs hpa).path)
      | exact (processProtectedRecord_epochs hi h).path
      | cases h

private theorem processRecords_epochs {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {records : List Record.RawRecord} :
    ∀ {state : State} {plaintext wireBytes : ByteArray} {out : Output},
      processRecords state records plaintext wireBytes = .ok out →
      ∃ wire, out.wireBytes = wireBytes ++ wire ∧
        WritePath H state out.state wire (replayRecords (fun s _ t => recordInstalls s t) state records) := by
  induction records with
  | nil =>
      intro state plaintext wireBytes out h
      unfold processRecords at h
      cases h
      exact ⟨.empty, ByteArray.append_empty.symm, (SpecEffect.within rfl (.refl _)).path⟩
  | cons record rest ih =>
      intro state plaintext wireBytes out h
      unfold processRecords at h
      split at h
      · rename_i closed
        cases h
        rw [replayRecords, ite_eq_left closed]
        exact ⟨.empty, ByteArray.append_empty.symm, (SpecEffect.within rfl (.refl _)).path⟩
      · rename_i available
        split at h
        · cases h
        · rename_i stateN cleartext outbound hpr
          have h1 := processRecord_epochs hi hpr
          obtain ⟨restWire, heq, h2⟩ := ih h
          rw [replayRecords, ite_eq_right available, hpr]
          exact ⟨outbound ++ restWire, heq.trans ByteArray.append_assoc,
            h1.trans h2 (processRecord_wellFormed hpr)⟩

private theorem feedWithFailure_path {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {initial : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure initial chunk = .ok out) :
    WritePath H initial out.state out.wireBytes (feedInstalls initial chunk) := by
  unfold feedWithFailure at h
  split at h
  case isTrue => cases h
  unfold feedInstalls replayFeed
  split at h
  · rename_i closed
    cases h
    rw [ite_eq_left closed]
    exact (SpecEffect.within rfl (.refl _)).path
  · rename_i available
    split at h
    rename_i decoder records trailing decoded
    rw [ite_eq_right available, decoded]
    split at h
    · cases h
    · rename_i result hp
      have same : result = out := by
        split at h
        · exact Except.ok.inj h
        · split at h
          · exact Except.ok.inj h
          · cases h
      subst result
      obtain ⟨wire, heq, hw⟩ := processRecords_epochs hi hp
      rw [heq, ByteArray.empty_append]
      exact ⟨hw.traced, fun hinv => (hw.spec hinv).of_eq rfl rfl⟩

theorem feedWithFailure_epochs {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {initial : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure initial chunk = .ok out) (hinv : initial.WellFormed) :
    SpecEffect H initial out.state out.wireBytes (feedInstalls initial chunk) :=
  (feedWithFailure_path hi h).spec hinv

private theorem feed_path {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {state : State}
    {chunk : ByteArray} {out : Output} (h : feed state chunk = .ok out) :
    WritePath H state out.state out.wireBytes (feedInstalls state chunk) := by
  unfold feed at h
  split at h
  · rename_i output hfeed
    cases h
    exact feedWithFailure_path hi hfeed
  · cases h

theorem feed_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state : State} {chunk : ByteArray} {out : Output} (h : feed state chunk = .ok out)
    (hinv : state.WellFormed) :
    SpecEffect H state out.state out.wireBytes (feedInstalls state chunk) :=
  (feed_path hi h).spec hinv

private theorem step_path {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {state : State} {op : Op}
    {out : Output} (h : step state op = .ok out) :
    Ending (fun last => WritePath H state last out.wireBytes (stepInstalls state op)) out.state := by
  cases op with
  | feed _ => exact Ending.keep (feed_path hi h)
  | send _ => exact Ending.keep ((sealApplication_epochs h).path)
  | close => exact Ending.keep ((closeNotify_epochs h).path)
  | fatalAlert _ =>
    obtain ⟨last, hs, eq⟩ := sealFatalAlert_epochs (H := H) h
    exact ⟨last, hs.path, eq⟩
  | requestKeyUpdate peer =>
    change requestKeyUpdate state peer = .ok out at h
    simp only [stepInstalls, replayStep, proactiveInstalls, h]
    exact Ending.keep ((sendKeyUpdateResponse_epochs hi (requestKeyUpdate_ok h).2.2.2.1).path)

theorem step_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state : State} {op : Op} {out : Output} (h : step state op = .ok out)
    (hinv : state.WellFormed) :
    Ending (fun last => SpecEffect H state last out.wireBytes (stepInstalls state op)) out.state :=
  by
    obtain ⟨last, path, eq⟩ := step_path hi h
    exact ⟨last, path.spec hinv, eq⟩

private theorem run_path {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {ops : List Op} :
    ∀ {state : State} {out : Output}, run state ops = .ok out →
      Ending (fun last => WritePath H state last out.wireBytes (runInstalls state ops)) out.state := by
  induction ops with
  | nil =>
      intro state out h
      unfold run at h; cases h
      exact Ending.keep ((SpecEffect.within rfl (.refl _)).path)
  | cons op rest ih =>
      intro state out h
      unfold run at h
      split at h
      · cases h
      · rename_i out1 hstep
        split at h
        · cases h
        · rename_i final hrun
          rw [runInstalls, replayRun, hstep]
          obtain ⟨mid, first, hend⟩ := step_path hi hstep
          rcases hend with same | terminal
          · obtain ⟨last, tail, finalEq⟩ := ih hrun
            cases h
            subst mid
            exact ⟨last, first.trans tail (step_wellFormed hstep), finalEq⟩
          · rw [terminal] at hrun
            obtain ⟨rfl, rfl⟩ := run_after_terminate hrun
            cases h
            refine ⟨mid, ?_, .inr rfl⟩
            simpa [stepInstalls, replayRun] using first

/-- Every installation is a strictly later node of the key schedule. -/
theorem run_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {ops : List Op} {state : State} {out : Output} (h : run state ops = .ok out)
    (hinv : state.WellFormed) :
    Ending (fun last => SpecEffect H state last out.wireBytes (runInstalls state ops)) out.state :=
  by
    obtain ⟨last, path, eq⟩ := run_path hi h
    exact ⟨last, path.spec hinv, eq⟩

/-- Freshness is tested on the actual epoch keys, including any active
source epoch and every installation inside a coalesced feed. -/
theorem run_nonce_nodup {ops : List Op} {state : State} {out : Output}
    (h : run state ops = .ok out) :
    ∃ keyNonces,
      Record.AeadWriteRun state.writeKeys? out.state.writeKeys?
        ((runWriteEpochs state ops).map Record.TrafficKeys.key) keyNonces out.wireBytes ∧
      (((runWriteEpochs state ops).map Record.TrafficKeys.key).Nodup → keyNonces.Nodup) :=
by
  obtain ⟨last, path, eq⟩ := (run_path (H := fun suite => haclFor suite.hash)
    (fun suite => haclFor_implements suite.hash) h)
  obtain ⟨nonces, trace, unique⟩ := path.traced.nonce_nodup
  rcases eq with same | terminal
  · rw [same]; exact ⟨_, trace, unique⟩
  · rw [terminal]; exact ⟨_, trace.eraseLast, unique⟩

theorem feed_nonce_nodup {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) :
    ∃ keyNonces,
      Record.AeadWriteRun state.writeKeys? out.state.writeKeys?
        ((feedWriteEpochs state chunk).map Record.TrafficKeys.key) keyNonces out.wireBytes ∧
      (((feedWriteEpochs state chunk).map Record.TrafficKeys.key).Nodup → keyNonces.Nodup) :=
  (feed_path (H := fun suite => haclFor suite.hash)
    (fun suite => haclFor_implements suite.hash) h).traced.nonce_nodup

/-- A client that has not yet accepted the ServerHello is in no epoch at all. -/
private theorem writeEpoch_start {H : CipherSuite → Spec.Hkdf} {state : State}
    (hinv : state.WellFormed) (hph : state.phase = .waitingServerHello) :
    state.WriteEpoch H none :=
  ⟨by rw [hinv.noWriteKeys hph]; exact Record.EpochOf.idle, fun e he => by cases he⟩

/-- **A client's finite AEAD nonce trace, refined by the key schedule.** For any
run of a client that has not yet accepted the ServerHello — in particular a
client from `start` — the traffic-secret tags form a strictly increasing RFC
8446 §7.1 / §7.2 schedule, while a parallel executable trace records the
concrete AEAD key used with every nonce. The traces have the same nonce sequence,
and the actual `(key, nonce)` pairs are duplicate-free under the explicit
finite-run condition that the keys in `runWriteEpochs` are distinct. -/
theorem run_nonce_trace_spec {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {ops : List Op} {state : State}
    {out : Output} (hinv : state.WellFormed)
    (hph : state.phase = .waitingServerHello) (h : run state ops = .ok out) :
    let epochs := runWriteEpochs state ops
    ∃ taggedNonces keyNonces,
      Record.EpochsFrom H none (epochs.map Record.TrafficKeys.secret) ∧
      (∀ k ∈ epochs, k.ProtectsWith (H k.suite) k.secret) ∧
      Record.WriteRun state.writeKeys? out.state.writeKeys?
        (epochs.map Record.TrafficKeys.secret) taggedNonces out.wireBytes ∧
      Record.AeadWriteRun state.writeKeys? out.state.writeKeys?
        (epochs.map Record.TrafficKeys.key) keyNonces out.wireBytes ∧
      keyNonces.map Prod.snd = taggedNonces.map Prod.snd ∧
      ((epochs.map Record.TrafficKeys.key).Nodup → keyNonces.Nodup) := by
  obtain ⟨last, effect, eq⟩ := run_epochs hi h hinv
  obtain ⟨_, ho', hx⟩ := effect.refines none (writeEpoch_start hinv hph)
  obtain ⟨_, _, epochs, keys, secrets, trace, same, unique⟩ :=
    hx.finite_nonce_trace ho'.1 ho'.valid (by simp [hinv.noWriteKeys hph])
  rcases eq with live | terminal
  · rw [live]; exact ⟨_, _, epochs, keys, secrets, trace, same, unique⟩
  · rw [terminal]; exact ⟨_, _, epochs, keys, secrets.eraseLast, trace.eraseLast, same, unique⟩

/-- `run_nonce_trace_spec` for a single `feed`. -/
theorem feed_nonce_trace_spec {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state : State} {chunk : ByteArray}
    {out : Output} (hinv : state.WellFormed)
    (hph : state.phase = .waitingServerHello) (h : feed state chunk = .ok out) :
    let epochs := feedWriteEpochs state chunk
    ∃ taggedNonces keyNonces,
      Record.EpochsFrom H none (epochs.map Record.TrafficKeys.secret) ∧
      (∀ k ∈ epochs, k.ProtectsWith (H k.suite) k.secret) ∧
      Record.WriteRun state.writeKeys? out.state.writeKeys?
        (epochs.map Record.TrafficKeys.secret) taggedNonces out.wireBytes ∧
      Record.AeadWriteRun state.writeKeys? out.state.writeKeys?
        (epochs.map Record.TrafficKeys.key) keyNonces out.wireBytes ∧
      keyNonces.map Prod.snd = taggedNonces.map Prod.snd ∧
      ((epochs.map Record.TrafficKeys.key).Nodup → keyNonces.Nodup) := by
  obtain ⟨o', ho', hx⟩ := (feed_epochs hi h hinv).refines none (writeEpoch_start hinv hph)
  exact hx.finite_nonce_trace ho'.1 ho'.valid (by simp [hinv.noWriteKeys hph])

/-- The trace covers `run`'s output. The plaintext ClientHello was already
returned by `start` as `started.wireBytes`. -/
theorem start_run_nonce_trace_spec {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {config : Config} {ops : List Op}
    {started out : Output} (hstart : start config = .ok started)
    (h : run started.state ops = .ok out) :
    let epochs := runWriteEpochs started.state ops
    ∃ taggedNonces keyNonces,
      Record.EpochsFrom H none (epochs.map Record.TrafficKeys.secret) ∧
      (∀ k ∈ epochs, k.ProtectsWith (H k.suite) k.secret) ∧
      Record.WriteRun started.state.writeKeys? out.state.writeKeys?
        (epochs.map Record.TrafficKeys.secret) taggedNonces out.wireBytes ∧
      Record.AeadWriteRun started.state.writeKeys? out.state.writeKeys?
        (epochs.map Record.TrafficKeys.key) keyNonces out.wireBytes ∧
      keyNonces.map Prod.snd = taggedNonces.map Prod.snd ∧
      ((epochs.map Record.TrafficKeys.key).Nodup → keyNonces.Nodup) :=
  run_nonce_trace_spec hi (start_wellFormed hstart) (start_phase hstart) h

/-! ## Threading the key-schedule linkage out to `feed`

`processHandshakeBuffer_keySchedule` links the *whole encrypted server flight* to
the RFC 8446 §7.1 application epochs, but `processHandshakeBuffer` is an internal
function. `feed_keySchedule` below states the same guarantee at the API boundary
a caller actually uses, by threading the link out through `processRecords`,
`processRecord` and `processProtectedRecord` — the transport plumbing, which
moves bytes and touches no key state.

One thing genuinely changes on the way out. A single `feed` may carry the server
Finished *and* a post-handshake KeyUpdate, in separate records; by the time the
feed returns, the epochs installed at establishment may already have been rolled
forward under `"traffic upd"`. The statement therefore concludes that the final
epochs are `Spec.trafficIter H (…) n` — the §7.1 application secrets after `n`
§7.2 updates, with `n = 0` exactly when no KeyUpdate followed in the same
chunk — and keeps the §7.3 key/IV content via `TrafficKeys.ProtectsWith`, which
is `DerivedFrom` minus the "sequence number is zero" clause that protecting a
record legitimately breaks. -/

/-- The read and write epochs both moved forward within the schedule: records
protected or opened, and possibly some §7.2 KeyUpdates. -/
def RolledEpochs (H : CipherSuite → Spec.Hkdf) (before after : State) : Prop :=
  Record.Rolled H before.readKeys? after.readKeys? ∧
    Record.Rolled H before.writeKeys? after.writeKeys?

theorem RolledEpochs.refl {H : CipherSuite → Spec.Hkdf} (s : State) : RolledEpochs H s s :=
  ⟨Record.Rolled.refl _, Record.Rolled.refl _⟩

theorem RolledEpochs.trans {H : CipherSuite → Spec.Hkdf} {a b c : State}
    (h1 : RolledEpochs H a b) (h2 : RolledEpochs H b c) : RolledEpochs H a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem RolledEpochs.of_eq {H : CipherSuite → Spec.Hkdf} {a b : State}
    (hr : b.readKeys? = a.readKeys?) (hw : b.writeKeys? = a.writeKeys?) :
    RolledEpochs H a b :=
  ⟨Record.Rolled.of_eq hr, Record.Rolled.of_eq hw⟩

private theorem emitCloseNotify_rolled {H : CipherSuite → Spec.Hkdf} {state next : State}
    {wire : ByteArray} (h : emitCloseNotify state = .ok (next, wire)) :
    RolledEpochs H state next := by
  unfold emitCloseNotify at h
  split at h
  · cases h; exact RolledEpochs.refl _
  · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨sealedKeys, wireBytes⟩ := sealed
    cases h
    refine ⟨Record.Rolled.refl _, ?_⟩
    show Record.Rolled H state.writeKeys? (some sealedKeys)
    rw [requireWriteKeys_ok hk]
    exact Record.Rolled.of_seal (liftRecord_ok hs)

private theorem processAlert_rolled {H : CipherSuite → Spec.Hkdf} {state next : State}
    {fragment : ByteArray} {duringHandshake : Bool} {wire : ByteArray}
    (h : processAlert state fragment duringHandshake = .ok (next, wire)) :
    RolledEpochs H state next := by
  unfold processAlert at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  split at h
  · split at h
    · cases h
    · cases h
      exact RolledEpochs.of_eq rfl rfl
  · split at h
    · split at h
      case isTrue => cases h
      cases h
      exact RolledEpochs.refl _
    · cases h

private theorem sendKeyUpdateResponse_rolled {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {wire : ByteArray}
    (h : sendKeyUpdateResponse state = .ok (next, wire)) :
    RolledEpochs H state next := by
  have hread := sendKeyUpdateResponse_readKeys h
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨advancedKeys, wireBytes⟩ := sealed
    obtain ⟨updatedKeys, hu, h⟩ := except_bind_ok_inv h
    cases h
    refine ⟨Record.Rolled.of_eq hread, ?_⟩
    show Record.Rolled H state.writeKeys? (some updatedKeys)
    rw [requireWriteKeys_ok hk]
    exact (Record.Rolled.of_seal (liftRecord_ok hs)).trans
      (Record.Rolled.of_update hi (liftRecord_ok hu))
  · cases h
    exact RolledEpochs.refl _

private theorem acceptKeyUpdate_rolled {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    RolledEpochs H state next := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨readKeys, hrk, h⟩ := except_bind_ok_inv h
  obtain ⟨updatedReadKeys, hu, h⟩ := except_bind_ok_inv h
  have hstep : RolledEpochs H state
      { state with readKeys? := some updatedReadKeys, peerKeyUpdatePending := false, consecutiveKeyUpdates := state.consecutiveKeyUpdates + 1 } := by
    refine ⟨?_, Record.Rolled.refl _⟩
    show Record.Rolled H state.readKeys? (some updatedReadKeys)
    rw [requireReadKeys_ok hrk]
    exact Record.Rolled.of_update hi (liftRecord_ok hu)
  split at h
  · cases h; exact hstep
  · simp only [] at h
    split at h
    · cases h; exact hstep
    · exact hstep.trans (sendKeyUpdateResponse_rolled hi h)

/-- In `connected` the only post-handshake messages the engine accepts are
NewSessionTicket, which touches no key state, and KeyUpdate, which rolls the
epochs forward. -/
private theorem processHandshakeBuffer_rolled {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {wire : ByteArray}
    (h : processHandshakeBuffer state = .ok (next, wire))
    (hc : state.phase = .connected) : RolledEpochs H state next := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact RolledEpochs.refl _
  · rename_i message rest htake
    have hsize : rest.size < state.handshakeBuffer.front.size := takeHandshake?_size htake
    simp only [pure_bind] at h
    split at h
    · cases h
    · cases h
    · rename_i hph
      have hph' : state.phase = Phase.waitingEncryptedExtensions := hph
      rw [hc] at hph'; cases hph'
    · rename_i hph
      have hph' : state.phase = Phase.waitingCertificate := hph
      rw [hc] at hph'; cases hph'
    · rename_i hph
      have hph' : state.phase = Phase.waitingCertificateVerify := hph
      rw [hc] at hph'; cases hph'
    · rename_i hph
      have hph' : state.phase = Phase.waitingServerFinished := hph
      rw [hc] at hph'; cases hph'
    · split at h
      · obtain ⟨ticket, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_rolled hi h hc
        exact hw
      · split at h
        · obtain ⟨_, h⟩ := unless_ok h
          split at h
          · cases h
          · rename_i stateK wireK hacc
            split at h
            · cases h
            · rename_i stateF moreWire hnext
              have hbuf : stateK.handshakeBuffer.front.size <
                  state.handshakeBuffer.front.size := by
                rw [acceptKeyUpdate_buffered hacc]; exact hsize
              have hck : stateK.phase = Phase.connected := by
                rw [acceptKeyUpdate_phase hacc]; exact hc
              have h1 := acceptKeyUpdate_rolled hi hacc
              have h2 := processHandshakeBuffer_rolled hi hnext hck
              cases h
              exact h1.trans h2
        · cases h
  termination_by state.handshakeBuffer.front.size
  decreasing_by
    all_goals first
      | exact hsize
      | exact hbuf

private theorem processProtectedRecord_rolled {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire))
    (hc : state.phase = .connected) : RolledEpochs H state next := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨readKeys, hrk, h⟩ := except_bind_ok_inv h
  obtain ⟨opened, hop, h⟩ := except_bind_ok_inv h
  obtain ⟨nextReadKeys, plaintext⟩ := opened
  have hstep : RolledEpochs H state
      { state with readKeys? := some nextReadKeys } := by
    refine ⟨?_, Record.Rolled.refl _⟩
    show Record.Rolled H state.readKeys? (some nextReadKeys)
    rw [requireReadKeys_ok hrk]
    exact Record.Rolled.of_open (liftRecord_ok hop)
  refine hstep.trans ?_
  split at h
  · split at h
    · cases h
      exact RolledEpochs.refl _
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := if_throw_ok h
        cases h
        exact RolledEpochs.refl _
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
        obtain ⟨stateH, wireH⟩ := pair
        cases h
        have hw := processHandshakeBuffer_rolled hi hpb hc
        exact hw
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
        obtain ⟨stateA, wireA⟩ := pair
        cases h
        have hw := processAlert_rolled (H := H) hpa
        exact hw
      · cases h
  · rename_i hph
    have hph' : ((({ state with readKeys? := some nextReadKeys } : State).phase
        == Phase.connected)) = false := Bool.eq_false_iff.mpr hph
    have : (state.phase == Phase.connected) = false := hph'
    rw [hc] at this
    exact absurd this (by decide)

private theorem processRecord_rolled {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (hc : state.phase = .connected) : RolledEpochs H state next := by
  unfold processRecord at h
  simp only [hc] at h
  split at h
  · exact processProtectedRecord_rolled hi h hc
  · cases h

theorem completeServerHandshake_resumed {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : completeServerHandshake state message = .ok (next, wire)) :
    next.resumed = state.resumed := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, _, h⟩ := except_bind_ok_inv h
  split at h
  case isFalse => cases h
  obtain ⟨handshake, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientHandshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨authentication, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨handshakeWriteKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨sealed, _, h⟩ := except_bind_ok_inv h
  obtain ⟨advancedKeys, finishedWire⟩ := sealed
  split at h
  · cases h; rfl
  · obtain ⟨compatibilityWire, _, h⟩ := except_bind_ok_inv h
    cases h
    rfl

private theorem completeServerHandshake_phase {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : completeServerHandshake state message = .ok (next, wire)) :
    next.phase = .connected := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, _, h⟩ := except_bind_ok_inv h
  split at h
  case isFalse => cases h
  obtain ⟨handshake, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientHandshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨authentication, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨handshakeWriteKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨sealed, _, h⟩ := except_bind_ok_inv h
  obtain ⟨advancedKeys, finishedWire⟩ := sealed
  split at h
  · cases h; rfl
  · obtain ⟨compatibilityWire, _, h⟩ := except_bind_ok_inv h
    cases h
    rfl

private theorem emitCloseNotify_handshakeSecret {state next : State} {wire : ByteArray}
    (h : emitCloseNotify state = .ok (next, wire)) :
    next.handshakeSecret? = state.handshakeSecret? ∧ next.phase = state.phase := by
  unfold emitCloseNotify at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨sealedKeys, wireBytes⟩ := sealed
    cases h
    exact ⟨rfl, rfl⟩

private theorem processAlert_handshakeSecret {state next : State}
    {fragment : ByteArray} {duringHandshake : Bool} {wire : ByteArray}
    (h : processAlert state fragment duringHandshake = .ok (next, wire)) :
    next.handshakeSecret? = state.handshakeSecret? := by
  unfold processAlert at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  split at h
  · split at h
    · cases h
    · cases h
      rfl
  · split at h
    · split at h
      case isTrue => cases h
      cases h
      rfl
    · cases h

/-- No transition ever returns to a plaintext ServerHello phase: the phase only moves
forward. -/
private theorem processHandshakeBuffer_phase_ne {state next : State}
    {wire : ByteArray} (h : processHandshakeBuffer state = .ok (next, wire))
    (hph : state.phase.awaitingHello = false) :
    next.phase.awaitingHello = false := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact hph
  · rename_i message rest htake
    have hsize : rest.size < state.handshakeBuffer.front.size := takeHandshake?_size htake
    simp only [pure_bind] at h
    split at h
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      obtain ⟨alpn, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, h⟩ := unless_ok h
        exact processHandshakeBuffer_phase_ne h (by
          cases state.resumed <;> simp [appendTranscript, postExtensionsPhase, Phase.awaitingHello])
      · exact processHandshakeBuffer_phase_ne h (by
          cases state.resumed <;> simp [appendTranscript, postExtensionsPhase, Phase.awaitingHello])
    · split at h
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        exact processHandshakeBuffer_phase_ne h (by rfl)
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        exact processHandshakeBuffer_phase_ne h (by rfl)
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := unless_ok h
        exact processHandshakeBuffer_phase_ne h (by rfl)
      · cases h
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      rw [completeServerHandshake_phase h]
      rfl
    · rename_i hph'
      have hc : state.phase = Phase.connected := hph'
      split at h
      · obtain ⟨ticket, _, h⟩ := except_bind_ok_inv h
        exact processHandshakeBuffer_phase_ne h hph
      · split at h
        · obtain ⟨_, h⟩ := unless_ok h
          split at h
          · cases h
          · rename_i stateK wireK hacc
            split at h
            · cases h
            · rename_i stateF moreWire hnext
              have hbuf : stateK.handshakeBuffer.front.size <
                  state.handshakeBuffer.front.size := by
                rw [acceptKeyUpdate_buffered hacc]; exact hsize
              have hck : stateK.phase.awaitingHello = false := by
                rw [acceptKeyUpdate_phase hacc, hc]; rfl
              have h2 := processHandshakeBuffer_phase_ne hnext hck
              cases h
              exact h2
        · cases h
  termination_by state.handshakeBuffer.front.size
  decreasing_by
    all_goals first
      | exact hsize
      | exact hbuf

private theorem processProtectedRecord_phase_ne {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire))
    (hph : state.phase.awaitingHello = false) :
    next.phase.awaitingHello = false := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨readKeys, hrk, h⟩ := except_bind_ok_inv h
  obtain ⟨opened, hop, h⟩ := except_bind_ok_inv h
  obtain ⟨nextReadKeys, plaintext⟩ := opened
  split at h
  · split at h
    · cases h
      exact hph
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := if_throw_ok h
        cases h
        exact hph
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
        obtain ⟨stateH, wireH⟩ := pair
        cases h
        exact processHandshakeBuffer_phase_ne hpb hph
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
        obtain ⟨stateA, wireA⟩ := pair
        cases h
        rw [processAlert_phase hpa]
        exact hph
      · cases h
  · split at h
    · obtain ⟨_, h⟩ := if_throw_ok h
      obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
      obtain ⟨stateH, wireH⟩ := pair
      cases h
      exact processHandshakeBuffer_phase_ne hpb hph
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
      obtain ⟨stateA, wireA⟩ := pair
      cases h
      rw [processAlert_phase hpa]
      exact hph
    · cases h

private theorem processRecord_phase_ne {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (hph : state.phase.awaitingHello = false) :
    next.phase.awaitingHello = false := by
  unfold processRecord at h
  simp only [pure_bind] at h
  split at h <;>
    first
      | (rename_i hph'
         rw [hph'] at hph; exact absurd hph (by decide))
      | (split at h <;>
          first
            | (obtain ⟨_, h⟩ := unless_ok h
               cases h
               exact hph)
            | (obtain ⟨_, h⟩ := unless_ok h
               obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
               obtain ⟨stateA, wireA⟩ := pair
               cases h
               rw [processAlert_phase hpa]
               exact hph)
            | exact processProtectedRecord_phase_ne h hph
            | cases h)


/-- The conclusion the key-schedule link carries out to `feed`: the connection is
established, and its epochs are the RFC 8446 §7.1 application secrets over a
definite transcript, rolled forward by however many §7.2 KeyUpdates arrived in
the same chunk. -/
def EstablishedEpochs (H : CipherSuite → Spec.Hkdf) (before after : State) : Prop :=
  after.phase = .connected ∧
  ∃ transcript : ByteArray, ∀ inp : Spec.Inputs,
    inp.hash .empty = before.suite.hash.digest ByteArray.empty →
    inp.hash .serverFinished = before.suite.hash.digest transcript →
    before.handshakeSecret? = some (Spec.secret (H before.suite) inp .handshake) →
    (∃ (wk : Record.TrafficKeys) (n : Nat), after.writeKeys? = some wk ∧
      wk.suite = before.suite ∧
      wk.ProtectsWith (H before.suite)
        (Spec.trafficIter (H before.suite) (Spec.derived (H before.suite) inp .cApTraffic) n)) ∧
    (∃ (rk : Record.TrafficKeys) (n : Nat), after.readKeys? = some rk ∧
      rk.suite = before.suite ∧
      rk.ProtectsWith (H before.suite)
        (Spec.trafficIter (H before.suite) (Spec.derived (H before.suite) inp .sApTraffic) n))

private theorem rolled_epoch {H : CipherSuite → Spec.Hkdf} {suite : CipherSuite}
    {before after : Option Record.TrafficKeys} (hr : Record.Rolled H before after)
    {k : Record.TrafficKeys} {s : ByteArray} {n : Nat} (hk : before = some k)
    (hsuite : k.suite = suite)
    (hp : k.ProtectsWith (H suite) (Spec.trafficIter (H suite) s n)) :
    ∃ (k' : Record.TrafficKeys) (m : Nat), after = some k' ∧ k'.suite = suite ∧
      k'.ProtectsWith (H suite) (Spec.trafficIter (H suite) s m) := by
  obtain ⟨k', m, hk', hsuite', hp'⟩ := hr.apply hk (by simpa only [hsuite] using hp)
  exact ⟨k', n + m, hk', hsuite'.trans hsuite, by
    rw [← Record.trafficIter_add]
    simpa only [hsuite] using hp'⟩

/-- An established link survives whatever the rest of the same feed does to the
epochs: records protected or opened, and KeyUpdates, only roll them forward. -/
private theorem EstablishedEpochs.roll {H : CipherSuite → Spec.Hkdf} {a b c : State}
    (h : EstablishedEpochs H a b) (hr : RolledEpochs H b c)
    (hc : c.phase = .connected) : EstablishedEpochs H a c := by
  obtain ⟨-, transcript, ht⟩ := h
  refine ⟨hc, transcript, fun inp h1 h2 h3 => ?_⟩
  obtain ⟨⟨wk, n, hwk, hsw, hpw⟩, ⟨rk, m, hrk, hsr, hpr⟩⟩ := ht inp h1 h2 h3
  exact ⟨rolled_epoch hr.2 hwk hsw hpw, rolled_epoch hr.1 hrk hsr hpr⟩

/-- **The client's whole encrypted server flight, with the phase it lands in.**
`processHandshakeBuffer_keySchedule` with the extra fact that the second case is
exactly the transition into `connected` — which is what lets the link be carried
past the records that follow in the same feed. -/
private theorem emitCloseNotify_suite {state next : State} {wire : ByteArray}
    (h : emitCloseNotify state = .ok (next, wire)) :
    next.suite = state.suite ∧ next.phase = state.phase := by
  unfold emitCloseNotify at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨sealedKeys, wireBytes⟩ := sealed
    cases h
    exact ⟨rfl, rfl⟩

private theorem processAlert_suite {state next : State}
    {fragment : ByteArray} {duringHandshake : Bool} {wire : ByteArray}
    (h : processAlert state fragment duringHandshake = .ok (next, wire)) :
    next.suite = state.suite := by
  unfold processAlert at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  split at h
  · split at h
    · cases h
    · cases h
      rfl
  · split at h
    · split at h
      case isTrue => cases h
      cases h
      rfl
    · cases h

/-- No transition ever returns to a plaintext ServerHello phase: the phase only moves
forward. -/
private theorem processHandshakeBuffer_established {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {wire : ByteArray}
    (h : processHandshakeBuffer state = .ok (next, wire)) :
    (next.handshakeSecret? = state.handshakeSecret? ∧ next.suite = state.suite) ∨ EstablishedEpochs H state next := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact Or.inl ⟨rfl, rfl⟩
  · rename_i message rest htake
    have hsize : rest.size < state.handshakeBuffer.front.size := takeHandshake?_size htake
    simp only [pure_bind] at h
    split at h
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      obtain ⟨alpn, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, h⟩ := unless_ok h
        have hw := processHandshakeBuffer_established hi h
        exact hw
      · have hw := processHandshakeBuffer_established hi h
        exact hw
    · split at h
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_established hi h
        exact hw
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_established hi h
        exact hw
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := unless_ok h
        have hw := processHandshakeBuffer_established hi h
        exact hw
      · cases h
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      refine Or.inr ⟨completeServerHandshake_phase h,
        state.transcript ++ message.encoded, fun inp h1 h2 h3 => ?_⟩
      obtain ⟨⟨wk, hwk, hsw, hdw⟩, ⟨rk, hrk, hsr, hdr⟩⟩ :=
        completeServerHandshake_keySchedule (hi _) inp h1 h2 h3 h
      exact ⟨⟨wk, 0, hwk, hsw, hdw.protectsWith⟩, ⟨rk, 0, hrk, hsr, hdr.protectsWith⟩⟩
    · split at h
      · obtain ⟨ticket, _, h⟩ := except_bind_ok_inv h
        have hw := processHandshakeBuffer_established hi h
        exact hw
      · split at h
        · obtain ⟨_, h⟩ := unless_ok h
          split at h
          · cases h
          · rename_i stateK wireK hacc
            split at h
            · cases h
            · rename_i stateF moreWire hnext
              cases h
              have hbuf : stateK.handshakeBuffer.front.size <
                  state.handshakeBuffer.front.size := by
                rw [acceptKeyUpdate_buffered hacc]; exact hsize
              have hk := acceptKeyUpdate_handshakeSecret hacc
              have hsuite := acceptKeyUpdate_suite hacc
              rcases processHandshakeBuffer_established hi hnext with hl | ⟨hcon, t, ht⟩
              · exact Or.inl ⟨hl.1.trans hk, hl.2.trans hsuite⟩
              · exact Or.inr ⟨hcon, t, fun inp h1 h2 h3 => by
                  simpa only [hsuite] using ht inp
                    (by simpa only [hsuite] using h1) (by simpa only [hsuite] using h2)
                    (by simpa only [hsuite, hk] using h3)⟩
        · cases h
  termination_by state.handshakeBuffer.front.size
  decreasing_by
    all_goals first
      | exact hsize
      | exact hbuf

private theorem processProtectedRecord_established {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire)) :
    (next.handshakeSecret? = state.handshakeSecret? ∧ next.suite = state.suite) ∨ EstablishedEpochs H state next := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨readKeys, hrk, h⟩ := except_bind_ok_inv h
  obtain ⟨opened, hop, h⟩ := except_bind_ok_inv h
  obtain ⟨nextReadKeys, plaintext⟩ := opened
  split at h
  · split at h
    · cases h
      exact Or.inl ⟨rfl, rfl⟩
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := if_throw_ok h
        cases h
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
        obtain ⟨stateH, wireH⟩ := pair
        cases h
        have hw := processHandshakeBuffer_established hi hpb
        exact hw
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
        obtain ⟨stateA, wireA⟩ := pair
        cases h
        have hw := processAlert_handshakeSecret hpa
        exact Or.inl ⟨hw, (processAlert_suite hpa : _ = _)⟩
      · cases h
  · split at h
    · obtain ⟨_, h⟩ := if_throw_ok h
      obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
      obtain ⟨stateH, wireH⟩ := pair
      cases h
      have hw := processHandshakeBuffer_established hi hpb
      exact hw
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
      obtain ⟨stateA, wireA⟩ := pair
      cases h
      have hw := processAlert_handshakeSecret hpa
      exact Or.inl ⟨hw, (processAlert_suite hpa : _ = _)⟩
    · cases h

private theorem processRecord_established {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (hph : state.phase.awaitingHello = false) :
    (next.handshakeSecret? = state.handshakeSecret? ∧ next.suite = state.suite) ∨ EstablishedEpochs H state next := by
  unfold processRecord at h
  simp only [pure_bind] at h
  split at h <;>
    first
      | (rename_i hph'
         rw [hph'] at hph; exact absurd hph (by decide))
      | (split at h <;>
          first
            | (obtain ⟨_, h⟩ := unless_ok h
               cases h
               exact Or.inl ⟨rfl, rfl⟩)
            | (obtain ⟨_, h⟩ := unless_ok h
               obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
               obtain ⟨stateA, wireA⟩ := pair
               cases h
               have hw := processAlert_handshakeSecret hpa
               exact Or.inl ⟨hw, (processAlert_suite hpa : _ = _)⟩)
            | exact processProtectedRecord_established hi h
            | cases h)

private theorem processRecords_rolled {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {records : List Record.RawRecord} :
    ∀ {state : State} {plaintext wireBytes : ByteArray} {out : Output},
      processRecords state records plaintext wireBytes = .ok out →
      state.phase = .connected → RolledEpochs H state out.state := by
  induction records with
  | nil =>
      intro state plaintext wireBytes out h hc
      unfold processRecords at h
      cases h
      exact RolledEpochs.refl _
  | cons record rest ih =>
      intro state plaintext wireBytes out h hc
      unfold processRecords at h
      split at h
      · cases h
        exact RolledEpochs.refl _
      · split at h
        · cases h
        · rename_i stateN cleartext outbound hpr
          exact (processRecord_rolled hi hpr hc).trans
            (ih h (processRecord_plaintext hpr (.inl hc)))

private theorem processRecords_established {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {records : List Record.RawRecord} :
    ∀ {state : State} {plaintext wireBytes : ByteArray} {out : Output},
      processRecords state records plaintext wireBytes = .ok out →
      state.phase.awaitingHello = false →
      (out.state.handshakeSecret? = state.handshakeSecret? ∧ out.state.suite = state.suite) ∨
        EstablishedEpochs H state out.state := by
  induction records with
  | nil =>
      intro state plaintext wireBytes out h hph
      unfold processRecords at h
      cases h
      exact Or.inl ⟨rfl, rfl⟩
  | cons record rest ih =>
      intro state plaintext wireBytes out h hph
      unfold processRecords at h
      split at h
      · cases h
        exact Or.inl ⟨rfl, rfl⟩
      · split at h
        · cases h
        · rename_i stateN cleartext outbound hpr
          rcases processRecord_established hi hpr hph with hl | hcon
          · rcases ih h (processRecord_phase_ne hpr hph) with hl' | ⟨hc, t, ht⟩
            · exact Or.inl ⟨hl'.1.trans hl.1, hl'.2.trans hl.2⟩
            · exact Or.inr ⟨hc, t, fun inp h1 h2 h3 => by
                simpa only [hl.2] using ht inp
                  (by simpa only [hl.2] using h1) (by simpa only [hl.2] using h2)
                  (by simpa only [hl.1, hl.2] using h3)⟩
          · refine Or.inr (hcon.roll ?_ ?_)
            · exact processRecords_rolled hi h hcon.1
            · exact processRecords_connected h hcon.1

/-- **`feed` installs the RFC 8446 §7.1 application epochs.** Either the feed did
not complete the handshake — and the handshake secret is untouched — or it did,
and there is a definite transcript (the ClientHello…server Finished sequence the
engine accumulated) such that, for any key-schedule inputs agreeing with the
engine on the empty and ClientHello…server Finished transcript hashes and on the
handshake secret the state carried, the connection is `connected` and its write
and read epochs are `client_application_traffic_secret_0` and
`server_application_traffic_secret_0` — rolled forward by however many §7.2
KeyUpdates arrived in the same chunk, which is none in the usual case.

This is the `feed`-level form of `processHandshakeBuffer_keySchedule`: the
statement carries the relation through transport framing, decryption, and
dispatch, which move bytes without touching key state. As everywhere, the
statement is parametric in the HKDF the HACL\* bindings
implement, so it constrains the derivation structure and assumes nothing about
what the primitive computes.

The hypothesis excludes both plaintext phases. A feed accepting ServerHello
installs the very secret used in this statement. That step is covered by
`acceptServerHello_keySchedule`, even if the same chunk also contains
encrypted records. -/
theorem feed_keySchedule {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {state : State}
    {chunk : ByteArray} {out : Output} (h : feed state chunk = .ok out)
    (hph : state.phase ≠ .waitingServerHello) (hretry : state.phase ≠ .waitingRetryServerHello) :
    out.state.handshakeSecret? = state.handshakeSecret? ∨
      EstablishedEpochs H state out.state := by
  unfold feed at h
  split at h
  · rename_i output hfeed
    cases h
    obtain ⟨_, _, hp⟩ := feedWithFailure_ok hfeed
    have installed : state.phase.awaitingHello = false := by
      cases phase : state.phase <;> first | rfl | exact (hph phase).elim | exact (hretry phase).elim
    have hw := processRecords_established hi hp installed
    exact hw.imp And.left id
  · cases h

end Client
end Tls
