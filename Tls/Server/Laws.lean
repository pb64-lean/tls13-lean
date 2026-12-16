module

public import Tls.Server
public import Tls.Server.SessionLaws
public import Tls.Record.Laws
public import Tls.Signing.Laws
public import TLS13.KeySchedule.Refinement
import all Tls.Server
import all Tls.Handshake
import all Tls.Record
import all Tls.Server.SessionLaws
import all Tls.Record.Laws

set_option backward.do.legacy true

public section

namespace Tls
namespace Server

/-!
Kernel-checked laws about the executable server state machine in `Tls.Server`.

Two results live here.

**Nonce non-reuse.** `Tls.Record.Laws` proves the arithmetic — one epoch, one
sequence number per record, no wrap, an injective nonce — but cannot rule out a
caller sealing twice with a retained copy of a `TrafficKeys`. This module
supplies the missing half for the server: every record the engine protects,
including the whole encrypted handshake flight, is sealed with traffic keys
threaded through its own state. From a well-formed server state,
`run_nonce_nodup` accounts for the entire output wire and proves that its
`(AEAD key, nonce)` trace has no repeats when the concrete epoch keys are
distinct. As on the client, this covers the write direction of one chain of
states. A caller who clones a `State` can start another such chain.
The distinctness condition uses the concrete keys in `runWriteEpochs`.
`run_nonce_trace_spec` also proves that their secrets traverse strictly
increasing RFC 8446 §7.1 / §7.2 derivation histories, and that the key and IV
of each installation are derived from that same secret under §7.3.

**The HelloRetryRequest comparison is a byte comparison.**
`checkRetryClientHello_body_eq` connects the second-ClientHello check the server
actually runs to `Handshake.parseClientHello_body_injective`: comparing the
parsed fields is as strong as comparing the message bodies byte for byte.
-/

private theorem except_bind_ok_inv {α β : Type} {m : Except Error α}
    {f : α → Except Error β} {b : β} (h : (m >>= f) = .ok b) :
    ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem unless_ok {α : Type} {c : Bool} {e : Error}
    {f : PUnit → Except Error α} {b : α}
    (h : (if c = true then (pure PUnit.unit : Except Error PUnit) >>= f
          else (throw e : Except Error PUnit) >>= f) = .ok b) :
    c = true ∧ f PUnit.unit = .ok b := by
  by_cases hc : c = true
  · rw [if_pos hc] at h; exact ⟨hc, h⟩
  · rw [if_neg hc] at h; cases h

private theorem if_throw_ok {α : Type} {c : Bool} {e : Error}
    {f : PUnit → Except Error α} {b : α}
    (h : (if c = true then (throw e : Except Error PUnit) >>= f
          else (pure PUnit.unit : Except Error PUnit) >>= f) = .ok b) :
    c = false ∧ f PUnit.unit = .ok b := by
  by_cases hc : c = true
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h
    exact ⟨Bool.eq_false_iff.mpr hc, h⟩

private theorem liftRecord_ok {α : Type} {r : Except Record.Error α} {v : α}
    (h : liftRecord r = .ok v) : r = .ok v := by
  unfold liftRecord at h
  cases r with
  | error e => simp [Except.mapError] at h
  | ok a => simpa [Except.mapError] using h

private theorem requireWriteKeys_ok {state : State} {keys : Record.TrafficKeys}
    (h : requireWriteKeys state = .ok keys) : state.writeKeys? = some keys := by
  unfold requireWriteKeys at h
  cases hw : state.writeKeys? with
  | none => rw [hw] at h; cases h
  | some k => rw [hw] at h; cases h; rfl

private theorem requireWriteKeys_isSome {state : State}
    {keys : Record.TrafficKeys} (h : requireWriteKeys state = .ok keys) :
    state.writeKeys?.isSome = true := by
  rw [requireWriteKeys_ok h]; rfl

private theorem requireReadKeys_isSome {state : State}
    {keys : Record.TrafficKeys} (h : requireReadKeys state = .ok keys) :
    state.readKeys?.isSome = true := by
  unfold requireReadKeys at h
  split at h
  · rename_i hk; rw [hk]; rfl
  · cases h

private theorem byteArray_eq_of_beq {a b : ByteArray} (h : (a == b) = true) :
    a = b := by
  have h' : (a.data == b.data) = true := h
  have hd : a.data = b.data := eq_of_beq h'
  cases a; cases b; simp_all

/-- The actual retry validator retains the original legacy version even though
that field does not select TLS 1.3 when supported_versions is present. -/
theorem checkRetryClientHello_legacyVersion {first second : Handshake.ClientHello}
    {group : Option Handshake.NamedGroup} {hash : TLS13.KeySchedule.Hash} {cookie : Option ByteArray}
    (checked : checkRetryClientHello first second group hash cookie = .ok ()) :
    second.legacyVersion = first.legacyVersion := by
  unfold checkRetryClientHello at checked
  obtain ⟨version, _⟩ := unless_ok checked
  exact eq_of_beq version

/-- A changed retry legacy version fails before any later retry or binder
checks, without normalizing either original ClientHello. -/
theorem checkRetryClientHello_legacyVersion_changed (first second : Handshake.ClientHello)
    (group : Option Handshake.NamedGroup) (hash : TLS13.KeySchedule.Hash) (cookie : Option ByteArray)
    (changed : second.legacyVersion ≠ first.legacyVersion) :
    checkRetryClientHello first second group hash cookie =
      .error (.invalidRetryClientHello "legacy_version changed") := by
  simp [checkRetryClientHello, changed]
  rfl

private theorem option_eq_of_beq {α : Type} [BEq α] {a b : Option α}
    (sound : ∀ {x y : α}, (x == y) = true → x = y) (h : (a == b) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · cases h
  · cases h
  · exact congrArg some (sound h)

private theorem extension_eq_of_beq {a b : Handshake.Extension} (h : (a == b) = true) :
    a = b := by
  cases a with
  | mk code₁ data₁ =>
    cases b with
    | mk code₂ data₂ =>
      change ((code₁ == code₂) && (data₁ == data₂)) = true at h
      obtain ⟨code, data⟩ := Bool.and_eq_true_iff.mp h
      rw [eq_of_beq code, byteArray_eq_of_beq data]

/-- Both profiles preserve every opaque ALPN identifier in order, including
values that have no UTF-8 representation. -/
theorem checkRetryClientHello_alpn {first second : Handshake.ClientHello}
    {group : Option Handshake.NamedGroup} {hash : TLS13.KeySchedule.Hash} {cookie : Option ByteArray}
    {profile : CompatProfile}
    (checked : checkRetryClientHello first second group hash cookie profile = .ok ()) :
    second.alpnProtocolBytes = first.alpnProtocolBytes := by
  unfold checkRetryClientHello at checked
  simp only [pure_bind] at checked
  iterate 8 obtain ⟨_, checked⟩ := unless_ok checked
  obtain ⟨same, _⟩ := unless_ok checked
  letI : LawfulBEq ByteArray := {
    rfl := fun {a} => show (a.data == a.data) = true from by simp
    eq_of_beq := byteArray_eq_of_beq }
  exact eq_of_beq same

/-- Successful CH2 validation enforces the exact cookie challenge, including
its absence. A cookie-only challenge preserves the entire key_share extension,
including unknown groups and every byte of their public values. -/
theorem checkRetryClientHello_cookie {first second : Handshake.ClientHello}
    {group : Option Handshake.NamedGroup} {hash : TLS13.KeySchedule.Hash} {cookie : Option ByteArray}
    (checked : checkRetryClientHello first second group hash cookie = .ok ()) :
    second.cookie = cookie ∧ (group = none →
      second.extensions.find? (·.extensionType == Handshake.keyShareExtension) =
        first.extensions.find? (·.extensionType == Handshake.keyShareExtension)) := by
  unfold checkRetryClientHello at checked
  simp only [pure_bind] at checked
  repeat' obtain ⟨_, checked⟩ := unless_ok checked
  obtain ⟨_, checked⟩ := if_throw_ok checked
  obtain ⟨_, checked⟩ := if_throw_ok checked
  obtain ⟨cookieMatch, checked⟩ := unless_ok checked
  constructor
  · exact option_eq_of_beq byteArray_eq_of_beq cookieMatch
  · intro absent
    subst group
    dsimp only at checked
    split at checked
    · rename_i same
      exact option_eq_of_beq extension_eq_of_beq same
    · cases checked

/-- An accepted strict retry preserves all other extensions in their exact
wire order, with identical type codes and opaque payloads. This conclusion
does not require equal extension lists or any particular HRR challenge. -/
theorem checkRetryClientHello_permitted_deltas {first second : Handshake.ClientHello}
    {group : Option Handshake.NamedGroup} {hash : TLS13.KeySchedule.Hash} {cookie : Option ByteArray}
    (checked : checkRetryClientHello first second group hash cookie .strict = .ok ()) :
    retryInvariantExtensions second = retryInvariantExtensions first ∧
      ∀ ext ∈ second.extensions, ext.extensionType ∉ [Handshake.keyShareExtension,
        Handshake.cookieExtension, Handshake.preSharedKeyExtension, Handshake.earlyDataExtension,
        Handshake.paddingExtension] → ext ∈ first.extensions := by
  unfold checkRetryClientHello at checked
  simp only [pure_bind] at checked
  iterate 9 obtain ⟨_, checked⟩ := unless_ok checked
  obtain ⟨stable, _⟩ := unless_ok checked
  have same : retryInvariantExtensions second = retryInvariantExtensions first := by
    apply eq_of_beq
    simpa [show (CompatProfile.strict == CompatProfile.strict) = true by rfl] using stable
  refine ⟨same, ?_⟩
  intro ext present fixed
  have kept : ext ∈ retryInvariantExtensions second := by
    exact Array.mem_filter.mpr ⟨present, by simpa using fixed⟩
  rw [same] at kept
  exact (Array.mem_filter.mp kept).1

/-- **The retry comparison is a byte comparison.** RFC 8446 §4.1.2 requires a
second ClientHello to repeat the first one unchanged except for a short list of
permitted edits. `checkRetryClientHello` enforces that by comparing the *parsed*
fields; this theorem says that is exactly as strong as comparing the bytes: for
two ClientHellos that both offered TLS 1.3, passing the check and taking none of
the permitted extension changes forces the two message bodies to be identical.

It is `Handshake.parseClientHello_canonical` — through
`Handshake.parseClientHello_body_injective` — that carries the field comparison
back to the wire, so the canonicity law is what this check rests on rather than
a parallel result.

The `hexts` hypothesis is where the permitted edits live: a client that replaces
its `key_share`, echoes a cookie, drops `early_data`, updates a PSK binder or changes padding
changes the extension list on purpose, and then the bodies legitimately differ —
`checkRetryClientHello` still pins every *other* field, `retryStableExtensions`
included. -/
theorem checkRetryClientHello_body_eq {hash : TLS13.KeySchedule.Hash}
    {msg₁ msg₂ : Handshake.Message}
    {ch₁ ch₂ : Handshake.ClientHello} {group : Option Handshake.NamedGroup}
    {cookie : Option ByteArray}
    (h₁ : Handshake.parseClientHello msg₁ = .ok ch₁)
    (h₂ : Handshake.parseClientHello msg₂ = .ok ch₂)
    (h13 : ch₁.offersTls13 = true)
    (hcheck : checkRetryClientHello ch₁ ch₂ group hash cookie = .ok ())
    (hexts : ch₁.extensions = ch₂.extensions) :
    msg₁.body = msg₂.body := by
  unfold checkRetryClientHello at hcheck
  simp only [pure_bind] at hcheck
  obtain ⟨hversion, hcheck⟩ := unless_ok hcheck
  obtain ⟨hrandom, hcheck⟩ := unless_ok hcheck
  obtain ⟨hsid, hcheck⟩ := unless_ok hcheck
  obtain ⟨hcs, hcheck⟩ := unless_ok hcheck
  exact Handshake.parseClientHello_body_injective h₁ h₂
    (Handshake.parseClientHello_extensions_of_offersTls13 h₁ h13)
    (byteArray_eq_of_beq hrandom).symm
    (byteArray_eq_of_beq hsid).symm
    (eq_of_beq hcs).symm
    hexts
    (eq_of_beq hversion).symm


/-- The write side of one engine step accounts for its entire output wire.
`Record.Extends.trans` concatenates those bytes in the order of the calls. -/
def WriteEffect (before after : State) (wire : ByteArray) : Prop :=
  Record.Extends before.writeKeys? after.writeKeys? wire

private theorem sealHandshakeFlight_write {keys next : Record.TrafficKeys}
    {flight wire : ByteArray} {offset : Nat}
    (sealed : TicketFlightSealed keys next flight offset .empty wire) :
    Record.Extends (some keys) (some next) wire := by
  obtain ⟨emitted, rfl, writes, _⟩ := sealHandshakeFlight_suffix sealed
  rw [ByteArray.empty_append]
  exact writes

private theorem issueTicketFlight_write {state : State} {hello : Handshake.ClientHello}
    {master transcript expectedFinished : ByteArray} {keys next : Record.TrafficKeys} {wire : ByteArray}
    (issued : issueTicketFlight state hello master transcript expectedFinished keys = .ok (next, wire)) :
    Record.Extends (some keys) (some next) wire := by
  rcases issueTicketFlight_source issued with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, sealed⟩
  · exact Record.Extends.refl _
  · exact sealHandshakeFlight_write sealed

private theorem issueTicketFlight_protects {H : TLS13.KeySchedule.Spec.Hkdf}
    {state : State} {hello : Handshake.ClientHello} {master transcript expectedFinished secret : ByteArray}
    {keys next : Record.TrafficKeys} {wire : ByteArray}
    (issued : issueTicketFlight state hello master transcript expectedFinished keys = .ok (next, wire))
    (protects : keys.ProtectsWith H secret) : next.ProtectsWith H secret := by
  obtain ⟨hs, hk, hiv, hsu⟩ := issueTicketFlight_fields issued
  simpa only [Record.TrafficKeys.ProtectsWith, hs, hk, hiv, hsu] using protects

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

theorem closeNotify_write {state : State} {out : Output}
    (h : closeNotify state = .ok out) : WriteEffect state out.state out.wireBytes := by
  unfold closeNotify at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  obtain ⟨_, h⟩ := if_throw_ok h
  obtain ⟨pair, hp, h⟩ := except_bind_ok_inv h
  obtain ⟨next, wire⟩ := pair
  cases h
  exact emitCloseNotify_write hp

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
    sealAlert, requestKeyUpdate, State.terminate, Except.mapError] <;>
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

private theorem sealAlert_write {state : State} {description : UInt8} {out : Output}
    (h : sealAlert state description = .ok out) :
    WriteEffect state out.state out.wireBytes := by
  unfold sealAlert at h
  simp only [pure_bind] at h
  split at h
  · cases h
  · split at h
    · rename_i writeKeys hkeys
      obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
      obtain ⟨nextKeys, wire⟩ := sealed
      cases h
      show Record.Extends state.writeKeys? (some nextKeys) wire
      rw [hkeys]
      exact Record.Extends.of_seal (liftRecord_ok hs)
    · rename_i hkeys
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨wire, encoded, h⟩ := except_bind_ok_inv h
      cases h
      show Record.Extends state.writeKeys? state.writeKeys? wire
      rw [hkeys]
      exact Record.Extends.plain (.alert (liftRecord_ok encoded))

private theorem sealFatalAlert_ok {state : State} {description : UInt8} {out : Output}
    (h : sealFatalAlert state description = .ok out) :
    ∃ sealed, sealAlert state description = .ok sealed ∧
      out = {sealed with state := sealed.state.terminate} := by
  unfold sealFatalAlert at h
  obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
  cases h
  exact ⟨_, hs, rfl⟩

theorem sealFatalAlert_terminated {state : State} {description : UInt8} {out : Output}
    (h : sealFatalAlert state description = .ok out) : out.state = state.terminate := by
  obtain ⟨sealed, hs, rfl⟩ := sealFatalAlert_ok h
  unfold sealAlert at hs
  simp only [pure_bind] at hs
  split at hs
  · cases hs
  · split at hs
    · obtain ⟨⟨_, _⟩, _, hs⟩ := except_bind_ok_inv hs
      cases hs; rfl
    · obtain ⟨_, hs⟩ := unless_ok hs
      obtain ⟨_, _, hs⟩ := except_bind_ok_inv hs
      cases hs; rfl

theorem sealFatalAlert_write {state : State} {description : UInt8} {out : Output}
    (h : sealFatalAlert state description = .ok out) :
    FinalWrite state out.state out.wireBytes := by
  obtain ⟨sealed, hs, rfl⟩ := sealFatalAlert_ok h
  exact ⟨sealed.state, sealAlert_write hs, .inr rfl⟩

/-- Once `close_notify` has closed the local write direction, even a fatal alert
is suppressed: RFC 9846 requires that no further records be sent. -/
theorem sealFatalAlert_localClosed {state : State} {description : UInt8}
    (hclosed : state.localClosed = true) :
    sealFatalAlert state description = .error .connectionClosed := by
  simp [sealFatalAlert, sealAlert, hclosed]
  rfl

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
    · obtain ⟨_, h⟩ := if_throw_ok h
      cases h
      exact Record.Extends.refl _
    · cases h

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
    rw [requireWriteKeys_ok hk]
    simpa only [ByteArray.append_empty] using
      (Record.Extends.of_seal (liftRecord_ok hs)).trans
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

private theorem sendKeyUpdateResponse_at_limit {state : State}
    (hlimit : maxSendingKeyUpdates ≤ state.sendingKeyUpdates) :
    sendKeyUpdateResponse state = .ok (state, ByteArray.empty) := by
  unfold sendKeyUpdateResponse
  rw [if_neg (Nat.not_lt_of_ge hlimit)]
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

/-- Both certificate and resumed handshakes emit the plaintext prefix before
installing handshake keys, and any ticket follows the application rekey. -/
private theorem freshFlight_write {state next : State}
    {swk sak fk finalKeys : Record.TrafficKeys} {initial flight ticket : ByteArray}
    (hnone : state.writeKeys? = none)
    (hprefix : Record.Extends none none initial)
    (hfl : Record.Extends (some swk) (some fk) flight)
    (hticket : Record.Extends (some sak) (some finalKeys) ticket)
    (hwk : next.writeKeys? = some finalKeys) :
    WriteEffect state next (initial ++ flight ++ ticket) := by
  unfold WriteEffect
  rw [hnone, hwk]
  have installed := hprefix.trans (Record.Extends.install swk)
  have rekeyed := hfl.trans (Record.Extends.rekey fk sak)
  rw [ByteArray.append_empty] at installed rekeyed
  exact (installed.trans rekeyed).trans hticket

/-- The server flight is protected under a freshly derived handshake epoch, one
record per 2^14-byte fragment, and the application epoch replaces it afterwards:
every nonce the flight consumes is accounted for. -/
private theorem completeClientHello_write {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix wire : ByteArray}
    (h : completeClientHello state hello group transcriptPrefix = .ok (next, wire))
    (hnone : state.writeKeys? = none) : WriteEffect state next wire := by
  unfold completeClientHello at h
  simp only [pure_bind] at h
  obtain ⟨exchanged, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverPublic, sharedSecret⟩ := exchanged
  unfold completeCertificateFlight at h
  dsimp only at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  case h_2 => cases h
  obtain ⟨serverHello, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverWriteKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientReadKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨encryptedExtensions, _, h⟩ := except_bind_ok_inv h
  obtain ⟨requestBytes, _, h⟩ := except_bind_ok_inv h
  obtain ⟨certificate, _, h⟩ := except_bind_ok_inv h
  split at h
  case h_2 => cases h
  obtain ⟨signature, _, h⟩ := except_bind_ok_inv h
  obtain ⟨certVerify, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨flightSealed, hflight, h⟩ := except_bind_ok_inv h
  obtain ⟨flightKeys, sealedFlight⟩ := flightSealed
  obtain ⟨serverHelloWire, hh, h⟩ := except_bind_ok_inv h
  have hhello := Record.Extends.plain (.handshake (liftRecord_ok hh))
  split at h
  · obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, h⟩ := except_bind_ok_inv h
    cases h
    exact freshFlight_write hnone (hhello.trans (.refl _))
      (sealHandshakeFlight_write hflight) (issueTicketFlight_write hticket) rfl
  · obtain ⟨ccsWire, hccs, h⟩ := except_bind_ok_inv h
    obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, h⟩ := except_bind_ok_inv h
    cases h
    exact freshFlight_write hnone (hhello.trans (.plain (.of_ccs (liftRecord_ok hccs))))
      (sealHandshakeFlight_write hflight) (issueTicketFlight_write hticket) rfl

private theorem completeResumedClientHello_write {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix serverPublic sharedSecret wire : ByteArray} {selection : SessionTicket.Selection}
    (h : completeResumedClientHello state hello group transcriptPrefix serverPublic sharedSecret selection =
      .ok (next, wire)) (hnone : state.writeKeys? = none) : WriteEffect state next wire := by
  unfold completeResumedClientHello at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨serverHello, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverWriteKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientReadKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨encryptedExtensions, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨⟨flightKeys, sealedFlight⟩, hflight, h⟩ := except_bind_ok_inv h
  obtain ⟨helloWire, hh, h⟩ := except_bind_ok_inv h
  have hhello := Record.Extends.plain (.handshake (liftRecord_ok hh))
  split at h
  · obtain ⟨ccsWire, hccs, h⟩ := except_bind_ok_inv h
    obtain ⟨⟨ticketKeys, ticketWire⟩, issued, h⟩ := except_bind_ok_inv h
    cases h
    exact freshFlight_write hnone (hhello.trans (.plain (.of_ccs (liftRecord_ok hccs))))
      (sealHandshakeFlight_write hflight) (issueTicketFlight_write issued) rfl
  · obtain ⟨⟨ticketKeys, ticketWire⟩, issued, h⟩ := except_bind_ok_inv h
    cases h
    exact freshFlight_write hnone (hhello.trans (.refl _))
      (sealHandshakeFlight_write hflight) (issueTicketFlight_write issued) rfl

private theorem completeSelectedClientHello_write {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (h : completeSelectedClientHello state hello group transcriptPrefix = .ok (next, wire))
    (hnone : state.writeKeys? = none) : WriteEffect state next wire := by
  obtain ⟨_, _, _, full | ⟨_, _, resumed⟩⟩ := completeSelectedClientHello_source h
  · exact completeClientHello_write full.2 hnone
  · exact completeResumedClientHello_write resumed hnone

private theorem sendHelloRetryRequest_write {state next : State}
    {message : Handshake.Message} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {wire : ByteArray}
    (h : sendHelloRetryRequest state message hello group = .ok (next, wire))
    (hnone : state.writeKeys? = none) : WriteEffect state next wire := by
  unfold sendHelloRetryRequest at h
  simp only [pure_bind] at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨retry, _, h⟩ := except_bind_ok_inv h
  obtain ⟨messageHash, _, h⟩ := except_bind_ok_inv h
  obtain ⟨retryWire, encoded, h⟩ := except_bind_ok_inv h
  have retryStep := Record.encodePlaintextHandshake_write (liftRecord_ok encoded)
  split at h
  · obtain ⟨ccsWire, ccs, h⟩ := except_bind_ok_inv h
    cases h
    show Record.Extends state.writeKeys? state.writeKeys? (retryWire ++ ccsWire)
    rw [hnone]
    exact retryStep.trans (.plain (.of_ccs (liftRecord_ok ccs)))
  · cases h
    show Record.Extends state.writeKeys? state.writeKeys? (retryWire ++ .empty)
    rw [hnone, ByteArray.append_empty]
    exact retryStep

private theorem acceptClientHello_write {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptClientHello state message = .ok (next, wire))
    (hnone : state.writeKeys? = none) : WriteEffect state next wire := by
  obtain ⟨hello, _, dispatch⟩ := acceptedHello_source h
  rcases dispatch with ⟨_, suite, group, _, completed | retry⟩ | ⟨_, group, completed⟩
  · exact (completeSelectedClientHello_write completed hnone : Record.Extends _ _ _)
  · exact (sendHelloRetryRequest_write retry hnone : Record.Extends _ _ _)
  · exact completeSelectedClientHello_write completed hnone

private theorem acceptClientFinished_write {state next : State}
    {message : Handshake.Message}
    (h : acceptClientFinished state message = .ok next) :
    WriteEffect state next .empty := by
  unfold acceptClientFinished at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  repeat' first | (split at h) | (cases h)
  all_goals exact Record.Extends.refl _

/-! ## Handshake state invariants -/

/-- Structural invariant of a server connection, in three clauses.

**A live established connection has installed the client application traffic epoch
and consumed the values the handshake needed to get there** — the expected
client Finished and the pre-computed client application keys are gone. Before
the connection is established that clause says nothing, which is right: those
are exactly the states that legitimately hold them.

**After its flight the server holds a write epoch until fatal shutdown.** The
server installs its write epoch one transition earlier than the client does —
in `completeClientHello`, on the way into `waitingClientFinished`, because the
flight it emits right there is already encrypted — so the clause is indexed by
phase. From `waitingClientFinished` onwards, `sealApplication`, `closeNotify`,
`sealFatalAlert` and a KeyUpdate response on a live connection cannot fail for
want of a write epoch. Fatal shutdown drops both traffic epochs.

**A server still waiting for a ClientHello holds no traffic epoch at all** — in
either direction. This is the mirror of the client's
`Tls.Client.State.WellFormed.noReadKeys` / `noWriteKeys`, and it covers the
HelloRetryRequest detour too: `sendHelloRetryRequest` installs nothing, so a
server in `waitingSecondClientHello` is still keyless. Two things follow. It can
decrypt nothing before it has answered a ClientHello, so it can deliver no
plaintext; and `completeClientHello` *installs* the connection's first write
epoch rather than replacing one, which is what `run_nonce_trace_spec` needs to
start its structural epoch history at `none`.

`start_wellFormed` establishes all three and `feed`, `feedWithFailure`,
`sealApplication`, `closeNotify`, `sealFatalAlert` and whole `run`s preserve
them. How the connection becomes established — the client Finished was verified
against the expected value — is the transition law
`acceptClientFinished_verified` below. -/
def State.WellFormed (state : State) : Prop :=
  (state.phase = .connected →
    (state.readKeys?.isSome = true ∨ state.fatalClosed = true) ∧
      state.expectedClientFinished? = none ∧
      state.clientApplicationKeys? = none) ∧
  (state.phase = .waitingClientFinished ∨ state.phase = .connected →
    (state.writeKeys?.isSome = true ∨ state.fatalClosed = true)) ∧
  (state.phase = .waitingClientHello ∨ state.phase = .waitingSecondClientHello →
    state.readKeys? = none ∧ state.writeKeys? = none)

/-- The established-connection clause, as a projection. -/
theorem State.WellFormed.connected {state : State} (h : state.WellFormed)
    (hc : state.phase = .connected) :
    (state.readKeys?.isSome = true ∨ state.fatalClosed = true) ∧ state.expectedClientFinished? = none ∧
      state.clientApplicationKeys? = none := h.1 hc

/-- **A server that has sent its flight holds a write epoch.** -/
theorem State.WellFormed.writeKeys {state : State} (h : state.WellFormed)
    (hp : state.phase = .waitingClientFinished ∨ state.phase = .connected) :
    (state.writeKeys?.isSome = true ∨ state.fatalClosed = true) := h.2.1 hp

/-- **A server still waiting for a ClientHello holds no read epoch**, so it can
decrypt nothing and therefore deliver nothing. The mirror of
`Tls.Client.State.WellFormed.noReadKeys`. -/
theorem State.WellFormed.noReadKeys {state : State} (h : state.WellFormed)
    (hp : state.phase = .waitingClientHello ∨
      state.phase = .waitingSecondClientHello) :
    state.readKeys? = none := (h.2.2 hp).1

/-- **A server still waiting for a ClientHello holds no write epoch either.** -/
theorem State.WellFormed.noWriteKeys {state : State} (h : state.WellFormed)
    (hp : state.phase = .waitingClientHello ∨
      state.phase = .waitingSecondClientHello) :
    state.writeKeys? = none := (h.2.2 hp).2

/-- Transfer the invariant across a state update that changes no field it
mentions, except by installing read or write traffic keys. -/
private theorem wellFormed_transfer {s t : State} (hinv : s.WellFormed)
    (hfatal : t.fatalClosed = s.fatalClosed)
    (hphase : t.phase = s.phase)
    (hread : t.readKeys? = s.readKeys? ∨
      (∃ k, t.readKeys? = some k) ∧ s.readKeys?.isSome = true)
    (h1 : t.expectedClientFinished? = s.expectedClientFinished?)
    (h2 : t.clientApplicationKeys? = s.clientApplicationKeys?)
    (hwrite : t.writeKeys? = s.writeKeys? ∨
      (∃ k, t.writeKeys? = some k) ∧ s.writeKeys?.isSome = true) :
    t.WellFormed := by
  refine ⟨fun hc => ?_, fun hp => ?_, fun hp => ⟨?_, ?_⟩⟩
  · obtain ⟨b, c, d⟩ := hinv.1 (hphase ▸ hc)
    refine ⟨?_, by rw [h1]; exact c, by rw [h2]; exact d⟩
    cases hread with
    | inl hr => rw [hr, hfatal]; exact b
    | inr hr => obtain ⟨⟨k, hk⟩, -⟩ := hr; rw [hk]; exact .inl rfl
  · cases hwrite with
    | inl hw => rw [hw, hfatal]; exact hinv.2.1 (by rw [← hphase]; exact hp)
    | inr hw => obtain ⟨⟨k, hk⟩, -⟩ := hw; rw [hk]; exact .inl rfl
  · cases hread with
    | inl hr => rw [hr]; exact (hinv.2.2 (by rw [← hphase]; exact hp)).1
    | inr hr =>
        obtain ⟨-, hs⟩ := hr
        rw [(hinv.2.2 (by rw [← hphase]; exact hp)).1] at hs
        exact absurd hs (by decide)
  · cases hwrite with
    | inl hw => rw [hw]; exact (hinv.2.2 (by rw [← hphase]; exact hp)).2
    | inr hw =>
        obtain ⟨-, hs⟩ := hw
        rw [(hinv.2.2 (by rw [← hphase]; exact hp)).2] at hs
        exact absurd hs (by decide)

/-- A fresh server connection is waiting for the ClientHello, so both clauses
hold vacuously. -/
theorem start_wellFormed (config : Config) : (start config).WellFormed := by
  refine ⟨fun hc => (by cases hc), fun hp => ?_, fun _ => ⟨rfl, rfl⟩⟩
  rcases hp with hp | hp <;> cases hp

theorem sealFatalAlert_wellFormed {state : State} {description : UInt8}
    {out : Output} (h : sealFatalAlert state description = .ok out)
    (hinv : state.WellFormed) : out.state.WellFormed := by
  rw [sealFatalAlert_terminated h]
  exact ⟨fun _ => ⟨.inr rfl, rfl, rfl⟩, fun _ => .inr rfl, fun _ => ⟨rfl, rfl⟩⟩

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
    exact wellFormed_transfer hinv rfl rfl (.inl rfl) rfl rfl
      (.inr ⟨⟨_, rfl⟩, requireWriteKeys_isSome hk⟩)

theorem sealApplication_wellFormed {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out)
    (hinv : state.WellFormed) : out.state.WellFormed := by
  unfold sealApplication at h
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
        exact wellFormed_transfer hinv rfl rfl (.inl rfl) rfl rfl
          (.inr ⟨⟨_, rfl⟩, requireWriteKeys_isSome hk⟩)
  · cases h

theorem closeNotify_wellFormed {state : State} {out : Output}
    (h : closeNotify state = .ok out) (hinv : state.WellFormed) :
    out.state.WellFormed := by
  unfold closeNotify at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  obtain ⟨_, h⟩ := if_throw_ok h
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
      exact wellFormed_transfer hinv rfl rfl (.inl rfl) rfl rfl (.inl rfl)
  · split at h
    · obtain ⟨_, h⟩ := if_throw_ok h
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
    exact wellFormed_transfer hinv rfl rfl (.inl rfl) rfl rfl
      (.inr ⟨⟨_, rfl⟩, requireWriteKeys_isSome hk⟩)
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
  split at h
  · cases h
    exact wellFormed_transfer hinv rfl rfl
      (.inr ⟨⟨_, rfl⟩, requireReadKeys_isSome hrk⟩) rfl rfl (.inl rfl)
  · simp only [] at h
    split at h
    · cases h
      exact wellFormed_transfer hinv rfl rfl
        (.inr ⟨⟨_, rfl⟩, requireReadKeys_isSome hrk⟩) rfl rfl (.inl rfl)
    · exact sendKeyUpdateResponse_wellFormed h
        (wellFormed_transfer hinv rfl rfl
          (.inr ⟨⟨_, rfl⟩, requireReadKeys_isSome hrk⟩) rfl rfl (.inl rfl))

private theorem completeClientHello_wellFormed {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix wire : ByteArray}
    (h : completeClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    next.WellFormed := by
  unfold completeClientHello at h
  simp only [pure_bind] at h
  obtain ⟨exchanged, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverPublic, sharedSecret⟩ := exchanged
  unfold completeCertificateFlight at h
  dsimp only at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  case h_2 => cases h
  obtain ⟨serverHello, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverWriteKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientReadKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨encryptedExtensions, _, h⟩ := except_bind_ok_inv h
  obtain ⟨requestBytes, _, h⟩ := except_bind_ok_inv h
  obtain ⟨certificate, _, h⟩ := except_bind_ok_inv h
  split at h
  case h_2 => cases h
  obtain ⟨signature, _, h⟩ := except_bind_ok_inv h
  obtain ⟨certVerify, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨flightSealed, hflight, h⟩ := except_bind_ok_inv h
  obtain ⟨flightKeys, sealedFlight⟩ := flightSealed
  obtain ⟨serverHelloWire, _, h⟩ := except_bind_ok_inv h
  split at h
  · obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, h⟩ := except_bind_ok_inv h
    cases h
    exact ⟨fun hc => (by cases hc), fun _ => .inl rfl,
      fun hp => (by rcases hp with hp | hp <;> cases hp)⟩
  · obtain ⟨ccsWire, _, h⟩ := except_bind_ok_inv h
    obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, h⟩ := except_bind_ok_inv h
    cases h
    exact ⟨fun hc => (by cases hc), fun _ => .inl rfl,
      fun hp => (by rcases hp with hp | hp <;> cases hp)⟩

private theorem completeResumedClientHello_wellFormed {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix serverPublic sharedSecret wire : ByteArray} {selection : SessionTicket.Selection}
    (h : completeResumedClientHello state hello group transcriptPrefix serverPublic sharedSecret selection =
      .ok (next, wire)) : next.WellFormed := by
  obtain ⟨frame, keys, _⟩ := completeResumedClientHello_fields h
  simp [State.WellFormed, frame.1, keys]

private theorem completeSelectedClientHello_wellFormed {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (h : completeSelectedClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    next.WellFormed := by
  obtain ⟨_, _, _, full | ⟨_, _, resumed⟩⟩ := completeSelectedClientHello_source h
  · exact completeClientHello_wellFormed full.2
  · exact completeResumedClientHello_wellFormed resumed

private theorem sendHelloRetryRequest_wellFormed {state next : State}
    {message : Handshake.Message} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {wire : ByteArray}
    (h : sendHelloRetryRequest state message hello group = .ok (next, wire))
    (hkeys : state.readKeys? = none ∧ state.writeKeys? = none) :
    next.WellFormed := by
  unfold sendHelloRetryRequest at h
  simp only [pure_bind] at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨retry, _, h⟩ := except_bind_ok_inv h
  obtain ⟨messageHash, _, h⟩ := except_bind_ok_inv h
  obtain ⟨retryWire, _, h⟩ := except_bind_ok_inv h
  split at h
  · obtain ⟨ccsWire, _, h⟩ := except_bind_ok_inv h
    cases h
    exact ⟨fun hc => (by cases hc),
      fun hp => (by rcases hp with hp | hp <;> cases hp), fun _ => hkeys⟩
  · cases h
    exact ⟨fun hc => (by cases hc),
      fun hp => (by rcases hp with hp | hp <;> cases hp), fun _ => hkeys⟩

private theorem acceptClientHello_wellFormed {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptClientHello state message = .ok (next, wire))
    (hkeys : state.readKeys? = none ∧ state.writeKeys? = none) :
    next.WellFormed := by
  obtain ⟨hello, _, dispatch⟩ := acceptedHello_source h
  rcases dispatch with ⟨_, suite, group, _, completed | retry⟩ | ⟨_, group, completed⟩
  · exact completeSelectedClientHello_wellFormed completed
  · exact sendHelloRetryRequest_wellFormed retry hkeys
  · exact completeSelectedClientHello_wellFormed completed

/-- **The server becomes connected only by verifying the client Finished**
against the value it computed when it built its own flight. This is the only
transition into `Phase.connected`. -/
theorem acceptClientFinished_verified {state next : State}
    {message : Handshake.Message}
    (h : acceptClientFinished state message = .ok next) :
    ∃ finished expected,
      Handshake.parseFinished message state.suite.hash = .ok finished ∧
        state.expectedClientFinished? = some expected ∧
        constantTimeEq expected finished.verifyData = true := by
  unfold acceptClientFinished at h
  simp only [pure_bind] at h
  obtain ⟨finished, hfin, h⟩ := except_bind_ok_inv h
  split at h
  · rename_i expected hexp
    split at h
    · rename_i hverify
      exact ⟨finished, expected, liftFinishedHandshake_ok hfin, hexp, hverify⟩
    · cases h
  · cases h

/-- Finished publishes the staged path only for policy-based client
authentication. An optional empty certificate cannot assert verification. -/
theorem acceptClientFinished_verifiedChain {state next : State}
    {message : Handshake.Message}
    (completed : acceptClientFinished state message = .ok next) :
    next.clientCertificateVerified = next.verifiedPeerChain?.isSome ∧
      next.peerCertificates = state.pendingClientCertificates ∧
      next.pendingVerifiedChain? = none ∧
      next.verifiedPeerChain? = (if state.clientAuth.isSome && !state.requestClientCertificate
        then state.pendingVerifiedChain? else none) := by
  unfold acceptClientFinished at completed
  simp only [pure_bind] at completed
  obtain ⟨_, _, completed⟩ := except_bind_ok_inv completed
  repeat' first | (split at completed) | (cases completed)
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

/-- The transition into `connected`: the client application epoch moves into
`readKeys?`, and the write epoch installed back in `completeClientHello` is
carried over unchanged — which is why this is the one preservation lemma that
needs its predecessor's `waitingClientFinished` clause as an input. -/
private theorem acceptClientFinished_wellFormed {state next : State}
    {message : Handshake.Message}
    (h : acceptClientFinished state message = .ok next)
    (hwrite : state.writeKeys?.isSome = true ∨ state.fatalClosed = true) : next.WellFormed := by
  unfold acceptClientFinished at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  repeat' first | (split at h) | (cases h)
  all_goals exact ⟨fun _ => ⟨.inl rfl, rfl, rfl⟩, fun _ => hwrite,
    fun hp => (by rcases hp with hp | hp <;> cases hp)⟩

private theorem processHandshakeBuffer_wellFormed {state next : State}
    {wire : ByteArray} (h : processHandshakeBuffer state = .ok (next, wire))
    (hinv : state.WellFormed) : next.WellFormed := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact hinv
  · rename_i message rest htake
    simp only [pure_bind] at h
    split at h
    · rename_i hph
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      exact acceptClientHello_wellFormed h (hinv.2.2 (.inl hph))
    · rename_i hph
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      exact acceptClientHello_wellFormed h (hinv.2.2 (.inr hph))
    · rename_i hph
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨completed, hfin, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, present, _, rfl⟩⟩ :=
        finishRequestedTicket_source h
      · exact acceptClientFinished_wellFormed hfin (hinv.2.1 (.inl hph))
      · have inv := acceptClientFinished_wellFormed hfin (hinv.2.1 (.inl hph))
        exact wellFormed_transfer inv rfl rfl (.inl rfl) rfl rfl
          (.inr ⟨⟨_, rfl⟩, by rw [(acceptClientFinished_write_frame hfin).1, present]; rfl⟩)
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        exact acceptKeyUpdate_wellFormed h
          (wellFormed_transfer hinv rfl rfl (.inl rfl) rfl rfl (.inl rfl))
      · cases h

private theorem phase_eq_of_beq {p q : Phase} (h : (p == q) = true) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

private theorem prepareRequestedClientFlight_wellFormed {state next : State}
    (prepared : prepareRequestedClientFlight state = .ok next)
    (hinv : state.WellFormed) : next.WellFormed := by
  unfold prepareRequestedClientFlight at prepared
  split at prepared
  · rename_i enabled
    have hphase : state.phase = .waitingClientFinished := by
      have hp : (state.phase == .waitingClientFinished) = true := by
        cases e : state.phase == .waitingClientFinished <;> simp_all
      exact phase_eq_of_beq hp
    obtain ⟨⟨auth, buffer⟩, _, prepared⟩ := except_bind_ok_inv prepared
    cases prepared
    refine ⟨?_, ?_, ?_⟩
    · intro hc; simp_all
    · intro _; exact hinv.2.1 (.inl hphase)
    · intro hc; simp_all
  · cases prepared; exact hinv

private theorem prepareClientFlight_wellFormed {state next : State}
    (h : prepareClientFlight state = .ok next)
    (hinv : state.WellFormed) : next.WellFormed := by
  unfold prepareClientFlight at h
  split at h
  · rename_i hp
    have hphase : state.phase = .waitingClientFinished := by
      simp only [Bool.and_eq_true] at hp
      exact phase_eq_of_beq hp.1
    obtain ⟨pair, _, h⟩ := except_bind_ok_inv h
    obtain ⟨auth, buffer⟩ := pair
    cases h
    refine ⟨?_, ?_, ?_⟩
    · intro hc
      simp_all
    · intro _
      exact hinv.2.1 (.inl hphase)
    · intro hc
      simp_all
  · cases h
    exact hinv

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
    wellFormed_transfer hinv rfl rfl
      (.inr ⟨⟨_, rfl⟩, requireReadKeys_isSome hrk⟩) rfl rfl (.inl rfl)
  split at h
  · cases h
    exact hinv'
  · split at h <;>
      first
        | (obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨_, h⟩ := if_throw_ok h
           cases h
           exact hinv')
        | (obtain ⟨_, h⟩ := if_throw_ok h
           obtain ⟨_, _, h⟩ := except_bind_ok_inv h
           obtain ⟨requested, hrequested, h⟩ := except_bind_ok_inv h
           obtain ⟨prepared, hprepared, h⟩ := except_bind_ok_inv h
           obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
           obtain ⟨stateH, wireH⟩ := pair
           cases h
           exact processHandshakeBuffer_wellFormed hpb
             (prepareClientFlight_wellFormed hprepared
               (prepareRequestedClientFlight_wellFormed hrequested hinv')))
        | (obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
           obtain ⟨stateA, wireA⟩ := pair
           cases h
           exact processAlert_wellFormed hpa hinv')
        | cases h

private theorem feedPlaintextClientHello_wellFormed {state next : State}
    {fragment wire : ByteArray}
    (h : feedPlaintextClientHello state fragment = .ok (next, wire))
    (hinv : state.WellFormed) : next.WellFormed := by
  unfold feedPlaintextClientHello at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := if_throw_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  exact processHandshakeBuffer_wellFormed h
    (wellFormed_transfer hinv rfl rfl (.inl rfl) rfl rfl (.inl rfl))

/-- Discarding a rejected 0-RTT record decreases the finite allowance and
leaves both record epochs and all authentication state untouched. -/
private theorem processRecord_source {state next : State} {record : Record.RawRecord}
    {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire)) :
    processRegularRecord state record = .ok (next, plain, wire) ∨
      (record.contentType = .applicationData ∧ (state.phase == .connected) = false ∧
       record.fragment.size + 5 ≤ state.rejectedEarlyDataBudget ∧
       next = {state with rejectedEarlyDataBudget := state.rejectedEarlyDataBudget - (record.fragment.size + 5)} ∧
       plain = .empty ∧ wire = .empty) := by
  unfold processRecord at h
  split at h
  · cases h; exact .inl (by assumption)
  · split at h
    · rename_i skipped
      cases h
      simp only [rejectedEarlyData, Bool.and_eq_true, decide_eq_true_eq] at skipped
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨outer, phase⟩, _⟩, _⟩, _⟩, _⟩, _⟩, budget⟩, _⟩ := skipped
      have application : record.contentType = .applicationData := by
        cases h : record.contentType <;> rw [h] at outer <;> first | rfl | cases outer
      change (!(state.phase == .connected)) = true at phase
      exact .inr ⟨application, by simpa using phase, budget, rfl, rfl, rfl⟩
    · cases h

private theorem processRecord_wellFormed {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (hinv : state.WellFormed) : next.WellFormed := by
  rcases processRecord_source h with h | ⟨outer, _, _, rfl, rfl, rfl⟩
  case inr => exact hinv
  unfold processRegularRecord at h
  simp only [pure_bind] at h
  split at h <;> split at h <;>
    first
      | (obtain ⟨pair, hfp, h⟩ := except_bind_ok_inv h
         obtain ⟨stateP, wireP⟩ := pair
         cases h
         exact feedPlaintextClientHello_wellFormed hfp hinv)
      | (obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨_, h⟩ := if_throw_ok h
         cases h
         exact hinv)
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

/-- Replay uses the same framed prefix as the engine, including the case
where close_notify precedes a malformed header in the same transport read. -/
private def framedPrefix (state : State) (chunk : ByteArray) :
    Record.Decoder × List Record.RawRecord :=
  if state.peerClosed then (state.decoder, []) else
  let (decoder, records, _) := state.decoder.feedIncremental chunk
  (decoder, records.toList)

private theorem feedWithFailure_ok {initial : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure initial chunk = .ok out) :
    ∃ decoder records, framedPrefix initial chunk = (decoder, records) ∧
      processRecords { initial with decoder } records .empty .empty = .ok out := by
  unfold feedWithFailure at h
  unfold framedPrefix
  split at h
  · cases h
  split at h
  · rename_i closed
    cases h
    exact ⟨initial.decoder, [], ite_eq_left closed, rfl⟩
  · rename_i active
    split at h
    rename_i decoder records trailing decoded
    rw [ite_eq_right active, decoded]
    refine ⟨decoder, records.toList, rfl, ?_⟩
    split at h
    · cases h
    · rename_i result hp
      split at h
      · cases h; exact hp
      · split at h
        · cases h; exact hp
        · cases h

theorem feedWithFailure_wellFormed {initial : State} {chunk : ByteArray}
    {out : Output} (h : feedWithFailure initial chunk = .ok out)
    (hinv : initial.WellFormed) : out.state.WellFormed := by
  obtain ⟨_, _, _, hp⟩ := feedWithFailure_ok h
  exact processRecords_wellFormed hp hinv

theorem feed_wellFormed {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) (hinv : state.WellFormed) :
    out.state.WellFormed := by
  unfold feed at h
  cases hf : feedWithFailure state chunk with
  | error failure => rw [hf] at h; cases h
  | ok output =>
      rw [hf] at h
      simp only [Except.mapError] at h
      cases h
      exact feedWithFailure_wellFormed hf hinv

private theorem requestKeyUpdate_ok {state : State} {peer : Bool} {out : Output}
    (h : requestKeyUpdate state peer = .ok out) :
    state.phase = .connected ∧ state.localClosed = false ∧
    state.sendingKeyUpdates < maxSendingKeyUpdates ∧
    sendKeyUpdateResponse state (if peer then .updateRequested else .updateNotRequested) =
      .ok (out.state, out.wireBytes) ∧ out.plaintext = ByteArray.empty := by
  unfold requestKeyUpdate at h
  obtain ⟨phase, h⟩ := unless_ok h
  obtain ⟨active, h⟩ := if_throw_ok h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  by_cases limit : state.sendingKeyUpdates < maxSendingKeyUpdates <;> simp only [limit, if_true, if_false] at h
  · obtain ⟨⟨next, wire⟩, sent, h⟩ := except_bind_ok_inv h
    cases h
    exact ⟨phase_eq_of_beq phase, (Bool.or_eq_false_iff.mp active).1, limit, sent, rfl⟩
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
  exact ⟨phase, active, limit, message, keys, advanced, updated, liftHandshake_ok encoded,
    requireWriteKeys_ok selected, liftRecord_ok sealed, liftRecord_ok installed,
    by cases peer <;> exact eq.1.symm, empty⟩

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

/-! ## Wire traces through the server state machine -/

private theorem processHandshakeBuffer_write {state next : State} {wire : ByteArray}
    (h : processHandshakeBuffer state = .ok (next, wire))
    (hinv : state.WellFormed) : WriteEffect state next wire := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact Record.Extends.refl _
  · rename_i message rest htake
    simp only [pure_bind] at h
    split at h
    · rename_i hph
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      exact acceptClientHello_write h (hinv.noWriteKeys (.inl hph))
    · rename_i hph
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      exact acceptClientHello_write h (hinv.noWriteKeys (.inr hph))
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, hfin, ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, present, sealed, rfl⟩⟩ :=
        finishRequestedTicket_source h
      · exact acceptClientFinished_write hfin
      · change state.writeKeys? = _ at present
        unfold WriteEffect
        rw [present]
        exact issueTicketFlight_write sealed
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        exact acceptKeyUpdate_write
          (state := { state with handshakeBuffer := {front := rest} }) h
      · cases h

private theorem prepareClientFlight_frame {state next : State}
    (h : prepareClientFlight state = .ok next) :
    next.phase = state.phase ∧ next.readKeys? = state.readKeys? ∧
      next.writeKeys? = state.writeKeys? ∧
      next.clientApplicationKeys? = state.clientApplicationKeys? := by
  unfold prepareClientFlight at h
  split at h
  · obtain ⟨pair, _, h⟩ := except_bind_ok_inv h
    obtain ⟨auth, buffer⟩ := pair
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem processProtectedRecord_write {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire))
    (hinv : state.WellFormed) : WriteEffect state next wire := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨readKeys, hrk, h⟩ := except_bind_ok_inv h
  obtain ⟨opened, _, h⟩ := except_bind_ok_inv h
  obtain ⟨nextReadKeys, plaintext⟩ := opened
  have hinv' : ({ state with readKeys? := some nextReadKeys } : State).WellFormed :=
    wellFormed_transfer hinv rfl rfl
      (.inr ⟨⟨_, rfl⟩, requireReadKeys_isSome hrk⟩) rfl rfl (.inl rfl)
  split at h
  · cases h
    exact Record.Extends.refl _
  · split at h <;>
      first
        | (obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨_, h⟩ := if_throw_ok h
           cases h
           exact Record.Extends.refl _)
        | (obtain ⟨_, h⟩ := if_throw_ok h
           obtain ⟨_, _, h⟩ := except_bind_ok_inv h
           obtain ⟨requested, hrequested, h⟩ := except_bind_ok_inv h
           obtain ⟨prepared, hprepared, h⟩ := except_bind_ok_inv h
           obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
           obtain ⟨stateH, wireH⟩ := pair
           cases h
           have hw := processHandshakeBuffer_write hpb
             (prepareClientFlight_wellFormed hprepared
               (prepareRequestedClientFlight_wellFormed hrequested hinv'))
           have hf := (prepareClientFlight_frame hprepared).2.2.1
           unfold WriteEffect at hw ⊢
           rw [hf] at hw
           rw [(prepareRequestedClientFlight_frame hrequested).2.2.1] at hw
           exact hw)
        | (obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
           obtain ⟨stateA, wireA⟩ := pair
           cases h
           have hw := processAlert_write hpa
           exact hw)
        | cases h

private theorem feedPlaintextClientHello_write {state next : State}
    {fragment wire : ByteArray}
    (h : feedPlaintextClientHello state fragment = .ok (next, wire))
    (hinv : state.WellFormed) : WriteEffect state next wire := by
  unfold feedPlaintextClientHello at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := if_throw_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  have hw := processHandshakeBuffer_write h hinv
  exact hw

private theorem processRecord_write {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (hinv : state.WellFormed) : WriteEffect state next wire := by
  rcases processRecord_source h with h | ⟨outer, _, _, rfl, rfl, rfl⟩
  case inr => exact Record.Extends.refl _
  unfold processRegularRecord at h
  simp only [pure_bind] at h
  split at h <;> split at h <;>
    first
      | (obtain ⟨pair, hfp, h⟩ := except_bind_ok_inv h
         obtain ⟨stateP, wireP⟩ := pair
         cases h
         have hw := feedPlaintextClientHello_write hfp hinv
         exact hw)
      | (obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨_, h⟩ := if_throw_ok h
         cases h
         exact Record.Extends.refl _)
      | (obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
         obtain ⟨stateA, wireA⟩ := pair
         cases h
         have hw := processAlert_write hpa
         exact hw)
      | exact processProtectedRecord_write h hinv
      | cases h

private theorem processRecords_write {state : State}
    {records : List Record.RawRecord} {plaintext wireBytes : ByteArray}
    {out : Output}
    (h : processRecords state records plaintext wireBytes = .ok out) (hinv : state.WellFormed) :
    ∃ emitted, out.wireBytes = wireBytes ++ emitted ∧ WriteEffect state out.state emitted := by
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
          have h1 := processRecord_write hpr hinv
          obtain ⟨rest, bytes, h2⟩ := ih h (processRecord_wellFormed hpr hinv)
          exact ⟨outbound ++ rest, bytes.trans ByteArray.append_assoc, Record.Extends.trans h1 h2⟩

/-! ### Terminal writes on a failing feed

Only a signing failure can carry bytes. Check their provenance where that
error is raised, then propagate the guarantee through the record dispatcher. -/

private def ErrorWrites (before : Option Record.TrafficKeys) : Error → Prop
  | .signingFlightFailed flight => Record.Extends before (some flight.writeKeys) flight.wireBytes
  | _ => True

private def ChecksErrors {α : Type} (before : Option Record.TrafficKeys)
    (action : Except Error α) : Prop :=
  ∀ ⦃e⦄, action = .error e → ErrorWrites before e

section
variable {before : Option Record.TrafficKeys} {α β : Type}

private theorem ChecksErrors.bind {action : Except Error α} {next : α → Except Error β}
    (checked : ChecksErrors before action)
    (rest : ∀ value, action = .ok value → ChecksErrors before (next value)) :
    ChecksErrors before (action >>= next) := by
  cases action with
  | error e => intro e' h; cases h; exact checked rfl
  | ok v => exact rest v rfl

private theorem ChecksErrors.mapError {ε : Type} {source : Except ε α} {f : ε → Error}
    (checked : ∀ e, ErrorWrites before (f e)) :
    ChecksErrors before (source.mapError f) := by
  intro e h
  cases source with
  | error e => cases h; exact checked e
  | ok _ => cases h

private theorem ChecksErrors.ok {x : α} : ChecksErrors before (.ok x) := by
  intro e h; cases h

private theorem ChecksErrors.error {e : Error} (checked : ErrorWrites before e) :
    ChecksErrors (α := α) before (.error e) := by
  intro e' h; cases h; exact checked

private theorem checkLiftRecord {result : Except Record.Error α} :
    ChecksErrors before (liftRecord result) :=
  ChecksErrors.mapError (f := Error.recordLayer) (fun _ => True.intro)

private theorem checkLiftCertificate {requested : Bool} {result : Except Handshake.CertificateError α} :
    ChecksErrors before (liftCertificate requested result) := by
  unfold liftCertificate
  apply ChecksErrors.mapError
  intro e
  cases e <;> cases requested <;> exact True.intro

private theorem checkSealFlight {keys : Record.TrafficKeys} {flight : ByteArray}
    {offset : Nat} {wire : ByteArray} :
    ChecksErrors before (sealHandshakeFlight keys flight offset wire) := by
  unfold sealHandshakeFlight
  split
  · exact ChecksErrors.ok
  · simp only []
    split
    · rename_i e h
      exact ChecksErrors.error (checkLiftRecord h)
    · exact checkSealFlight
  termination_by flight.size - offset
  decreasing_by
    have : 0 < Record.maxPlaintextLength := by decide
    omega

private theorem ChecksErrors.ite {p : Prop} [Decidable p] {x y : Except Error α}
    (a : ChecksErrors before x) (b : ChecksErrors before y) :
    ChecksErrors before (if p then x else y) := by split <;> assumption

private theorem bindThrow (e : Error) (f : α → Except Error β) :
    (throw e >>= f) = .error e := rfl

-- Follow each branch and successful bind. A concrete ordinary error reduces
-- to True. A flight-bearing error leaves a proof obligation for its wire.
local macro "check_errors" : tactic =>
  `(tactic| ((try simp only [pure_bind, bindThrow]); repeat' first
    | exact ChecksErrors.ok
    | exact checkSealFlight
    | (apply ChecksErrors.error; exact True.intro)
    | (apply ChecksErrors.mapError; intro _; exact True.intro)
    | with_reducible apply ChecksErrors.ite
    | (with_reducible apply ChecksErrors.bind; rotate_left; intro _ _)
    | split))

private theorem checkConfigErrors {s : State} :
    ChecksErrors before (checkConfig s) := by
  unfold checkConfig
  check_errors

private theorem checkKeyExchangeErrors {s : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} : ChecksErrors before (keyExchange s hello group) := by
  unfold keyExchange
  check_errors

private theorem checkCertificateErrors {s : State} {hello : Handshake.ClientHello} :
    ChecksErrors before (checkCertificateConfig s hello) := by
  unfold checkCertificateConfig
  check_errors

private theorem checkIssueTicketErrors {s : State} {hello : Handshake.ClientHello}
    {master transcript expected : ByteArray} {keys : Record.TrafficKeys} :
    ChecksErrors before (issueTicketFlight s hello master transcript expected keys) := by
  unfold issueTicketFlight
  check_errors

/-- A signing failure publishes the plaintext hello and optional CCS before
installing the handshake epoch and sealing the pre-signature messages. -/
private theorem checkSigningErrors {s : State} {hello : Handshake.ClientHello}
    {key : Signing.Key} {scheme : Signing.Scheme} {content : ByteArray}
    {keys : Record.TrafficKeys} {serverHello : Handshake.Message} {prefixBytes : ByteArray} :
    ChecksErrors none (signClientFlight s hello key scheme content keys serverHello prefixBytes) := by
  unfold signClientFlight
  split
  · exact ChecksErrors.ok
  · split
    · rename_i e h
      apply ChecksErrors.error
      have checked : ChecksErrors none (buildSigningFailurePrefix s hello scheme
          (Signing.smallRSA key scheme) keys serverHello prefixBytes) := by
        unfold buildSigningFailurePrefix
        check_errors
      exact checked h
    · rename_i flight h
      apply ChecksErrors.error
      unfold buildSigningFailurePrefix at h
      obtain ⟨⟨advanced, protectedBytes⟩, sealed, h⟩ := except_bind_ok_inv h
      obtain ⟨helloWire, encoded, h⟩ := except_bind_ok_inv h
      have hhello := Record.Extends.plain (.handshake (liftRecord_ok encoded))
      have hprotected := (Record.Extends.install keys).trans (sealHandshakeFlight_write sealed)
      rw [ByteArray.empty_append] at hprotected
      split at h
      · obtain ⟨ccsWire, ccs, h⟩ := except_bind_ok_inv h
        cases h
        exact (hhello.trans (.plain (.of_ccs (liftRecord_ok ccs)))).trans hprotected
      · cases h
        exact (hhello.trans (.refl _)).trans hprotected

private theorem checkCertFlightErrors {s : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {prefixBytes serverPublic sharedSecret : ByteArray} :
    ChecksErrors none (completeCertificateFlight s hello group prefixBytes serverPublic sharedSecret) := by
  unfold completeCertificateFlight
  check_errors
  all_goals first
    | exact checkCertificateErrors
    | exact checkSigningErrors
    | exact checkIssueTicketErrors
    | (unfold checkSignatureOffer; check_errors)
    | (unfold certificateRequestFlight; check_errors)

private theorem checkResumedFlightErrors {s : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {prefixBytes serverPublic sharedSecret : ByteArray}
    {selection : SessionTicket.Selection} :
    ChecksErrors none
      (completeResumedClientHello s hello group prefixBytes serverPublic sharedSecret selection) := by
  unfold completeResumedClientHello
  check_errors
  all_goals exact checkIssueTicketErrors

private theorem checkSelectedHelloErrors {s : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {prefixBytes : ByteArray} :
    ChecksErrors none (completeSelectedClientHello s hello group prefixBytes) := by
  unfold completeSelectedClientHello
  check_errors
  all_goals first
    | exact checkKeyExchangeErrors
    | exact checkCertFlightErrors
    | exact checkResumedFlightErrors
    | (unfold selectResumption; check_errors)

private theorem checkRetryErrors {first second : Handshake.ClientHello}
    {group : Option Handshake.NamedGroup} {hash : TLS13.KeySchedule.Hash} {cookie : Option ByteArray} :
    ∀ {profile : CompatProfile}, ChecksErrors none (checkRetryClientHello first second group hash cookie profile) := by
  intro profile
  unfold checkRetryClientHello
  simp only [pure_bind, bindThrow]
  repeat' with_reducible apply ChecksErrors.ite
  all_goals check_errors

private theorem checkDecodeErrors {message : Handshake.Message} {profile : CompatProfile} :
    ChecksErrors none (decodeClientHello message profile) := by
  unfold decodeClientHello
  apply ChecksErrors.bind
  · apply ChecksErrors.mapError
    intro error
    cases profile <;> cases error <;> exact True.intro
  · intro hello _
    apply ChecksErrors.bind
    · apply ChecksErrors.mapError
      intro _
      split <;> exact True.intro
    · intro _ _; exact ChecksErrors.ok

private theorem checkAcceptHelloErrors {s : State} {message : Handshake.Message} :
    ChecksErrors none (acceptClientHello s message) := by
  unfold acceptClientHello
  check_errors
  all_goals first
    | exact checkConfigErrors
    | (unfold checkClientHelloPolicy; check_errors)
    | exact checkRetryErrors
    | exact checkSelectedHelloErrors
    | exact checkDecodeErrors
    | (unfold sendHelloRetryRequest checkRetryRequest; check_errors)
    | (unfold selectInitialGroup selectGroup; check_errors)

private theorem checkTakeErrors {buffer : ByteArray} {certificateLimit : Nat} :
    ChecksErrors before (takeHandshake? buffer certificateLimit) := by
  unfold takeHandshake?
  split
  · rename_i e h
    have checked : ChecksErrors before (checkHandshakeMessageBound true buffer certificateLimit) := by
      unfold checkHandshakeMessageBound
      check_errors
    exact ChecksErrors.error (checked h)
  · check_errors

private theorem checkClientAuthErrors {state : State} {buffer : ByteArray} :
    ChecksErrors before (consumeClientAuthentication state buffer) := by
  unfold consumeClientAuthentication
  split
  · rename_i e h
    exact ChecksErrors.error (checkTakeErrors h)
  · exact ChecksErrors.ok
  · split
    · exact ChecksErrors.ok
    · apply ChecksErrors.bind
      · unfold acceptClientAuthentication
        check_errors
        all_goals first
          | (unfold acceptClientCertificate; check_errors; exact checkLiftCertificate)
          | (unfold acceptClientCertificateVerify; check_errors)
      · intro _ _
        exact checkClientAuthErrors
  termination_by buffer.size
  decreasing_by exact takeHandshake?_size ‹_›

private theorem checkRequestedErrors {state : State} {buffer : ByteArray} :
    ChecksErrors before (consumeRequestedCertificates state buffer) := by
  unfold consumeRequestedCertificates
  split
  · rename_i e h
    exact ChecksErrors.error (checkTakeErrors h)
  · exact ChecksErrors.ok
  · split
    · exact ChecksErrors.ok
    · apply ChecksErrors.bind
      · unfold acceptRequestedCertificate
        check_errors
        exact checkLiftCertificate
      · intro _ _
        split
        · exact ChecksErrors.ok
        · exact checkRequestedErrors
  termination_by buffer.size
  decreasing_by exact takeHandshake?_size ‹_›

private theorem checkUpdateErrors {state : State} {message : Handshake.Message} :
    ChecksErrors before (acceptKeyUpdate state message) := by
  unfold acceptKeyUpdate
  check_errors
  all_goals first
    | (unfold parseKeyUpdateForServer; check_errors)
    | (unfold requireReadKeys; check_errors)
    | (unfold sendKeyUpdateResponse requireWriteKeys; check_errors)

private theorem checkHandshakeErrors {state : State}
    (early : state.phase = .waitingClientHello ∨ state.phase = .waitingSecondClientHello →
      before = none) :
    ChecksErrors before (processHandshakeBuffer state) := by
  unfold processHandshakeBuffer
  split
  · rename_i e h
    exact ChecksErrors.error (checkTakeErrors h)
  · exact ChecksErrors.ok
  · simp only [pure_bind, bindThrow]
    cases hphase : state.phase
    · rw [early (.inl hphase)]
      check_errors
      exact checkAcceptHelloErrors
    · rw [early (.inr hphase)]
      check_errors
      exact checkAcceptHelloErrors
    · check_errors
      unfold finishRequestedTicket
      check_errors
      all_goals first
        | (unfold acceptClientFinished; check_errors)
        | (unfold issueRequestedTicket requireWriteKeys; check_errors; exact checkIssueTicketErrors)
    · check_errors
      exact checkUpdateErrors

private theorem checkProtectedErrors {state : State} {record : Record.RawRecord}
    (hinv : state.WellFormed) :
    ChecksErrors state.writeKeys? (processProtectedRecord state record) := by
  unfold processProtectedRecord
  check_errors
  all_goals first
    | (unfold requireReadKeys; check_errors)
    | (unfold processAlert; check_errors)
    | (unfold checkHandshakeMessageBound; check_errors)
    | (unfold prepareRequestedClientFlight; check_errors; exact checkRequestedErrors)
    | (unfold prepareClientFlight; check_errors; exact checkClientAuthErrors)
    | (rename_i requested requestedOk prepared preparedOk
       apply checkHandshakeErrors
       rw [(prepareClientFlight_frame preparedOk).1, (prepareRequestedClientFlight_frame requestedOk).1]
       exact hinv.noWriteKeys)

private theorem checkRecordErrors {state : State} {record : Record.RawRecord}
    (hinv : state.WellFormed) :
    ChecksErrors state.writeKeys? (processRecord state record) := by
  suffices checked : ChecksErrors state.writeKeys? (processRegularRecord state record) by
    unfold processRecord
    split
    · exact ChecksErrors.ok
    · rename_i error failed
      split
      · exact ChecksErrors.ok
      · exact ChecksErrors.error (checked failed)
  unfold processRegularRecord
  check_errors
  all_goals first
    | exact checkProtectedErrors hinv
    | (unfold processAlert; check_errors)
    | (unfold feedPlaintextClientHello checkHandshakeMessageBound; check_errors
       apply checkHandshakeErrors; exact hinv.noWriteKeys)
end

private theorem failureFromError_write {initial state : State} {error : Error}
    {pending : ByteArray} (prior : WriteEffect initial state pending)
    (checked : ErrorWrites state.writeKeys? error) :
    FinalWrite initial (failureFromError state error pending).state
      (failureFromError state error pending).wireBytes := by
  cases error <;> first
    | exact Ending.keep prior
    | exact Ending.keep (Record.Extends.trans prior checked)
    | exact ⟨state, prior, .inr rfl⟩

private theorem processRecords_write_error {initial state : State}
    {records : List Record.RawRecord} {plaintext wireBytes : ByteArray}
    {failure : Failure}
    (h : processRecords state records plaintext wireBytes = .error failure)
    (hinv : state.WellFormed) (prior : WriteEffect initial state wireBytes) :
    FinalWrite initial failure.state failure.wireBytes := by
  induction records generalizing state plaintext wireBytes with
  | nil => unfold processRecords at h; cases h
  | cons record rest ih =>
      unfold processRecords at h
      split at h
      · cases h
      · split at h
        · rename_i error failed
          cases h
          exact failureFromError_write prior (checkRecordErrors hinv failed)
        · rename_i stateN cleartext outbound hpr
          exact ih h (processRecord_wellFormed hpr hinv)
            (Record.Extends.trans prior (processRecord_write hpr hinv))

theorem feedWithFailure_write {initial : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure initial chunk = .ok out) (hinv : initial.WellFormed) :
    WriteEffect initial out.state out.wireBytes := by
  obtain ⟨_, _, _, hp⟩ := feedWithFailure_ok h
  obtain ⟨emitted, bytes, hw⟩ := processRecords_write hp hinv
  rw [bytes, ByteArray.empty_append]
  exact hw

/-- Every byte retained on failure belongs to the write trace, including any
terminal signing prefix, even if a peer alert has erased the final keys. -/
theorem feedWithFailure_write_error {initial : State} {chunk : ByteArray}
    {failure : Failure} (h : feedWithFailure initial chunk = .error failure)
    (hinv : initial.WellFormed) :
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
      exact processRecords_write_error hp hinv (Record.Extends.refl _)
    · rename_i result hp
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          obtain ⟨emitted, bytes, hw⟩ := processRecords_write hp hinv
          exact failureFromError_write (by rw [bytes, ByteArray.empty_append]; exact hw) True.intro

theorem feed_write {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out) (hinv : state.WellFormed) :
    WriteEffect state out.state out.wireBytes := by
  unfold feed at h
  cases hf : feedWithFailure state chunk with
  | error failure => rw [hf] at h; cases h
  | ok output =>
      rw [hf] at h
      simp only [Except.mapError] at h
      cases h
      exact feedWithFailure_write hf hinv

theorem step_write {state : State} {op : Op} {out : Output}
    (h : step state op = .ok out) (hinv : state.WellFormed) :
    FinalWrite state out.state out.wireBytes := by
  unfold step at h
  split at h
  · exact Ending.keep (feed_write h hinv)
  · exact Ending.keep (sealApplication_write h)
  · exact Ending.keep (closeNotify_write h)
  · exact sealFatalAlert_write h
  · exact Ending.keep (sendKeyUpdateResponse_write (requestKeyUpdate_ok h).2.2.2.1)

theorem run_write {ops : List Op} : ∀ {state : State} {out : Output},
    run state ops = .ok out → state.WellFormed → FinalWrite state out.state out.wireBytes := by
  induction ops with
  | nil =>
      intro state out h hinv
      unfold run at h; cases h; exact Ending.keep (Record.Extends.refl _)
  | cons op rest ih =>
      intro state out h hinv
      unfold run at h
      split at h
      · cases h
      · rename_i out1 hstep
        split at h
        · cases h
        · rename_i final hrun
          obtain ⟨mid, first, hend⟩ := step_write hstep hinv
          rcases hend with same | terminal
          · obtain ⟨last, tail, finalEq⟩ := ih hrun (step_wellFormed hstep hinv)
            cases h
            rw [same] at tail
            exact ⟨last, Record.Extends.trans first tail, finalEq⟩
          · rw [terminal] at hrun
            obtain ⟨rfl, rfl⟩ := run_after_terminate hrun
            cases h
            exact ⟨mid, by simpa using first, .inr rfl⟩

/-! ## Transition laws -/

/-- **Application data is protected only by an established connection whose
local write direction is open.** A peer `close_notify` does not close this
direction. -/
theorem sealApplication_connected {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out) :
    state.phase = .connected ∧ state.localClosed = false := by
  unfold sealApplication at h
  simp only [pure_bind] at h
  obtain ⟨hp, h⟩ := unless_ok h
  obtain ⟨hcl, h⟩ := if_throw_ok h
  exact ⟨phase_eq_of_beq hp, (Bool.or_eq_false_iff.mp hcl).1⟩

/-- **`close_notify` is sent only by an established connection.** -/
theorem closeNotify_connected {state : State} {out : Output}
    (h : closeNotify state = .ok out) : state.phase = .connected := by
  unfold closeNotify at h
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
  unfold feedWithFailure
  simp [live, hclosed]

/-! ### Inbound application data

The mirror of `sealApplication_connected`. Outbound, the engine refuses to
protect application data unless the connection is established; inbound, this is
the statement that the caller never *receives* application-data plaintext from
any other state. Both directions are needed: an engine that leaked pre-handshake
bytes to the caller would be just as broken as one that sent them.

The chain is one lemma per level, each in the combined form "either we were
already connected, or this level produced plaintext — then the successor state
is connected". The disjunction is what lets a single induction over a whole feed
work: `processRecords` accumulates plaintext across records, so a record that
delivers nothing must still carry the connectedness established by an earlier
one. -/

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
    · obtain ⟨_, h⟩ := if_throw_ok h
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

/-- Post-handshake messages do not leave `connected`: the only handshake
message the engine accepts there is a KeyUpdate, which changes epochs, not
phases. -/
private theorem processHandshakeBuffer_connected {state next : State}
    {wire : ByteArray} (h : processHandshakeBuffer state = .ok (next, wire))
    (hc : state.phase = .connected) : next.phase = .connected := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact hc
  · rename_i message rest htake
    simp only [pure_bind] at h
    split at h
    · rename_i hph
      have hph' : state.phase = Phase.waitingClientHello := hph
      rw [hc] at hph'; cases hph'
    · rename_i hph
      have hph' : state.phase = Phase.waitingSecondClientHello := hph
      rw [hc] at hph'; cases hph'
    · rename_i hph
      have hph' : state.phase = Phase.waitingClientFinished := hph
      rw [hc] at hph'; cases hph'
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        rw [acceptKeyUpdate_phase h]
        exact hc
      · cases h

/-- The delivery point: a protected record hands plaintext up only from the
`applicationData` branch, which refuses to run unless the phase is
`connected`. -/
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
  · cases h
    rcases hp with hc | hne
    · exact hc
    · exact absurd hne (by decide)
  · split at h
    · obtain ⟨hph, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := if_throw_ok h
      cases h
      exact phase_eq_of_beq hph
    · obtain ⟨_, h⟩ := if_throw_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
      obtain ⟨requested, hrequested, h⟩ := except_bind_ok_inv h
      obtain ⟨prepared, hprepared, h⟩ := except_bind_ok_inv h
      obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
      obtain ⟨stateH, wireH⟩ := pair
      cases h
      rcases hp with hc | hne
      · exact processHandshakeBuffer_connected hpb
          ((prepareClientFlight_frame hprepared).1.trans
            ((prepareRequestedClientFlight_frame hrequested).1.trans hc))
      · exact absurd hne (by decide)
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
      obtain ⟨stateA, wireA⟩ := pair
      cases h
      rcases hp with hc | hne
      · have hph := processAlert_phase hpa
        exact hph.trans hc
      · exact absurd hne (by decide)
    · cases h

private theorem processRecord_plaintext {state next : State}
    {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (hp : state.phase = .connected ∨ plain.isEmpty = false) :
    next.phase = .connected := by
  rcases processRecord_source h with h | ⟨outer, _, _, rfl, rfl, rfl⟩
  case inr =>
    rcases hp with hc | hne
    · exact hc
    · cases hne
  unfold processRegularRecord at h
  simp only [pure_bind] at h
  split at h
  · -- waitingClientHello: no plaintext is ever produced, and the phase is not
    -- `connected`, so both disjuncts are impossible.
    rename_i hph
    have hph' : state.phase = Phase.waitingClientHello := hph
    split at h <;>
      first
        | (obtain ⟨pair, _, h⟩ := except_bind_ok_inv h
           obtain ⟨stateP, wireP⟩ := pair
           cases h
           rcases hp with hc | hne
           · rw [hc] at hph'; cases hph'
           · exact absurd hne (by decide))
        | (obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨pair, _, h⟩ := except_bind_ok_inv h
           obtain ⟨stateA, wireA⟩ := pair
           cases h
           rcases hp with hc | hne
           · rw [hc] at hph'; cases hph'
           · exact absurd hne (by decide))
        | cases h
  · rename_i hph
    have hph' : state.phase = Phase.waitingSecondClientHello := hph
    split at h <;>
      first
        | (obtain ⟨pair, _, h⟩ := except_bind_ok_inv h
           obtain ⟨stateP, wireP⟩ := pair
           cases h
           rcases hp with hc | hne
           · rw [hc] at hph'; cases hph'
           · exact absurd hne (by decide))
        | (obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨_, h⟩ := if_throw_ok h
           cases h
           rcases hp with hc | hne
           · rw [hc] at hph'; cases hph'
           · exact absurd hne (by decide))
        | (obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨pair, _, h⟩ := except_bind_ok_inv h
           obtain ⟨stateA, wireA⟩ := pair
           cases h
           rcases hp with hc | hne
           · rw [hc] at hph'; cases hph'
           · exact absurd hne (by decide))
        | cases h
  · rename_i hph
    have hph' : state.phase = Phase.waitingClientFinished := hph
    split at h <;>
      first
        | (obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨_, h⟩ := if_throw_ok h
           cases h
           rcases hp with hc | hne
           · rw [hc] at hph'; cases hph'
           · exact absurd hne (by decide))
        | exact processProtectedRecord_plaintext h hp
        | cases h
  · rename_i hph
    have hph' : state.phase = Phase.connected := hph
    split at h <;>
      first
        | exact processProtectedRecord_plaintext h (.inl hph')
        | cases h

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
  obtain ⟨_, _, _, hp⟩ := feedWithFailure_ok h
  exact processRecords_plaintext hp (fun hemp => absurd hemp (by decide)) hne

/-- `feed` never leaves an established connection. -/
theorem feedWithFailure_connected {initial : State} {chunk : ByteArray}
    {out : Output} (h : feedWithFailure initial chunk = .ok out)
    (hc : initial.phase = .connected) : out.state.phase = .connected := by
  obtain ⟨_, _, _, hp⟩ := feedWithFailure_ok h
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
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  obtain ⟨_, h⟩ := if_throw_ok h
  obtain ⟨pair, hp, h⟩ := except_bind_ok_inv h
  obtain ⟨next, wire⟩ := pair
  cases h
  exact emitCloseNotify_phase hp

private theorem sealFatalAlert_phase {state : State} {description : UInt8}
    {out : Output} (h : sealFatalAlert state description = .ok out) :
    out.state.phase = state.phase := by
  rw [sealFatalAlert_terminated h]; rfl

private theorem sealApplication_plaintext {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out) :
    out.plaintext = ByteArray.empty := by
  unfold sealApplication at h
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

private theorem closeNotify_plaintext {state : State} {out : Output}
    (h : closeNotify state = .ok out) : out.plaintext = ByteArray.empty := by
  unfold closeNotify at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  obtain ⟨_, h⟩ := if_throw_ok h
  obtain ⟨pair, hp, h⟩ := except_bind_ok_inv h
  obtain ⟨next, wire⟩ := pair
  cases h
  rfl

private theorem sealFatalAlert_plaintext {state : State} {description : UInt8}
    {out : Output} (h : sealFatalAlert state description = .ok out) :
    out.plaintext = ByteArray.empty := by
  obtain ⟨sealed, hs, rfl⟩ := sealFatalAlert_ok h
  clear h
  have h := hs
  unfold sealAlert at h
  simp only [pure_bind] at h
  split at h
  · cases h
  · split at h
    · rename_i writeKeys hkeys
      obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
      obtain ⟨nextKeys, wire⟩ := sealed
      cases h
      rfl
    · rename_i hkeys
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨wire, _, h⟩ := except_bind_ok_inv h
      cases h
      rfl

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

/-- **HelloRetryRequest applies the RFC 8446 §4.4.1 synthetic transcript**: the
first ClientHello is replaced by `message_hash(CH1)` before the
HelloRetryRequest is appended. -/
theorem sendHelloRetryRequest_messageHash {state next : State}
    {message : Handshake.Message} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {wire : ByteArray}
    (h : sendHelloRetryRequest state message hello group = .ok (next, wire)) :
    ∃ retry messageHash,
      Handshake.encodeHelloRetryRequest hello.legacySessionId (retryGroup? hello group)
          state.suite.code state.retryCookie = .ok retry ∧
        Handshake.frame Handshake.messageHashType
            (state.suite.hash.digest message.encoded) = .ok messageHash ∧
        next.transcript = messageHash.encoded ++ retry.encoded ∧
        next.transcript = Handshake.messageHash state.suite.hash message.encoded ++ retry.encoded ∧
        next.retryHello? = some hello := by
  unfold sendHelloRetryRequest at h
  simp only [pure_bind] at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨retry, hretry, h⟩ := except_bind_ok_inv h
  obtain ⟨synthetic, hmh, h⟩ := except_bind_ok_inv h
  obtain ⟨retryWire, _, h⟩ := except_bind_ok_inv h
  obtain ⟨hashEq, messageHash, frame, encoded, _⟩ :=
    Handshake.checkedMessageHash_ok (liftHandshake_ok hmh)
  refine ⟨retry, messageHash, liftHandshake_ok hretry, frame, ?_⟩
  split at h
  · obtain ⟨ccsWire, _, h⟩ := except_bind_ok_inv h
    cases h
    exact ⟨congrArg (· ++ retry.encoded) encoded, congrArg (· ++ retry.encoded) hashEq, rfl⟩
  · cases h
    exact ⟨congrArg (· ++ retry.encoded) encoded, congrArg (· ++ retry.encoded) hashEq, rfl⟩

/-- **A KeyUpdate installs the structural §7.2 successor epoch**: the peer's
new read traffic secret is derived from the old one by the RFC update step, and
its record sequence number restarts at zero. This does not claim byte
inequality from an opaque, finite-output HKDF. -/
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

/-- A one-byte KeyUpdate carrying a request value other than 0 or 1 is an
`illegal_parameter`, rather than the `decode_error` used for framing and body
length failures. -/
theorem acceptKeyUpdate_invalid_request {state : State}
    {message : Handshake.Message}
    (htype : message.msgType = Handshake.keyUpdateType)
    (hsize : message.body.size = 1)
    (hrequest :
      Handshake.KeyUpdateRequest.ofUInt8? (message.body.get! 0) = none) :
    acceptKeyUpdate state message = .error (.illegalParameter
      s!"invalid KeyUpdate request value {message.body.get! 0}") := by
  unfold acceptKeyUpdate parseKeyUpdateForServer invalidKeyUpdateRequest
  simp [htype, hsize, hrequest]
  rfl

/-- The RFC 9846 sending-generation limit is inductive: a state at or below
`2^48 - 1` remains at or below it after accepting a KeyUpdate. -/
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

/-- At RFC 9846's `2^48 - 1` sending limit, a requested reciprocal KeyUpdate
is silently suppressed. The peer's read epoch has already advanced, but the
server emits no bytes and does not advance its sending counter. -/
theorem acceptKeyUpdate_at_sending_limit {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (hlimit : maxSendingKeyUpdates ≤ state.sendingKeyUpdates)
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    next.writeKeys? = state.writeKeys? ∧
      next.sendingKeyUpdates = state.sendingKeyUpdates ∧
      wire = ByteArray.empty := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨updatedReadKeys, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · simp only [] at h
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · change sendKeyUpdateResponse
        ({ state with readKeys? := some updatedReadKeys, peerKeyUpdatePending := false, consecutiveKeyUpdates := state.consecutiveKeyUpdates + 1 }) = .ok (next, wire) at h
      rw [sendKeyUpdateResponse_at_limit
        (state := { state with readKeys? := some updatedReadKeys, peerKeyUpdatePending := false, consecutiveKeyUpdates := state.consecutiveKeyUpdates + 1 }) hlimit] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- Every reciprocal KeyUpdate that actually emits a record increments the
sending counter exactly once, and the resulting count remains within the RFC
9846 limit. -/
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
        ({ state with readKeys? := some updatedReadKeys, peerKeyUpdatePending := false, consecutiveKeyUpdates := state.consecutiveKeyUpdates + 1 }) = .ok (next, wire) at h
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

/-! ## Write epochs from execution

A single feed can handle several KeyUpdates. A complete ClientHello can
install two different epochs. Replay the decoder and record loop, collecting
only installations, even if a new key happens to equal an old one. -/

/-- Recover both installations in the server flight. The handshake keys are
transient, so replay the actual handshake derivation. The returned application
keys may already have sealed a ticket. Restore their installation sequence
number, justified by `ticket_initial_keys` below. -/
private def flightInstalls (state : State) (transcriptPrefix shared early : ByteArray)
    (encoded : Except Error Handshake.Message) (next : State) : List Record.TrafficKeys :=
  match encoded with
  | .error _ => []
  | .ok serverHello =>
    let hash := state.suite.hash
    let handshake := TLS13.KeySchedule.handshakeSecretFor hash early shared (emptyTranscriptHash hash)
    let secret := TLS13.KeySchedule.deriveSecretFor hash handshake "s hs traffic"
      (hash.digest (transcriptPrefix ++ serverHello.encoded))
    match liftRecord (Record.deriveTrafficKeys secret state.suite), next.writeKeys? with
    | .ok hs, some app => [hs, { app with seq := 0 }]
    | _, _ => []

private def selectedInstalls (state : State) (hello : Handshake.ClientHello)
    (transcriptPrefix : ByteArray) (next : State) : List Record.TrafficKeys :=
  match next.groupSelected with
  | none => []
  | some group =>
    match keyExchange state hello group with
    | .error _ => []
    | .ok (serverPublic, shared) =>
      let beforeHello := if state.phase == .waitingSecondClientHello then state.transcript else .empty
      match selectResumption state hello beforeHello with
      | .error _ => []
      | .ok none =>
        flightInstalls state transcriptPrefix shared (TLS13.KeySchedule.earlySecretFor state.suite.hash)
          (liftHandshake (Handshake.encodeServerHello state.serverRandom hello.legacySessionId
            group serverPublic state.suite.code)) next
      | .ok (some selection) =>
        flightInstalls state transcriptPrefix shared selection.earlySecret
          (liftHandshake (Handshake.encodeServerHelloPsk state.serverRandom hello.legacySessionId
            group serverPublic state.suite.code selection.index)) next

private def helloInstalls (state : State) (message : Handshake.Message) (next : State) :
    List Record.TrafficKeys :=
  match next.phase, decodeClientHello message state.compatProfile with
  | .waitingClientFinished, .ok hello =>
    match state.phase with
    | .waitingClientHello =>
      match CipherSuite.select state.hasAesGcmHardware state.cipherSuites hello.cipherSuites with
      | none => []
      | some suite => selectedInstalls { state with suite } hello message.encoded next
    | .waitingSecondClientHello =>
      selectedInstalls state hello (state.transcript ++ message.encoded) next
    | _ => []
  | _, _ => []

/-- A reciprocal KeyUpdate advances the write generation exactly once.
Suppressed responses leave the generation unchanged. -/
private def updateInstalls (state next : State) : List Record.TrafficKeys :=
  if next.sendingKeyUpdates = state.sendingKeyUpdates then [] else next.writeKeys?.toList

private def handshakeInstalls (state next : State) : List Record.TrafficKeys :=
  match state.phase with
  | .waitingClientHello | .waitingSecondClientHello =>
    match takeHandshake? state.handshakeBuffer.front (certificateBound state) with
    | .ok (some (message, _)) => helloInstalls { state with handshakeBuffer := {} } message next
    | _ => []
  | _ => updateInstalls state next

private def recordInstalls (state : State) (record : Record.RawRecord) (next : State) :
    List Record.TrafficKeys :=
  match record.contentType with
  | .handshake =>
    handshakeInstalls { state with handshakeBuffer := state.handshakeBuffer.push record.fragment } next
  | _ => updateInstalls state next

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
  let (decoder, records) := framedPrefix state chunk
  replayRecords observe { state with decoder } records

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
  replayFeed recordInstalls state chunk

private def proactiveInstalls (state : State) (peer : Bool) : List Record.TrafficKeys :=
  match requestKeyUpdate state peer with
  | .ok out => updateInstalls state out.state
  | .error _ => []

def stepInstalls (state : State) (op : Op) : List Record.TrafficKeys :=
  replayStep recordInstalls proactiveInstalls state op

/-- Every newly installed write epoch in order, excluding any existing keys. -/
def runInstalls (state : State) (ops : List Op) : List Record.TrafficKeys :=
  replayRun recordInstalls proactiveInstalls state ops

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
    have head : replayStep recordInstalls proactiveInstalls state op = [] := by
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

The laws below tie the server's actual key installations to the specification in
`TLS13.KeySchedule.Spec`: at each transition, the epoch secrets the engine
stores are the specification's, derived from the right parent secret, under the
right label, over the right transcript.

As everywhere else, this is *structural* refinement. It is stated for an
arbitrary `Spec.Hkdf` the HACL\* bindings implement, so it says nothing about
what HKDF computes — only that the engine applies it in the RFC's shape. The
empirical half is `Test/HaclKat.lean`'s RFC 8448 vectors; if the two ever
disagree, the vectors are right. -/

open TLS13.KeySchedule

/-- Successful server exports have the negotiated RFC 8446 §7.5 derivation
and satisfy the connection, output, label and context bounds. -/
theorem exportKeyingMaterial_spec {H : Spec.Hkdf}
    {state : State} (hi : ImplementsFor state.suite.hash H)
    {label : String} {length : Nat} {context : Option ByteArray} {out : ByteArray}
    (h : exportKeyingMaterial state label length context = .ok out) :
    state.phase = .connected ∧
    state.closed = false ∧
    (context.getD ByteArray.empty).size ≤ UInt32.size - 1 ∧
    TLS13.KeySchedule.validExporterLabel label = true ∧
    length ≤ TLS13.KeySchedule.maxExporterLength state.suite.hash ∧
    out.size = length ∧
    ∃ secret, state.exporterMasterSecret? = some secret ∧
      secret.size = state.suite.hash.length ∧
      out = Spec.exporter H secret label.toUTF8
        (state.suite.hash.digest ByteArray.empty) (state.suite.hash.digest (context.getD ByteArray.empty)) length := by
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
        have hphase : state.phase = .connected := phase_eq_of_beq hconn
        have hclosed : state.closed = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hnotclosed)).1
        refine ⟨hphase, hclosed, hctx, hlbl', hlen', hout, secret, rfl, hsec, ?_⟩
        simpa [emptyTranscriptHash] using heq
      · cases h

/-- A fatal alert clears the stored secret in both plaintext and protected phases. -/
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

/-- Both emitted server flights retain the selected suite and publish its wire
identifier. The retry flight does not choose another suite. -/
theorem sendHelloRetryRequest_suite {state next : State} {message : Handshake.Message}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup} {wire : ByteArray}
    (called : sendHelloRetryRequest state message hello group = .ok (next, wire)) :
    next.suite = state.suite ∧ next.cipherSuiteSelected = some state.suite.code := by
  unfold sendHelloRetryRequest at called
  simp only [pure_bind] at called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  split at called
  · obtain ⟨_, _, called⟩ := except_bind_ok_inv called
    cases called
    exact ⟨rfl, rfl⟩
  · cases called
    exact ⟨rfl, rfl⟩

theorem completeClientHello_suite {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (called : completeClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    next.suite = state.suite ∧ next.cipherSuiteSelected = some state.suite.code := by
  unfold completeClientHello at called
  simp only [pure_bind] at called
  obtain ⟨⟨_, _⟩, _, called⟩ := except_bind_ok_inv called
  unfold completeCertificateFlight at called
  dsimp only at called
  simp only [pure_bind] at called
  obtain ⟨_, called⟩ := unless_ok called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, called⟩ := unless_ok called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  split at called
  case h_2 => cases called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  split at called
  case h_2 => cases called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨⟨_, _⟩, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  split at called
  · obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, called⟩ := except_bind_ok_inv called
    cases called
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, called⟩ := except_bind_ok_inv called
    obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, called⟩ := except_bind_ok_inv called
    cases called
    exact ⟨rfl, rfl⟩

/-- A retry keeps the same private signing material for the eventual flight.
It has not invoked the signing operation. -/
theorem sendHelloRetryRequest_signing_preserved {state next : State}
    {message : Handshake.Message} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {wire : ByteArray}
    (called : sendHelloRetryRequest state message hello group = .ok (next, wire)) :
    next.signingKey = state.signingKey ∧ next.signingEntropy = state.signingEntropy ∧
      next.signatureSchemeSelected = state.signatureSchemeSelected := by
  unfold sendHelloRetryRequest at called
  simp only [pure_bind] at called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  split at called
  · obtain ⟨_, _, called⟩ := except_bind_ok_inv called
    cases called
    exact ⟨rfl, rfl, rfl⟩
  · cases called
    exact ⟨rfl, rfl, rfl⟩

/-- A successful signed flight removes the private key and one-use signing
entropy from the retained state, while retaining a public signature scheme. -/
theorem completeClientHello_signing_erased {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix wire : ByteArray}
    (called : completeClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    next.signingKey = none ∧ next.signingEntropy = {} ∧
      next.signatureSchemeSelected.isSome = true := by
  unfold completeClientHello at called
  simp only [pure_bind] at called
  obtain ⟨⟨_, _⟩, _, called⟩ := except_bind_ok_inv called
  unfold completeCertificateFlight at called
  dsimp only at called
  simp only [pure_bind] at called
  obtain ⟨_, called⟩ := unless_ok called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, called⟩ := unless_ok called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  split at called
  case h_2 => cases called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  split at called
  case h_2 => cases called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨⟨_, _⟩, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  split at called
  · obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, called⟩ := except_bind_ok_inv called
    cases called
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, called⟩ := except_bind_ok_inv called
    obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, called⟩ := except_bind_ok_inv called
    cases called
    exact ⟨rfl, rfl, rfl⟩

theorem completeClientHello_signature_offered {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix wire : ByteArray}
    (called : completeClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    ∃ scheme, next.signatureSchemeSelected = some scheme ∧
      hello.signatureAlgorithms.contains scheme.code = true := by
  unfold completeClientHello at called
  simp only [pure_bind] at called
  obtain ⟨⟨_, _⟩, _, called⟩ := except_bind_ok_inv called
  unfold completeCertificateFlight at called
  dsimp only at called
  simp only [pure_bind] at called
  obtain ⟨_, called⟩ := unless_ok called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, called⟩ := unless_ok called
  obtain ⟨scheme, checked, called⟩ := except_bind_ok_inv called
  have offered : hello.signatureAlgorithms.contains scheme.code = true := by
    unfold checkSignatureOffer at checked
    obtain ⟨_, checked⟩ := unless_ok checked
    split at checked
    case h_2 => cases checked
    split at checked
    case h_2 => cases checked
    cases checked
    exact Signing.compatibleOffers_subset (Signing.selectScheme_offered ‹_›)
  split at called
  case h_2 => cases called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  split at called
  case h_2 => cases called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  obtain ⟨⟨_, _⟩, _, called⟩ := except_bind_ok_inv called
  obtain ⟨_, _, called⟩ := except_bind_ok_inv called
  split at called
  · obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, called⟩ := except_bind_ok_inv called
    cases called
    exact ⟨scheme, rfl, offered⟩
  · obtain ⟨_, _, called⟩ := except_bind_ok_inv called
    obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, called⟩ := except_bind_ok_inv called
    cases called
    exact ⟨scheme, rfl, offered⟩

/-- **Answering a ClientHello installs the RFC 8446 §7.1 epochs.** There is an
(EC)DHE 32-byte shared secret and a server flight — ServerHello,
EncryptedExtensions, Certificate, CertificateVerify, Finished — such that, for
any key-schedule inputs with no PSK, that shared secret, and the transcript
hashes of exactly those two message sequences, the epochs the server installs
are the specification's:

* the read epoch is `client_handshake_traffic_secret`, over
  ClientHello…ServerHello;
* the write epoch is already `server_application_traffic_secret_0` — the server
  installs it in this same step, having just sealed its flight under the
  handshake epoch — over ClientHello…server Finished;
* the retained client application epoch is
  `client_application_traffic_secret_0`, over the same transcript;
* and the client Finished the server will demand is HMAC-keyed by §4.4.4's
  `finished_key` of the **client handshake** traffic secret, over the
  ClientHello…server Finished transcript.

Note which transcript goes where: the `"derived"` steps feeding the Handshake
and Master Secrets bind the **empty** message sequence, the handshake-traffic
secrets bind ClientHello…ServerHello, and the application-traffic secrets bind
the longer ClientHello…server Finished sequence. -/
theorem completeClientHello_keySchedule {H : Spec.Hkdf}
    {state next : State} (hi : ImplementsFor state.suite.hash H) {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (h : completeClientHello state hello group transcriptPrefix = .ok (next, wire)) :
    ∃ (ecdhe requestBytes : ByteArray) (serverHello encryptedExtensions certificate certVerify
        serverFinished : Handshake.Message),
      ecdhe.size = group.sharedBytes ∧
      ∀ inp : Spec.Inputs,
        inp.psk = zerosFor state.suite.hash →
        inp.ecdhe = ecdhe →
        inp.hash .empty = state.suite.hash.digest ByteArray.empty →
        inp.hash .serverHello =
          state.suite.hash.digest (transcriptPrefix ++ serverHello.encoded) →
        inp.hash .serverFinished =
          state.suite.hash.digest (transcriptPrefix ++ serverHello.encoded ++
            encryptedExtensions.encoded ++ requestBytes ++ certificate.encoded ++ certVerify.encoded ++
            serverFinished.encoded) →
        (∃ rk, next.readKeys? = some rk ∧
          Record.TrafficKeys.DerivedFrom H rk (Spec.derived H inp .cHsTraffic)) ∧
        (∃ wk, next.writeKeys? = some wk ∧
          Record.TrafficKeys.ProtectsWith H wk (Spec.derived H inp .sApTraffic)) ∧
        (∃ ck, next.clientApplicationKeys? = some ck ∧
          Record.TrafficKeys.DerivedFrom H ck (Spec.derived H inp .cApTraffic)) ∧
        next.expectedClientFinished? =
          some (state.suite.hash.hmac
            (Spec.finishedKey H (Spec.derived H inp .cHsTraffic))
            (inp.hash .serverFinished)) := by
  unfold completeClientHello at h
  simp only [pure_bind] at h
  obtain ⟨exchanged, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverPublic, sharedSecret⟩ := exchanged
  unfold completeCertificateFlight at h
  dsimp only at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨hsize, h⟩ := unless_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  case h_2 => cases h
  obtain ⟨serverHello, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverWriteKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientReadKeys, hcrk, h⟩ := except_bind_ok_inv h
  obtain ⟨encryptedExtensions, _, h⟩ := except_bind_ok_inv h
  obtain ⟨requestBytes, _, h⟩ := except_bind_ok_inv h
  obtain ⟨certificate, _, h⟩ := except_bind_ok_inv h
  split at h
  case h_2 => cases h
  obtain ⟨signature, _, h⟩ := except_bind_ok_inv h
  obtain ⟨certVerify, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, hsak, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, hcak, h⟩ := except_bind_ok_inv h
  obtain ⟨flightSealed, _, h⟩ := except_bind_ok_inv h
  obtain ⟨flightKeys, sealedFlight⟩ := flightSealed
  obtain ⟨serverHelloWire, _, h⟩ := except_bind_ok_inv h
  have hderiv : ∀ inp : Spec.Inputs,
      inp.psk = zerosFor state.suite.hash → inp.ecdhe = sharedSecret →
      inp.hash .empty = state.suite.hash.digest ByteArray.empty →
      inp.hash .serverHello = state.suite.hash.digest (transcriptPrefix ++ serverHello.encoded) →
      inp.hash .serverFinished =
        state.suite.hash.digest (transcriptPrefix ++ serverHello.encoded ++
          encryptedExtensions.encoded ++ requestBytes ++ certificate.encoded ++ certVerify.encoded ++
          serverFinished.encoded) →
      Record.TrafficKeys.DerivedFrom H clientReadKeys (Spec.derived H inp .cHsTraffic) ∧
      Record.TrafficKeys.DerivedFrom H serverApplicationKeys
        (Spec.derived H inp .sApTraffic) ∧
      Record.TrafficKeys.DerivedFrom H clientApplicationKeys
        (Spec.derived H inp .cApTraffic) ∧
      finishedVerifyData
          (deriveSecretFor state.suite.hash (handshakeSecretFor state.suite.hash (earlySecretFor state.suite.hash) sharedSecret
            (state.suite.hash.digest ByteArray.empty)) "c hs traffic"
            (state.suite.hash.digest (transcriptPrefix ++ serverHello.encoded)))
          (state.suite.hash.digest (transcriptPrefix ++ serverHello.encoded ++
            encryptedExtensions.encoded ++ requestBytes ++ certificate.encoded ++ certVerify.encoded ++
            serverFinished.encoded)) state.suite.hash =
        state.suite.hash.hmac (Spec.finishedKey H (Spec.derived H inp .cHsTraffic))
          (inp.hash .serverFinished) := by
    intro inp hpsk hecdhe hempty hsh hfin
    have hhs := handshakeSecretFor_node_spec hi inp hpsk hecdhe hempty
    have hchs := deriveSecretFor_node_spec hi inp .cHsTraffic hhs hsh
    have hms := masterSecretFor_node_spec hi inp hhs hempty
    have hsap := deriveSecretFor_node_spec hi inp .sApTraffic hms hfin
    have hcap := deriveSecretFor_node_spec hi inp .cApTraffic hms hfin
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hchs]; exact Record.deriveTrafficKeys_spec hi (liftRecord_ok hcrk)
    · rw [← hsap]; exact Record.deriveTrafficKeys_spec hi (liftRecord_ok hsak)
    · rw [← hcap]; exact Record.deriveTrafficKeys_spec hi (liftRecord_ok hcak)
    · refine Eq.trans (finishedVerifyData_spec hi _ _) ?_
      rw [← hfin]
      exact congrArg
        (fun s => state.suite.hash.hmac (Spec.finishedKey H s) (inp.hash .serverFinished))
        hchs
  refine ⟨sharedSecret, requestBytes, serverHello, encryptedExtensions, certificate, certVerify,
    serverFinished, eq_of_beq hsize, fun inp h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨a, b, c, d⟩ := hderiv inp h1 h2 h3 h4 h5
  split at h
  · obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, h⟩ := except_bind_ok_inv h
    cases h
    exact ⟨⟨_, rfl, a⟩, ⟨_, rfl, issueTicketFlight_protects hticket b.protectsWith⟩, ⟨_, rfl, c⟩, congrArg some d⟩
  · obtain ⟨ccsWire, _, h⟩ := except_bind_ok_inv h
    obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, h⟩ := except_bind_ok_inv h
    cases h
    exact ⟨⟨_, rfl, a⟩, ⟨_, rfl, issueTicketFlight_protects hticket b.protectsWith⟩, ⟨_, rfl, c⟩, congrArg some d⟩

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
  obtain ⟨update, _, h⟩ := except_bind_ok_inv h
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

Both server flights derive `server_handshake_traffic_secret` and then
`server_application_traffic_secret_0` under RFC 8446 §7.1. Each reciprocal
KeyUpdate advances the latter under `"traffic upd"`. The epoch descriptors form
a strictly increasing schedule trace (`Record.Epoch.Lt`).

`run_nonce_trace_spec` fixes the traffic secrets, AEAD keys and IVs to the
same installation list. Each key and IV is derived from that epoch's traffic
secret under the selected suite. Distinct schedule nodes can yield the same
fixed-size AEAD key, so the non-repetition result requires distinct concrete
keys in this particular run. -/

/-- **Which node of the key schedule a server's write state is in.** `none`
before the first epoch is installed; otherwise the §7.1 derivation the write
traffic secret came from, plus the number of §7.2 KeyUpdates since.

Both server flights store `server_application_traffic_secret_0` in the state.
The earlier `"s hs traffic"` epoch is used inside that transition and appears
in `runWriteEpochs` even though it is absent from the returned state. -/
def State.WriteEpoch (H : CipherSuite → Spec.Hkdf) (state : State) (o : Option Record.Epoch) : Prop :=
  Record.EpochOf H o state.writeKeys? ∧
    ∀ e, o = some e → e.label = Spec.Label.sApTraffic

theorem State.WriteEpoch.valid {H : CipherSuite → Spec.Hkdf} {state : State}
    {o : Option Record.Epoch} (h : state.WriteEpoch H o) :
    ∀ e, o = some e → e.Valid := by
  intro e he
  show e.label ≠ Spec.Label.trafficUpd
  rw [h.2 e he]
  intro hc
  cases hc

/-- A step accounts for every installation regardless of the initial keys.
Given an initial schedule node it also certifies the schedule of each new
epoch traversed by the step. -/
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

/-- A step that protects records but installs no epoch. -/
theorem SpecEffect.within {H : CipherSuite → Spec.Hkdf} {before after : State}
    {wire : ByteArray} (hx : Record.WithinEpoch H before.writeKeys? after.writeKeys? wire) :
    SpecEffect H before after wire [] := by
  refine ⟨hx.traced, ?_⟩
  intro o ho
  obtain ⟨ha, hs⟩ := hx.apply ho.1
  exact ⟨o, ⟨ha, ho.2⟩, hs⟩

/-- Prefix a step with a state change that leaves the write keys alone. -/
theorem SpecEffect.of_eq {H : CipherSuite → Spec.Hkdf} {a b c : State}
    {wire : ByteArray} {installed : List Record.TrafficKeys}
    (h : SpecEffect H b c wire installed)
    (hw : b.writeKeys? = a.writeKeys?) : SpecEffect H a c wire installed := by
  refine ⟨by rw [← hw]; exact h.traced, ?_⟩
  intro o ho
  have ho' : b.WriteEpoch H o := ⟨by rw [hw]; exact ho.1, ho.2⟩
  obtain ⟨o', ho'', hx⟩ := h.refines o ho'
  rw [hw] at hx
  exact ⟨o', ho'', hx⟩

theorem sealApplication_epochs {H : CipherSuite → Spec.Hkdf} {state : State} {plaintext : ByteArray}
    {out : Output} (h : sealApplication state plaintext = .ok out) :
    SpecEffect H state out.state out.wireBytes [] := by
  rcases sealApplication_seals h with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, hk, hs, rfl, _, he⟩
  · exact SpecEffect.within (Record.WithinEpoch.refl _)
  · refine SpecEffect.within ?_
    rw [hk]
    exact (Record.WithinEpoch.of_seal hs).trans (he H)

private theorem emitCloseNotify_epochs {H : CipherSuite → Spec.Hkdf} {state next : State}
    {wire : ByteArray} (h : emitCloseNotify state = .ok (next, wire)) :
    SpecEffect H state next wire [] := by
  unfold emitCloseNotify at h
  split at h
  · cases h; exact SpecEffect.within (Record.WithinEpoch.refl _)
  · obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨sealedKeys, wireBytes⟩ := sealed
    cases h
    refine SpecEffect.within ?_
    show Record.WithinEpoch H state.writeKeys? (some sealedKeys) wire
    rw [requireWriteKeys_ok hk]
    exact Record.WithinEpoch.of_seal (liftRecord_ok hs)

theorem closeNotify_epochs {H : CipherSuite → Spec.Hkdf} {state : State} {out : Output}
    (h : closeNotify state = .ok out) : SpecEffect H state out.state out.wireBytes [] := by
  unfold closeNotify at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  obtain ⟨_, h⟩ := if_throw_ok h
  obtain ⟨pair, hp, h⟩ := except_bind_ok_inv h
  obtain ⟨next, wire⟩ := pair
  cases h
  exact emitCloseNotify_epochs hp

private theorem sealAlert_epochs {H : CipherSuite → Spec.Hkdf} {state : State} {description : UInt8}
    {out : Output} (h : sealAlert state description = .ok out) :
    SpecEffect H state out.state out.wireBytes [] := by
  unfold sealAlert at h
  simp only [pure_bind] at h
  split at h
  · cases h
  · split at h
    · rename_i writeKeys hkeys
      obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
      obtain ⟨nextKeys, wire⟩ := sealed
      cases h
      refine SpecEffect.within ?_
      show Record.WithinEpoch H state.writeKeys? (some nextKeys) wire
      rw [hkeys]
      exact Record.WithinEpoch.of_seal (liftRecord_ok hs)
    · rename_i hkeys
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨wire, encoded, h⟩ := except_bind_ok_inv h
      cases h
      refine SpecEffect.within ?_
      show Record.WithinEpoch H state.writeKeys? state.writeKeys? wire
      rw [hkeys]
      exact Record.WithinEpoch.plain (.alert (liftRecord_ok encoded))

theorem sealFatalAlert_epochs {H : CipherSuite → Spec.Hkdf} {state : State} {description : UInt8}
    {out : Output} (h : sealFatalAlert state description = .ok out) :
    Ending (fun last => SpecEffect H state last out.wireBytes []) out.state := by
  obtain ⟨sealed, hs, rfl⟩ := sealFatalAlert_ok h
  exact ⟨sealed.state, sealAlert_epochs hs, .inr rfl⟩

private theorem SpecEffect.unchanged {H : CipherSuite → Spec.Hkdf} {state next : State}
    (keys : next.writeKeys? = state.writeKeys?)
    (counter : next.sendingKeyUpdates = state.sendingKeyUpdates) :
    SpecEffect H state next .empty (updateInstalls state next) := by
  simp only [updateInstalls, counter, ↓reduceIte]
  exact SpecEffect.within (by rw [keys]; exact Record.WithinEpoch.refl _)

private theorem processAlert_epochs {H : CipherSuite → Spec.Hkdf} {state next : State}
    {fragment : ByteArray} {duringHandshake : Bool} {wire : ByteArray}
    (h : processAlert state fragment duringHandshake = .ok (next, wire)) :
    SpecEffect H state next wire (updateInstalls state next) := by
  unfold processAlert at h
  simp only [pure_bind] at h
  split at h
  case isFalse => cases h
  split at h
  · split at h
    · cases h
    · cases h
      exact SpecEffect.unchanged rfl rfl
  · split at h
    · obtain ⟨_, h⟩ := if_throw_ok h
      cases h
      exact SpecEffect.unchanged rfl rfl
    · cases h

/-- **A KeyUpdate response moves the write side to the §7.2 successor epoch.**
The reciprocal KeyUpdate is sealed under the old epoch, and only then is the
traffic secret rolled forward to `HKDF-Expand-Label(old, "traffic upd", "", Hash.length)`
— a strictly later node of the schedule. -/
private theorem sendKeyUpdateResponse_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {wire : ByteArray}
    {request : Handshake.KeyUpdateRequest}
    (h : sendKeyUpdateResponse state request = .ok (next, wire)) :
    SpecEffect H state next wire (updateInstalls state next) := by
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
    obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
    obtain ⟨advancedKeys, wireBytes⟩ := sealed
    obtain ⟨updatedKeys, hu, h⟩ := except_bind_ok_inv h
    cases h
    have hw : state.writeKeys? = some keys := requireWriteKeys_ok hk
    change SpecEffect H _ _ _ (if state.sendingKeyUpdates + 1 = state.sendingKeyUpdates then []
      else [updatedKeys])
    rw [ite_eq_right (Nat.succ_ne_self _)]
    constructor
    · rw [hw, ← ByteArray.append_empty (b := wire)]
      exact (Record.Traced.of_seal (liftRecord_ok hs)).trans
        (Record.Traced.rekey advancedKeys updatedKeys)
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
    · rw [hw]
      rw [← show wire ++ ByteArray.empty = wire from ByteArray.append_empty]
      exact (Record.SpecExtends.of_seal (liftRecord_ok hs)).trans
        (Record.SpecExtends.rekey hadv (ho.valid e rfl) (Record.Epoch.lt_next e)
          (Record.protects_update hi (liftRecord_ok hu)))
  · cases h
    exact SpecEffect.unchanged rfl rfl

private theorem acceptKeyUpdate_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    SpecEffect H state next wire (updateInstalls state next) := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h
    exact SpecEffect.unchanged rfl rfl
  · simp only [] at h
    split at h
    · cases h
      exact SpecEffect.unchanged rfl rfl
    · have hw := sendKeyUpdateResponse_epochs hi h
      exact SpecEffect.of_eq hw rfl

private theorem freshFlight_epochs {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {state : State}
    (hnone : state.writeKeys? = none) :
    ∀ (p₁ c₁ p₂ c₂ : ByteArray) (swk sak fk finalKeys : Record.TrafficKeys)
      (n : State) {initial flight ticket : ByteArray},
      Record.deriveTrafficKeys
        (TLS13.KeySchedule.deriveSecretFor state.suite.hash p₁ "s hs traffic" c₁) state.suite = .ok swk →
      Record.deriveTrafficKeys
        (TLS13.KeySchedule.deriveSecretFor state.suite.hash p₂ "s ap traffic" c₂) state.suite = .ok sak →
      Record.SpecExtends H none none none none initial [] →
      Record.WithinEpoch H (some swk) (some fk) flight →
      Record.WithinEpoch H (some sak) (some finalKeys) ticket →
      n.writeKeys? = some finalKeys →
      SpecEffect H state n (initial ++ flight ++ ticket) [swk, sak] := by
    intro p₁ c₁ p₂ c₂ swk sak fk finalKeys n initial flight ticket hd₁ hd₂ hprefix hfl hticket hwk
    have hswk' : swk.secret = (⟨p₁, .sHsTraffic, c₁, 0, state.suite⟩ : Record.Epoch).secret H :=
      (Record.deriveTrafficKeys_spec (hi state.suite) hd₁).secret_eq.trans
        (TLS13.KeySchedule.deriveSecretFor_spec (hi state.suite) p₁ .sHsTraffic c₁)
    have hstep := hfl.apply (Record.EpochOf.intro hswk' (Record.deriveTrafficKeys_suite hd₁))
    have hlt : (⟨p₁, Spec.Label.sHsTraffic, c₁, 0, state.suite⟩ : Record.Epoch).Lt
        ⟨p₂, Spec.Label.sApTraffic, c₂, 0, state.suite⟩ :=
      Or.inl (by exact (by decide : (1 : Nat) < 2))
    have appEpoch : Record.EpochOf H (some ⟨p₂, .sApTraffic, c₂, 0, state.suite⟩) (some sak) :=
      Record.EpochOf.intro
        ((Record.deriveTrafficKeys_spec (hi state.suite) hd₂).secret_eq.trans
          (TLS13.KeySchedule.deriveSecretFor_spec (hi state.suite) p₂ .sApTraffic c₂))
        (Record.deriveTrafficKeys_suite hd₂)
    have ticketStep := hticket.apply appEpoch
    have installed := (Record.SpecExtends.install (Record.protects_derive hi hd₁)).trans hstep.2
    have rekeyed := (Record.SpecExtends.rekey (Record.EpochOf.secret_eq hstep.1)
      (by intro hc; cases hc) hlt (Record.protects_derive hi hd₂)).trans ticketStep.2
    rw [ByteArray.empty_append] at installed rekeyed
    have flightStep := (hprefix.trans installed).trans rekeyed
    refine ⟨by rw [hnone, hwk]; exact flightStep.traced, ?_⟩
    intro o ho
    have ho' : o = none := Record.EpochOf.none_inv (by rw [← hnone]; exact ho.1)
    subst ho'
    refine ⟨some ⟨p₂, .sApTraffic, c₂, 0, state.suite⟩, ⟨?_, fun e he => by cases he; rfl⟩, ?_⟩
    · rw [hwk]
      exact ticketStep.1
    · rw [hnone, hwk]
      exact flightStep

private theorem ticket_initial_keys {suite : CipherSuite} {secret : ByteArray}
    {state : State} {hello : Handshake.ClientHello} {master transcript expected : ByteArray}
    {initial finalKeys : Record.TrafficKeys} {wire : ByteArray}
    (derived : Record.deriveTrafficKeys secret suite = .ok initial)
    (issued : issueTicketFlight state hello master transcript expected initial = .ok (finalKeys, wire)) :
    { finalKeys with seq := 0 } = initial := by
  obtain ⟨hs, hk, hiv, hsu⟩ := issueTicketFlight_fields issued
  have hseq := Record.seq_deriveTrafficKeys derived
  rw [hs, hk, hiv, hsu, ← hseq]

/-- **The server's flight installs the connection's first two epochs, in the
schedule's order.** The flight is protected under `"s hs traffic"`, and the
epoch the state keeps is `"s ap traffic"` — a strictly later node
(`Spec.Label.stage`). That the server held no epoch beforehand is the
`waitingClientHello` clause of `State.WellFormed`, and it is what rules out an
epoch being revisited here. -/
private theorem completeClientHello_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (h : completeClientHello state hello group transcriptPrefix = .ok (next, wire))
    {serverPublic sharedSecret : ByteArray}
    (exchanged : SelectedExchange state hello group serverPublic sharedSecret)
    (hnone : state.writeKeys? = none) :
    next.phase = .waitingClientFinished ∧ next.groupSelected = some group ∧
    SpecEffect H state next wire (flightInstalls state transcriptPrefix sharedSecret
      (TLS13.KeySchedule.earlySecretFor state.suite.hash)
      (liftHandshake (Handshake.encodeServerHello state.serverRandom hello.legacySessionId
        group serverPublic state.suite.code)) next) := by
  unfold SelectedExchange at exchanged
  unfold completeClientHello at h
  rw [exchanged] at h
  simp only [bind, Except.bind] at h
  unfold completeCertificateFlight at h
  dsimp only at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  case h_2 => cases h
  obtain ⟨serverHello, encoded, h⟩ := except_bind_ok_inv h
  obtain ⟨serverWriteKeys, hswk, h⟩ := except_bind_ok_inv h
  obtain ⟨clientReadKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨encryptedExtensions, _, h⟩ := except_bind_ok_inv h
  obtain ⟨requestBytes, _, h⟩ := except_bind_ok_inv h
  obtain ⟨certificate, _, h⟩ := except_bind_ok_inv h
  split at h
  case h_2 => cases h
  obtain ⟨signature, _, h⟩ := except_bind_ok_inv h
  obtain ⟨certVerify, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, hsak, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨flightSealed, hflight, h⟩ := except_bind_ok_inv h
  obtain ⟨flightKeys, sealedFlight⟩ := flightSealed
  obtain ⟨serverHelloWire, hh, h⟩ := except_bind_ok_inv h
  have hhello := Record.SpecExtends.plain (H := H) (o := none)
    (.handshake (liftRecord_ok hh))
  split at h
  · obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, h⟩ := except_bind_ok_inv h
    cases h
    refine ⟨rfl, rfl, ?_⟩
    simp only [flightInstalls, encoded, hswk, ticket_initial_keys (liftRecord_ok hsak) hticket]
    exact freshFlight_epochs hi hnone _ _ _ _ _ _ _ _ _ (liftRecord_ok hswk) (liftRecord_ok hsak)
      (hhello.trans (.refl _ _)) (sealHandshakeFlight_within hflight)
      (issueTicketFlight_within hticket) rfl
  · obtain ⟨ccsWire, hccs, h⟩ := except_bind_ok_inv h
    obtain ⟨⟨ticketKeys, ticketWire⟩, hticket, h⟩ := except_bind_ok_inv h
    cases h
    refine ⟨rfl, rfl, ?_⟩
    simp only [flightInstalls, encoded, hswk, ticket_initial_keys (liftRecord_ok hsak) hticket]
    exact freshFlight_epochs hi hnone _ _ _ _ _ _ _ _ _ (liftRecord_ok hswk) (liftRecord_ok hsak)
      (hhello.trans (.plain (.of_ccs (liftRecord_ok hccs)))) (sealHandshakeFlight_within hflight)
      (issueTicketFlight_within hticket) rfl

private theorem completeResumedClientHello_epochs {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup}
    {transcriptPrefix serverPublic sharedSecret wire : ByteArray} {selection : SessionTicket.Selection}
    (h : completeResumedClientHello state hello group transcriptPrefix serverPublic sharedSecret selection =
      .ok (next, wire)) (hnone : state.writeKeys? = none) :
    next.phase = .waitingClientFinished ∧ next.groupSelected = some group ∧
    SpecEffect H state next wire (flightInstalls state transcriptPrefix sharedSecret
      selection.earlySecret (liftHandshake (Handshake.encodeServerHelloPsk state.serverRandom
        hello.legacySessionId group serverPublic state.suite.code selection.index)) next) := by
  unfold completeResumedClientHello at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨serverHello, encoded, h⟩ := except_bind_ok_inv h
  obtain ⟨serverWriteKeys, hswk, h⟩ := except_bind_ok_inv h
  obtain ⟨clientReadKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨encryptedExtensions, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, hsak, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨⟨flightKeys, sealedFlight⟩, hflight, h⟩ := except_bind_ok_inv h
  obtain ⟨helloWire, hh, h⟩ := except_bind_ok_inv h
  have hhello := Record.SpecExtends.plain (H := H) (o := none)
    (.handshake (liftRecord_ok hh))
  split at h
  · obtain ⟨ccsWire, hccs, h⟩ := except_bind_ok_inv h
    obtain ⟨⟨ticketKeys, ticketWire⟩, issued, h⟩ := except_bind_ok_inv h
    cases h
    refine ⟨rfl, rfl, ?_⟩
    simp only [flightInstalls, encoded, hswk, ticket_initial_keys (liftRecord_ok hsak) issued]
    exact freshFlight_epochs hi hnone _ _ _ _ _ _ _ _ _ (liftRecord_ok hswk) (liftRecord_ok hsak)
      (hhello.trans (.plain (.of_ccs (liftRecord_ok hccs)))) (sealHandshakeFlight_within hflight)
      (issueTicketFlight_within issued) rfl
  · obtain ⟨⟨ticketKeys, ticketWire⟩, issued, h⟩ := except_bind_ok_inv h
    cases h
    refine ⟨rfl, rfl, ?_⟩
    simp only [flightInstalls, encoded, hswk, ticket_initial_keys (liftRecord_ok hsak) issued]
    exact freshFlight_epochs hi hnone _ _ _ _ _ _ _ _ _ (liftRecord_ok hswk) (liftRecord_ok hsak)
      (hhello.trans (.refl _ _)) (sealHandshakeFlight_within hflight)
      (issueTicketFlight_within issued) rfl

private theorem completeSelectedClientHello_epochs {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {state next : State}
    {hello : Handshake.ClientHello} {group : Handshake.NamedGroup} {transcriptPrefix wire : ByteArray}
    (h : completeSelectedClientHello state hello group transcriptPrefix = .ok (next, wire))
    (hnone : state.writeKeys? = none) :
    next.phase = .waitingClientFinished ∧
    SpecEffect H state next wire (selectedInstalls state hello transcriptPrefix next) := by
  obtain ⟨pub, shared, exchanged, full | ⟨selection, selected, resumed⟩⟩ :=
    completeSelectedClientHello_source h
  · obtain ⟨hp, hg, effect⟩ := completeClientHello_epochs hi full.2 exchanged hnone
    unfold SelectedExchange at exchanged
    simp only [selectedInstalls, hg, exchanged, full.1]
    exact ⟨hp, effect⟩
  · obtain ⟨hp, hg, effect⟩ := completeResumedClientHello_epochs hi resumed hnone
    unfold SelectedExchange at exchanged
    simp only [selectedInstalls, hg, exchanged, selected]
    exact ⟨hp, effect⟩

private theorem sendHelloRetryRequest_epochs {H : CipherSuite → Spec.Hkdf} {state next : State}
    {message : Handshake.Message} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {wire : ByteArray}
    (h : sendHelloRetryRequest state message hello group = .ok (next, wire))
    (hnone : state.writeKeys? = none) :
    next.phase = .waitingSecondClientHello ∧ SpecEffect H state next wire [] := by
  unfold sendHelloRetryRequest at h
  simp only [pure_bind] at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨retry, _, h⟩ := except_bind_ok_inv h
  obtain ⟨messageHash, _, h⟩ := except_bind_ok_inv h
  obtain ⟨retryWire, encoded, h⟩ := except_bind_ok_inv h
  have retryStep := Record.encodePlaintextHandshake_epochs (H := H) (liftRecord_ok encoded)
  split at h
  · obtain ⟨ccsWire, ccs, h⟩ := except_bind_ok_inv h
    cases h
    refine ⟨rfl, SpecEffect.within ?_⟩
    show Record.WithinEpoch H state.writeKeys? state.writeKeys? (retryWire ++ ccsWire)
    rw [hnone]
    exact retryStep.trans (.plain (.of_ccs (liftRecord_ok ccs)))
  · cases h
    refine ⟨rfl, SpecEffect.within ?_⟩
    show Record.WithinEpoch H state.writeKeys? state.writeKeys? (retryWire ++ .empty)
    rw [hnone, ByteArray.append_empty]
    exact retryStep

private theorem acceptClientHello_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {message : Handshake.Message} {wire : ByteArray}
    (h : acceptClientHello state message = .ok (next, wire))
    (hnone : state.writeKeys? = none) :
    SpecEffect H state next wire (helloInstalls state message next) := by
  obtain ⟨hello, decoded, dispatch⟩ := acceptedHello_source h
  rcases dispatch with ⟨hp, suite, group, selected, completed | retry⟩ | ⟨hp, group, completed⟩
  · obtain ⟨hf, effect⟩ := completeSelectedClientHello_epochs hi completed hnone
    simp only [helloInstalls, hf, decoded, hp, selected]
    rw [← hp]
    exact SpecEffect.of_eq effect rfl
  · obtain ⟨hf, effect⟩ := sendHelloRetryRequest_epochs retry hnone
    simp only [helloInstalls, hf]
    exact SpecEffect.of_eq effect rfl
  · obtain ⟨hf, effect⟩ := completeSelectedClientHello_epochs hi completed hnone
    simp only [helloInstalls, hf, decoded, hp]
    exact effect

private theorem processHandshakeBuffer_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {wire : ByteArray}
    (h : processHandshakeBuffer state = .ok (next, wire))
    (hinv : state.WellFormed) :
    SpecEffect H state next wire (handshakeInstalls state next) := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · rename_i htake
    cases h
    have hempty : handshakeInstalls state state = [] := by
      cases ph : state.phase <;> simp [handshakeInstalls, ph, htake, updateInstalls]
    rw [hempty]
    exact SpecEffect.within (Record.WithinEpoch.refl _)
  · rename_i message rest htake
    simp only [pure_bind] at h
    split at h
    · rename_i hph
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      have hw := acceptClientHello_epochs hi h (hinv.2.2 (.inl hph)).2
      change state.phase = .waitingClientHello at hph
      simp only [handshakeInstalls, hph, htake]
      rw [← hph]
      exact SpecEffect.of_eq hw rfl
    · rename_i hph
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      have hw := acceptClientHello_epochs hi h (hinv.2.2 (.inr hph)).2
      change state.phase = .waitingSecondClientHello at hph
      simp only [handshakeInstalls, hph, htake]
      rw [← hph]
      exact SpecEffect.of_eq hw rfl
    · rename_i hph
      change state.phase = .waitingClientFinished at hph
      simp only [handshakeInstalls, hph]
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      have counter : next.sendingKeyUpdates = state.sendingKeyUpdates := by
        obtain ⟨_, checked, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩⟩ :=
          finishRequestedTicket_source h
        all_goals exact (acceptClientFinished_write_frame checked).2
      simp only [updateInstalls, counter, ↓reduceIte]
      have within := finishRequestedTicket_within (H := H) h
      exact SpecEffect.within within
    · rename_i hph
      change state.phase = .connected at hph
      simp only [handshakeInstalls, hph]
      split at h
      · obtain ⟨_, h⟩ := unless_ok h
        have hw := acceptKeyUpdate_epochs hi h
        exact SpecEffect.of_eq hw rfl
      · cases h

/-- Certificate processing preserves epochs and KeyUpdate counters. -/
private theorem prepared_installs {state requested prepared next : State}
    (request : prepareRequestedClientFlight state = .ok requested)
    (prepare : prepareClientFlight requested = .ok prepared)
    (hinv : prepared.WellFormed) (read : prepared.readKeys?.isSome = true) :
    handshakeInstalls prepared next = updateInstalls state next := by
  have counter : prepared.sendingKeyUpdates = state.sendingKeyUpdates := by
    have h₁ : requested.sendingKeyUpdates = state.sendingKeyUpdates := by
      unfold prepareRequestedClientFlight at request
      split at request
      · obtain ⟨⟨_, _⟩, _, request⟩ := except_bind_ok_inv request
        cases request; rfl
      · cases request; rfl
    rw [← h₁]
    unfold prepareClientFlight at prepare
    split at prepare
    · obtain ⟨⟨_, _⟩, _, prepare⟩ := except_bind_ok_inv prepare
      cases prepare; rfl
    · cases prepare; rfl
  cases ph : prepared.phase with
  | waitingClientHello => rw [hinv.noReadKeys (.inl ph)] at read; cases read
  | waitingSecondClientHello => rw [hinv.noReadKeys (.inr ph)] at read; cases read
  | _ => simp only [handshakeInstalls, ph, updateInstalls, counter]

private theorem processProtectedRecord_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire))
    (hinv : state.WellFormed) :
    SpecEffect H state next wire (updateInstalls state next) := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨readKeys, hrk, h⟩ := except_bind_ok_inv h
  obtain ⟨opened, _, h⟩ := except_bind_ok_inv h
  obtain ⟨nextReadKeys, plaintext⟩ := opened
  have hinv' : ({ state with readKeys? := some nextReadKeys } : State).WellFormed :=
    wellFormed_transfer hinv rfl rfl
      (.inr ⟨⟨_, rfl⟩, requireReadKeys_isSome hrk⟩) rfl rfl (.inl rfl)
  refine SpecEffect.of_eq (b := { state with readKeys? := some nextReadKeys }) ?_ rfl
  split at h
  · cases h
    exact SpecEffect.unchanged rfl rfl
  · split at h <;>
      first
        | (obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨_, h⟩ := if_throw_ok h
           cases h
           exact SpecEffect.unchanged rfl rfl)
        | (obtain ⟨_, h⟩ := if_throw_ok h
           obtain ⟨_, _, h⟩ := except_bind_ok_inv h
           obtain ⟨requested, hrequested, h⟩ := except_bind_ok_inv h
           obtain ⟨prepared, hprepared, h⟩ := except_bind_ok_inv h
           obtain ⟨pair, hpb, h⟩ := except_bind_ok_inv h
           obtain ⟨stateH, wireH⟩ := pair
           cases h
           have preparedWF := prepareClientFlight_wellFormed hprepared
             (prepareRequestedClientFlight_wellFormed hrequested hinv')
           have hw := processHandshakeBuffer_epochs hi hpb preparedWF
           rw [prepared_installs hrequested hprepared preparedWF (by
             rw [(prepareClientFlight_frame hprepared).2.1,
               (prepareRequestedClientFlight_frame hrequested).2.1]
             rfl)] at hw
           have ht := SpecEffect.of_eq (a := requested) hw (prepareClientFlight_frame hprepared).2.2.1
           exact SpecEffect.of_eq ht (prepareRequestedClientFlight_frame hrequested).2.2.1)
        | (obtain ⟨_, h⟩ := unless_ok h
           obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
           obtain ⟨stateA, wireA⟩ := pair
           cases h
           have hw := processAlert_epochs (H := H) hpa
           exact hw)
        | cases h

private theorem feedPlaintextClientHello_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {fragment wire : ByteArray}
    (h : feedPlaintextClientHello state fragment = .ok (next, wire))
    (hinv : state.WellFormed) :
    SpecEffect H state next wire
      (handshakeInstalls { state with handshakeBuffer := state.handshakeBuffer.push fragment } next) := by
  unfold feedPlaintextClientHello at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := if_throw_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  have hw := processHandshakeBuffer_epochs hi h
    (wellFormed_transfer hinv rfl rfl (.inl rfl) rfl rfl (.inl rfl))
  exact SpecEffect.of_eq hw rfl

private theorem processRecord_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (hinv : state.WellFormed) :
    SpecEffect H state next wire (recordInstalls state record next) := by
  rcases processRecord_source h with h | ⟨outer, _, _, rfl, rfl, rfl⟩
  case inr =>
    simp only [recordInstalls, outer]
    exact SpecEffect.unchanged rfl rfl
  unfold processRegularRecord at h
  simp only [pure_bind] at h
  split at h <;> split at h <;> rename_i _ hc <;>
    simp only [recordInstalls, hc] <;>
    first
      | (obtain ⟨pair, hfp, h⟩ := except_bind_ok_inv h
         obtain ⟨stateP, wireP⟩ := pair
         cases h
         have hw := feedPlaintextClientHello_epochs hi hfp hinv
         exact hw)
      | (obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨_, h⟩ := if_throw_ok h
         cases h
         exact SpecEffect.unchanged rfl rfl)
      | (obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨pair, hpa, h⟩ := except_bind_ok_inv h
         obtain ⟨stateA, wireA⟩ := pair
         cases h
         have hw := processAlert_epochs (H := H) hpa
         exact hw)
      | exact processProtectedRecord_epochs hi h hinv
      | cases h

private theorem processRecords_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {records : List Record.RawRecord} :
    ∀ {state : State} {plaintext wireBytes : ByteArray} {out : Output},
      processRecords state records plaintext wireBytes = .ok out →
      state.WellFormed → ∃ emitted, out.wireBytes = wireBytes ++ emitted ∧
        SpecEffect H state out.state emitted (replayRecords recordInstalls state records) := by
  induction records with
  | nil =>
      intro state plaintext wireBytes out h hinv
      unfold processRecords at h
      cases h
      exact ⟨.empty, ByteArray.append_empty.symm, SpecEffect.within (Record.WithinEpoch.refl _)⟩
  | cons record rest ih =>
      intro state plaintext wireBytes out h hinv
      unfold processRecords at h
      unfold replayRecords
      split at h
      · rename_i closed
        rw [ite_eq_left closed]
        cases h
        exact ⟨.empty, ByteArray.append_empty.symm, SpecEffect.within (Record.WithinEpoch.refl _)⟩
      · rename_i active
        rw [ite_eq_right active]
        split at h
        · cases h
        · rename_i stateN cleartext outbound hpr
          rw [hpr]
          have h1 := processRecord_epochs hi hpr hinv
          obtain ⟨rest, bytes, h2⟩ := ih h (processRecord_wellFormed hpr hinv)
          exact ⟨outbound ++ rest, bytes.trans ByteArray.append_assoc, SpecEffect.trans h1 h2⟩

theorem feedWithFailure_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {initial : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure initial chunk = .ok out) (hinv : initial.WellFormed) :
    SpecEffect H initial out.state out.wireBytes (feedInstalls initial chunk) := by
  obtain ⟨_, _, decoded, hp⟩ := feedWithFailure_ok h
  unfold feedInstalls replayFeed
  obtain ⟨emitted, bytes, hw⟩ := processRecords_epochs hi hp hinv
  rw [decoded, bytes, ByteArray.empty_append]
  exact SpecEffect.of_eq hw rfl

theorem feed_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {state : State}
    {chunk : ByteArray} {out : Output} (h : feed state chunk = .ok out)
    (hinv : state.WellFormed) :
    SpecEffect H state out.state out.wireBytes (feedInstalls state chunk) := by
  unfold feed at h
  cases hf : feedWithFailure state chunk with
  | error failure => rw [hf] at h; cases h
  | ok output =>
      rw [hf] at h
      simp only [Except.mapError] at h
      cases h
      exact feedWithFailure_epochs hi hf hinv

theorem step_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {state : State} {op : Op}
    {out : Output} (h : step state op = .ok out) (hinv : state.WellFormed) :
    Ending (fun last => SpecEffect H state last out.wireBytes (stepInstalls state op)) out.state := by
  unfold step at h
  split at h
  · exact Ending.keep (feed_epochs hi h hinv)
  · exact Ending.keep (sealApplication_epochs h)
  · exact Ending.keep (closeNotify_epochs h)
  · exact sealFatalAlert_epochs h
  · simp only [stepInstalls, replayStep, proactiveInstalls, h]
    exact Ending.keep (sendKeyUpdateResponse_epochs hi (requestKeyUpdate_ok h).2.2.2.1)

/-- **Every epoch a run installs is a strictly later node of the RFC 8446 §7.1 /
§7.2 key schedule than the one it replaces.** -/
theorem run_epochs {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {ops : List Op} :
    ∀ {state : State} {out : Output}, run state ops = .ok out →
      state.WellFormed → Ending (fun last => SpecEffect H state last out.wireBytes (runInstalls state ops)) out.state := by
  induction ops with
  | nil =>
      intro state out h hinv
      unfold run at h; cases h
      exact Ending.keep (SpecEffect.within (Record.WithinEpoch.refl _))
  | cons op rest ih =>
      intro state out h hinv
      unfold run at h
      split at h
      · cases h
      · rename_i out1 hstep
        rw [runInstalls, replayRun, hstep]
        split at h
        · cases h
        · rename_i final hrun
          obtain ⟨mid, first, hend⟩ := step_epochs hi hstep hinv
          rcases hend with same | terminal
          · obtain ⟨last, tail, finalEq⟩ := ih hrun (step_wellFormed hstep hinv)
            cases h
            subst mid
            exact ⟨last, first.trans tail, finalEq⟩
          · rw [terminal] at hrun
            obtain ⟨rfl, rfl⟩ := run_after_terminate hrun
            cases h
            refine ⟨mid, ?_, .inr rfl⟩
            simpa [stepInstalls, replayRun] using first

/-- **AEAD key--nonce non-reuse across a server connection.** For any successful
run from a well-formed state, an `AeadWriteRun` accounts for the entire output
wire and tags each protected record with its AEAD key. The invariant ensures
that ServerHello and HelloRetryRequest are sent before key installation. If the
concrete epoch keys in that finite trace are distinct, no `(key, nonce)` pair in
it repeats.

The distinctness condition is fixed by the installation list obtained from
the actual operations. It applies to a single chain of states. -/
theorem run_nonce_nodup {ops : List Op} {state : State} {out : Output}
    (hinv : state.WellFormed) (h : run state ops = .ok out) :
    ∃ keyNonces,
      Record.AeadWriteRun state.writeKeys? out.state.writeKeys?
        ((runWriteEpochs state ops).map Record.TrafficKeys.key) keyNonces out.wireBytes ∧
      (((runWriteEpochs state ops).map Record.TrafficKeys.key).Nodup → keyNonces.Nodup) :=
by
  obtain ⟨last, path, eq⟩ := (run_epochs (H := fun suite => haclFor suite.hash)
    (fun suite => haclFor_implements suite.hash) h hinv)
  obtain ⟨nonces, trace, unique⟩ := path.traced.nonce_nodup
  rcases eq with same | terminal
  · rw [same]; exact ⟨_, trace, unique⟩
  · rw [terminal]; exact ⟨_, trace.eraseLast, unique⟩

/-- `run_nonce_nodup` for a single `feed` — which for a server covers the entire
handshake flight it emits in response to a ClientHello. -/
theorem feed_nonce_nodup {state : State} {chunk : ByteArray} {out : Output}
    (hinv : state.WellFormed) (h : feed state chunk = .ok out) :
    ∃ keyNonces,
      Record.AeadWriteRun state.writeKeys? out.state.writeKeys?
        ((feedWriteEpochs state chunk).map Record.TrafficKeys.key) keyNonces out.wireBytes ∧
      (((feedWriteEpochs state chunk).map Record.TrafficKeys.key).Nodup → keyNonces.Nodup) :=
  (feed_epochs (H := fun suite => haclFor suite.hash)
    (fun suite => haclFor_implements suite.hash) h hinv).traced.nonce_nodup

/-- A server that has not yet answered a ClientHello is in no epoch at all. -/
private theorem writeEpoch_start {H : CipherSuite → Spec.Hkdf} {state : State}
    (hinv : state.WellFormed)
    (hph : state.phase = .waitingClientHello ∨
      state.phase = .waitingSecondClientHello) :
    state.WriteEpoch H none :=
  ⟨by rw [hinv.noWriteKeys hph]; exact Record.EpochOf.idle, fun e he => by cases he⟩

/-- **A server's finite AEAD nonce trace, refined by the key schedule.** For any
run of a server that has not yet answered a ClientHello — in particular a server
from `start` — the traffic-secret tags form a strictly increasing RFC 8446
§7.1 / §7.2 schedule, while a parallel executable trace records the concrete
AEAD key used with every nonce. The traces have the same nonce sequence, and
the actual `(key, nonce)` pairs are duplicate-free under the explicit finite-run
condition that the keys in `runWriteEpochs` are distinct. -/
theorem run_nonce_trace_spec {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {ops : List Op} {state : State}
    {out : Output} (hinv : state.WellFormed)
    (hph : state.phase = .waitingClientHello ∨
      state.phase = .waitingSecondClientHello) (h : run state ops = .ok out) :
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

/-- `run_nonce_trace_spec` for a single `feed` — which for a server covers the
entire handshake. -/
theorem feed_nonce_trace_spec {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {state : State} {chunk : ByteArray}
    {out : Output} (hinv : state.WellFormed)
    (hph : state.phase = .waitingClientHello ∨
      state.phase = .waitingSecondClientHello) (h : feed state chunk = .ok out) :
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
  obtain ⟨_, ho', hx⟩ := (feed_epochs hi h hinv).refines none (writeEpoch_start hinv hph)
  exact hx.finite_nonce_trace ho'.1 ho'.valid (by simp [hinv.noWriteKeys hph])

/-- The finite, schedule-refined nonce trace for a server driven from `start`. -/
theorem start_run_nonce_trace_spec {H : CipherSuite → Spec.Hkdf} (hi : ∀ suite, ImplementsFor suite.hash (H suite))
    {config : Config} {ops : List Op}
    {out : Output} (h : run (start config) ops = .ok out) :
    let epochs := runWriteEpochs (start config) ops
    ∃ taggedNonces keyNonces,
      Record.EpochsFrom H none (epochs.map Record.TrafficKeys.secret) ∧
      (∀ k ∈ epochs, k.ProtectsWith (H k.suite) k.secret) ∧
      Record.WriteRun (start config).writeKeys? out.state.writeKeys?
        (epochs.map Record.TrafficKeys.secret) taggedNonces out.wireBytes ∧
      Record.AeadWriteRun (start config).writeKeys? out.state.writeKeys?
        (epochs.map Record.TrafficKeys.key) keyNonces out.wireBytes ∧
      keyNonces.map Prod.snd = taggedNonces.map Prod.snd ∧
      ((epochs.map Record.TrafficKeys.key).Nodup → keyNonces.Nodup) :=
  run_nonce_trace_spec hi (start_wellFormed config) (.inl rfl) h

end Server
end Tls
