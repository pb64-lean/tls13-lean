module

public import Tls.Record
-- The open∘seal law quantifies over successful selected-suite AEAD calls.
public import HaclStar.Aead
-- The §7.3 / §7.2 key-derivation laws are stated against the RFC 8446
-- specification and its refinement by `TLS13.KeySchedule`.
public import TLS13.KeySchedule.Refinement
import all Tls.Record

set_option backward.do.legacy true

public section

namespace Tls
namespace Record

/-!
Kernel-checked laws about the executable record layer in `Tls.Record`.

Everything here is proved about the very functions the client and server
state machines run. The framing laws cover both the all-or-error decoder
and the incremental decoder, including the prefix before a malformed header.
-/

/-! ## ByteArray helpers

Core Lean is still sparse on `ByteArray.get!` lemmas, so the bridges to
`getElem` live here. -/

private theorem get!_eq_getElem {a : ByteArray} {i : Nat} (h : i < a.size) :
    a.get! i = a[i] := by
  rcases a with ⟨data⟩
  show data[i]! = _
  rw [getElem!_pos data i h]
  rfl

private theorem get!_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  rw [get!_eq_getElem (by simp [ByteArray.size_append]; omega), get!_eq_getElem h,
    ByteArray.getElem_append_left h]

private theorem get!_push {a : ByteArray} {u : UInt8} {i : Nat}
    (h : i < a.size + 1) :
    (a.push u).get! i = if i < a.size then a.get! i else u := by
  rcases a with ⟨data⟩
  have h' : i < data.size + 1 := h
  show (data.push u)[i]! = if i < data.size then data[i]! else u
  rw [getElem!_pos (data.push u) i (by simp [Array.size_push]; omega),
    Array.getElem_push]
  by_cases hi : i < data.size
  · rw [dif_pos hi, if_pos hi, getElem!_pos data i hi]
  · rw [dif_neg hi, if_neg hi]

/-- The `Except Error` monad operations, reduced to constructors. -/
private theorem except_bind_ok {α β : Type} (a : α) (f : α → Except Error β) :
    (Except.ok a >>= f) = f a := rfl
private theorem except_bind_error {α β : Type} (e : Error)
    (f : α → Except Error β) :
    ((Except.error e : Except Error α) >>= f) = Except.error e := rfl
private theorem except_pure {α : Type} (a : α) :
    (pure a : Except Error α) = Except.ok a := rfl
private theorem except_throw {α : Type} (e : Error) :
    (throw e : Except Error α) = Except.error e := rfl
private theorem except_map_throw {α β : Type} (f : α → β) (e : Error) :
    (f <$> (throw e : Except Error α)) = (Except.error e : Except Error β) := rfl

/-- Peel an `unless c do throw e` guard out of a successful `do` block. The
guard elaborates to a join point that `split at` cannot enter, so unification
against this term-level shape does the work instead. -/
private theorem unless_ok {α : Type} {c : Bool} {e : Error}
    {f : PUnit → Except Error α} {b : α}
    (h : (if c = true then (pure PUnit.unit : Except Error PUnit) >>= f
          else (throw e : Except Error PUnit) >>= f) = .ok b) :
    c = true ∧ f PUnit.unit = .ok b := by
  by_cases hc : c = true
  · rw [if_pos hc] at h; exact ⟨hc, h⟩
  · rw [if_neg hc] at h; cases h

/-! ## Content types -/

/-- Decoding inverts encoding on content-type bytes. -/
theorem ContentType.ofUInt8?_toUInt8 (ct : ContentType) :
    ContentType.ofUInt8? ct.toUInt8 = some ct := by
  cases ct <;> rfl

/-- Encoding inverts decoding: a successfully decoded content type
re-encodes to the original byte. -/
theorem ContentType.toUInt8_eq_of_ofUInt8? {value : UInt8} {ct : ContentType}
    (h : ContentType.ofUInt8? value = some ct) : ct.toUInt8 = value := by
  unfold ContentType.ofUInt8? at h
  split at h <;> simp_all
  all_goals (subst h; rfl)

/-! ## The five-byte record header -/

theorem size_encodeHeader (contentType : ContentType) (version : UInt16)
    (fragmentLength : Nat) :
    (encodeHeader contentType version fragmentLength).size = headerLength := rfl

theorem RawRecord.size_header (record : RawRecord) :
    record.header.size = headerLength := rfl

theorem RawRecord.size_encode (record : RawRecord) :
    record.encode.size = headerLength + record.fragment.size := by
  simp [RawRecord.encode, ByteArray.size_append, RawRecord.size_header]

/-! ### Byte (de)composition

These are the only bit-level identities the record layer needs. They are
proved *arithmetically* — `Nat.shiftLeft_add_eq_or_of_lt` turns a big-endian
recomposition into `a * 2 ^ i + b`, which `omega` finishes — rather than by
`bv_decide`, so no LRAT certificate enters the trusted computing base. -/

/-- Disjoint `|||` is `+`: the low `i` bits of the left operand are clear. -/
private theorem or_add_lt {a b i : Nat} (hb : b < 2 ^ i) :
    a * 2 ^ i ||| b = a * 2 ^ i + b := by
  rw [show a * 2 ^ i = a <<< i from (Nat.shiftLeft_eq a i).symm,
    ← Nat.shiftLeft_add_eq_or_of_lt hb]

private theorem hi_lo_recompose (v : UInt16) :
    ((v >>> 8).toUInt8.toUInt16 <<< 8 ||| v.toUInt8.toUInt16) = v := by
  apply UInt16.toNat_inj.mp
  have hv := v.toNat_lt
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16,
    UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
    show UInt16.toNat 8 % 16 = 8 from rfl, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  rw [show v.toNat / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 % 2 ^ 16 = v.toNat / 2 ^ 8 * 2 ^ 8 from by
      omega,
    or_add_lt (i := 8)]
  all_goals omega

private theorem recompose_hi (x y : UInt8) :
    ((x.toUInt16 <<< 8 ||| y.toUInt16) >>> 8).toUInt8 = x := by
  apply UInt8.toNat_inj.mp
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt16.toNat_or,
    UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16,
    show UInt16.toNat 8 % 16 = 8 from rfl, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  rw [show x.toNat * 2 ^ 8 % 2 ^ 16 = x.toNat * 2 ^ 8 from by omega,
    or_add_lt (i := 8)]
  all_goals omega

private theorem recompose_lo (x y : UInt8) :
    (x.toUInt16 <<< 8 ||| y.toUInt16).toUInt8 = y := by
  apply UInt8.toNat_inj.mp
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [UInt16.toNat_toUInt8, UInt16.toNat_or, UInt16.toNat_shiftLeft,
    UInt8.toNat_toUInt16, show UInt16.toNat 8 % 16 = 8 from rfl,
    Nat.shiftLeft_eq]
  rw [show x.toNat * 2 ^ 8 % 2 ^ 16 = x.toNat * 2 ^ 8 from by omega,
    or_add_lt (i := 8)]
  all_goals omega

/-- XOR with a fixed byte is injective. -/
private theorem xor_cancel_left {a b c : UInt8} (h : a ^^^ b = a ^^^ c) : b = c := by
  have hc := congrArg (a ^^^ ·) h
  simp only [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor] at hc
  exact hc

/-- Reading byte 0 of an encoded header (with anything appended) returns the
content-type byte. -/
theorem get!_encodeHeader_append_zero (contentType : ContentType)
    (version : UInt16) (fragmentLength : Nat) (rest : ByteArray) :
    (encodeHeader contentType version fragmentLength ++ rest).get! 0 =
      contentType.toUInt8 := by
  rw [get!_append_left (by rw [size_encodeHeader]; decide)]
  rfl

/-- Reading bytes 1-2 of an encoded header returns the protocol version. -/
theorem getUInt16_encodeHeader_append_version (contentType : ContentType)
    (version : UInt16) (fragmentLength : Nat) (rest : ByteArray) :
    getUInt16 (encodeHeader contentType version fragmentLength ++ rest) 1 =
      version := by
  unfold getUInt16
  rw [get!_append_left (by rw [size_encodeHeader]; decide),
    get!_append_left (by rw [size_encodeHeader]; decide)]
  show ((version >>> 8).toUInt8.toUInt16 <<< 8 ||| version.toUInt8.toUInt16) =
    version
  exact hi_lo_recompose version

/-- Reading bytes 3-4 of an encoded header returns the fragment length,
provided it fits in 16 bits (every legal TLS record length does). -/
theorem getUInt16_encodeHeader_append_length (contentType : ContentType)
    (version : UInt16) {fragmentLength : Nat} (rest : ByteArray)
    (h : fragmentLength < 65536) :
    (getUInt16 (encodeHeader contentType version fragmentLength ++ rest)
        3).toNat = fragmentLength := by
  unfold getUInt16
  rw [get!_append_left (by rw [size_encodeHeader]; decide),
    get!_append_left (by rw [size_encodeHeader]; decide)]
  show (((UInt16.ofNat fragmentLength >>> 8).toUInt8.toUInt16 <<< 8 |||
    (UInt16.ofNat fragmentLength).toUInt8.toUInt16)).toNat = fragmentLength
  rw [hi_lo_recompose, UInt16.toNat_ofNat', Nat.mod_eq_of_lt h]

/-! ## Record framing -/

/-- Byte-wise extensionality through `get!`. -/
private theorem ext_get! {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  apply ByteArray.ext_getElem hs
  intro i hi hi'
  rw [← get!_eq_getElem hi, ← get!_eq_getElem hi']
  exact h i hi

/-- A five-byte header is determined by the five reads the decoder performs. -/
private theorem header_eq_extract {b : ByteArray} {ct : ContentType}
    {v : UInt16} {n : Nat} (hsize : headerLength ≤ b.size)
    (h0 : ct.toUInt8 = b.get! 0)
    (h1 : (v >>> 8).toUInt8 = b.get! 1)
    (h2 : v.toUInt8 = b.get! 2)
    (h3 : (UInt16.ofNat n >>> 8).toUInt8 = b.get! 3)
    (h4 : (UInt16.ofNat n).toUInt8 = b.get! 4) :
    encodeHeader ct v n = b.extract 0 headerLength := by
  apply ext_get!
  · rw [size_encodeHeader, ByteArray.size_extract]
    omega
  · intro i hi
    rw [size_encodeHeader] at hi
    have hbi : (b.extract 0 headerLength).get! i = b.get! i := by
      rw [get!_eq_getElem (by rw [ByteArray.size_extract]; omega),
        ByteArray.getElem_extract, get!_eq_getElem (by omega)]
      simp
    rw [hbi]
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4

/-- Splitting a byte array at a header boundary and a record boundary and
re-appending the pieces is the identity. -/
private theorem extract_stitch (b : ByteArray) {mid : Nat}
    (h5 : headerLength ≤ mid) (hmid : mid ≤ b.size) :
    b.extract 0 headerLength ++ b.extract headerLength mid ++
      b.extract mid b.size = b := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
    Nat.max_eq_right h5, ByteArray.extract_append_extract,
    Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right hmid]
  exact ByteArray.extract_zero_size

/-- **Framing is conservative**: a record framed out of `buffered` re-encodes,
together with the unconsumed remainder, to exactly the input bytes. The
decoder preserves the received `legacy_record_version` precisely so this holds
byte-for-byte. -/
theorem decodeStep_conservation {buffered rest : ByteArray}
    {record : RawRecord}
    (h : decodeStep buffered = .ok (some (record, rest))) :
    record.encode ++ rest = buffered := by
  simp only [decodeStep, decodeStepWith, Nat.zero_add, Nat.sub_zero] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i ct hct
      split at h
      · simp at h
      · split at h
        · simp at h
        · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hrec, hrest⟩ := h
          subst hrec
          subst hrest
          simp only [RawRecord.encode, RawRecord.header]
          have hlen5' : headerLength ≤ buffered.size := by omega
          have hcomplete' :
              headerLength + (getUInt16 buffered 3).toNat ≤ buffered.size := by
            omega
          have hfragsize :
              (buffered.extract headerLength
                (headerLength + (getUInt16 buffered 3).toNat)).size =
                (getUInt16 buffered 3).toNat := by
            rw [ByteArray.size_extract]
            omega
          rw [hfragsize]
          rw [header_eq_extract hlen5'
            (ContentType.toUInt8_eq_of_ofUInt8? hct)
            (show (getUInt16 buffered 1 >>> 8).toUInt8 = buffered.get! 1 from
              recompose_hi (buffered.get! 1) (buffered.get! 2))
            (show (getUInt16 buffered 1).toUInt8 = buffered.get! 2 from
              recompose_lo (buffered.get! 1) (buffered.get! 2))
            (show (UInt16.ofNat (getUInt16 buffered 3).toNat >>> 8).toUInt8 =
                buffered.get! 3 by
              rw [UInt16.ofNat_toNat]
              exact recompose_hi (buffered.get! 3) (buffered.get! 4))
            (show (UInt16.ofNat (getUInt16 buffered 3).toNat).toUInt8 =
                buffered.get! 4 by
              rw [UInt16.ofNat_toNat]
              exact recompose_lo (buffered.get! 3) (buffered.get! 4))]
          exact extract_stitch buffered (by omega) hcomplete'

/-- Fragment-length bounds under which `decodeStep` accepts a record's exact
wire encoding: TLSCiphertext limits for outer `application_data` records,
TLSPlaintext limits for everything else. -/
def RawRecord.WellFormed (record : RawRecord) : Prop :=
  match record.contentType with
  | .applicationData =>
      aeadTagLength + 1 ≤ record.fragment.size ∧
        record.fragment.size ≤ maxCiphertextLength
  | _ => record.fragment.size ≤ maxPlaintextLength

private theorem checkFragmentLength_wellFormed {record : RawRecord}
    (h : record.WellFormed) :
    checkFragmentLength record.contentType record.fragment.size = .ok () := by
  obtain ⟨ct, v, frag⟩ := record
  cases ct with
  | applicationData =>
      have hlo : aeadTagLength + 1 ≤ frag.size := h.1
      have hhi : frag.size ≤ maxCiphertextLength := h.2
      show checkFragmentLength .applicationData frag.size = .ok ()
      unfold checkFragmentLength
      rw [if_pos (by decide), if_neg (by omega), if_neg (by omega)]
  | changeCipherSpec =>
      have h' : frag.size ≤ maxPlaintextLength := h
      show checkFragmentLength .changeCipherSpec frag.size = .ok ()
      unfold checkFragmentLength
      rw [if_neg (by decide), if_neg (by omega)]
  | alert =>
      have h' : frag.size ≤ maxPlaintextLength := h
      show checkFragmentLength .alert frag.size = .ok ()
      unfold checkFragmentLength
      rw [if_neg (by decide), if_neg (by omega)]
  | handshake =>
      have h' : frag.size ≤ maxPlaintextLength := h
      show checkFragmentLength .handshake frag.size = .ok ()
      unfold checkFragmentLength
      rw [if_neg (by decide), if_neg (by omega)]

private theorem WellFormed.fragment_lt_65536 {record : RawRecord}
    (h : record.WellFormed) : record.fragment.size < 65536 := by
  unfold RawRecord.WellFormed at h
  split at h
  · have := h.2
    simp only [maxCiphertextLength] at this
    omega
  · simp only [maxPlaintextLength] at h
    omega

/-- **Round trip with explicit residual**: the decoder accepts the exact wire
encoding of any well-formed record and returns it unchanged, consuming
nothing beyond it. -/
theorem decodeStep_encode_append {record : RawRecord} (rest : ByteArray)
    (h : record.WellFormed) :
    decodeStep (record.encode ++ rest) = .ok (some (record, rest)) := by
  obtain ⟨ct, v, frag⟩ := record
  have hlt : frag.size < 65536 := WellFormed.fragment_lt_65536 h
  have hcheck : checkFragmentLength ct frag.size = .ok () :=
    checkFragmentLength_wellFormed h
  rw [show RawRecord.encode ⟨ct, v, frag⟩ ++ rest =
      encodeHeader ct v frag.size ++ (frag ++ rest) by
    simp [RawRecord.encode, RawRecord.header, ByteArray.append_assoc]]
  have hXsize : (encodeHeader ct v frag.size ++ (frag ++ rest)).size =
      headerLength + (frag.size + rest.size) := by
    rw [ByteArray.size_append, ByteArray.size_append, size_encodeHeader]
  have hlen : (getUInt16 (encodeHeader ct v frag.size ++ (frag ++ rest))
      3).toNat = frag.size :=
    getUInt16_encodeHeader_append_length ct v (frag ++ rest) hlt
  have hif1 : ¬ ((encodeHeader ct v frag.size ++ (frag ++ rest)).size <
      headerLength) := by
    rw [hXsize]
    omega
  have hif2 : ¬ ((encodeHeader ct v frag.size ++ (frag ++ rest)).size <
      headerLength + frag.size) := by
    rw [hXsize]
    omega
  have hextract1 : (encodeHeader ct v frag.size ++ (frag ++ rest)).extract
      headerLength (headerLength + frag.size) = frag := by
    rw [ByteArray.extract_append]
    rw [show (encodeHeader ct v frag.size).extract headerLength
        (headerLength + frag.size) = ByteArray.empty from
      ByteArray.extract_eq_empty_iff.mpr
        (by rw [size_encodeHeader]; omega)]
    rw [ByteArray.empty_append, size_encodeHeader, Nat.sub_self,
      Nat.add_sub_cancel_left]
    exact ByteArray.extract_append_eq_left rfl
  have hextract2 : (encodeHeader ct v frag.size ++ (frag ++ rest)).extract
      (headerLength + frag.size)
      ((encodeHeader ct v frag.size ++ (frag ++ rest)).size) = rest := by
    rw [hXsize, ByteArray.extract_append]
    rw [show (encodeHeader ct v frag.size).extract (headerLength + frag.size)
        (headerLength + (frag.size + rest.size)) = ByteArray.empty from
      ByteArray.extract_eq_empty_iff.mpr
        (by rw [size_encodeHeader]; omega)]
    rw [ByteArray.empty_append, size_encodeHeader, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
    exact ByteArray.extract_append_eq_right rfl rfl
  simp only [decodeStep, decodeStepWith, Nat.zero_add, Nat.sub_zero, get!_encodeHeader_append_zero,
    ContentType.ofUInt8?_toUInt8, hlen, hcheck, hif1, hif2, if_false,
    getUInt16_encodeHeader_append_version, hextract1, hextract2]

theorem encodeRawRecords_empty : encodeRawRecords #[] = ByteArray.empty := rfl

theorem encodeRawRecords_push (records : Array RawRecord)
    (record : RawRecord) :
    encodeRawRecords (records.push record) =
      encodeRawRecords records ++ record.encode := by
  unfold encodeRawRecords
  rw [Array.foldl_push]

private theorem get!_suffix {b : ByteArray} {offset i : Nat}
    (h : i < b.size - offset) :
    (b.extract offset b.size).get! i = b.get! (offset + i) := by
  rw [get!_eq_getElem (by simpa only [ByteArray.size_extract, Nat.min_self] using h),
    ByteArray.getElem_extract, get!_eq_getElem (by omega)]

private theorem getUInt16_suffix {b : ByteArray} {offset i : Nat}
    (h : i + 1 < b.size - offset) :
    getUInt16 (b.extract offset b.size) i = getUInt16 b (offset + i) := by
  rw [getUInt16, getUInt16, get!_suffix (by omega), get!_suffix h, Nat.add_assoc]

/-- A cursor step denotes exactly the single-step decoder on the remaining
bytes, including early header errors and truncated fragments. -/
private theorem decodeStep_suffix (b : ByteArray) (offset : Nat) :
    decodeStep (b.extract offset b.size) =
      match decodeStepAt b offset with
      | .error e => .error e
      | .ok none => .ok none
      | .ok (some (record, next)) => .ok (some (record, b.extract next b.size)) := by
  simp only [decodeStep, decodeStepAt, decodeStepWith, Nat.zero_add, Nat.sub_zero,
    ByteArray.size_extract, Nat.min_self, id]
  split
  · rfl
  · have enough : 5 ≤ b.size - offset := by unfold headerLength at *; omega
    rw [get!_suffix (by omega), Nat.add_zero, getUInt16_suffix (by omega)]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [getUInt16_suffix (by omega), ByteArray.extract_extract,
            Nat.min_eq_left (by omega), ByteArray.extract_extract, Nat.min_eq_right (by omega)]

/-- Equal unread suffixes give the same records and terminal result, regardless
of the consumed bytes or the positions of the respective cursors. -/
private theorem decodePrefixAt_congr {a b : ByteArray} {i j : Nat} (records : Array RawRecord)
    (same : a.extract i a.size = b.extract j b.size) :
    decodePrefixAt a i records = decodePrefixAt b j records := by
  have step := congrArg decodeStep same
  rw [decodeStep_suffix, decodeStep_suffix] at step
  rw [decodePrefixAt, decodePrefixAt]
  split <;> split <;> simp_all only [Except.error.injEq, Except.ok.injEq,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq]
  · obtain ⟨rfl, rest⟩ := step
    exact decodePrefixAt_congr _ rest
  termination_by a.size - i
  decreasing_by apply decodeStepAt_progress; assumption

/-- Recover the familiar one-record recursion equation for the cursor loop.
All downstream proofs reason about this equation without copying suffixes in
the executable decoder. -/
private theorem decodePrefix_eq (buffered : ByteArray) (records : Array RawRecord) :
    decodePrefix buffered records =
      match decodeStep buffered with
      | .error e => (⟨buffered⟩, records, some e)
      | .ok none => (⟨buffered⟩, records, none)
      | .ok (some (record, rest)) => decodePrefix rest (records.push record) := by
  have step := decodeStep_suffix buffered 0
  rw [ByteArray.extract_zero_size] at step
  unfold decodePrefix
  rw [step, decodePrefixAt, ByteArray.extract_zero_size]
  split <;> rename_i read <;> rw [read]
  · exact decodePrefixAt_congr _ ByteArray.extract_zero_size.symm

/-- The prefix and retained suffix reconstruct the input. The next step on the
suffix yields precisely the reported error or requests more bytes. -/
private theorem decodePrefix_spec {buffered : ByteArray} {next : Decoder}
    {records emitted : Array RawRecord} {err : Option Error}
    (h : decodePrefix buffered records = (next, emitted, err)) :
    encodeRawRecords emitted ++ next.buffered = encodeRawRecords records ++ buffered ∧
      decodeStep next.buffered = err.elim (.ok none) Except.error := by
  rw [decodePrefix_eq] at h
  split at h
  · cases h
    exact ⟨rfl, by assumption⟩
  · cases h
    exact ⟨rfl, by assumption⟩
  · rename_i record rest hstep
    have ih := decodePrefix_spec h
    rwa [encodeRawRecords_push, ByteArray.append_assoc, decodeStep_conservation hstep] at ih
  termination_by buffered.size
  decreasing_by apply decodeStep_size_lt; assumption

private theorem decodeBuffered_ok_iff {buffered residual : ByteArray}
    {records emitted : Array RawRecord} :
    decodeBuffered buffered records = .ok (residual, emitted) ↔
      decodePrefix buffered records = (⟨residual⟩, emitted, none) := by
  unfold decodeBuffered
  split
  · simp_all
  · rename_i decoder received _
    cases decoder
    simp_all

/-- Conservation for the framing loop, specialized to successful framing. -/
theorem decodeBuffered_conservation {buffered residual : ByteArray}
    {records emitted : Array RawRecord}
    (h : decodeBuffered buffered records = .ok (residual, emitted)) :
    encodeRawRecords emitted ++ residual =
      encodeRawRecords records ++ buffered :=
  (decodePrefix_spec (decodeBuffered_ok_iff.mp h)).1

/-- A successful framing pass leaves no complete record (and no detectable
header error) in the residual buffer. -/
theorem decodeBuffered_residual {buffered residual : ByteArray}
    {records emitted : Array RawRecord}
    (h : decodeBuffered buffered records = .ok (residual, emitted)) :
    decodeStep residual = .ok none :=
  (decodePrefix_spec (decodeBuffered_ok_iff.mp h)).2

/-- Both decoders agree exactly on success. -/
theorem Decoder.feed_ok_iff {decoder next : Decoder} {chunk : ByteArray}
    {records : Array RawRecord} :
    decoder.feed chunk = .ok (next, records) ↔
      decoder.feedIncremental chunk = (next, records, none) := by
  unfold Decoder.feed Decoder.feedIncremental
  rw [← decodeBuffered_ok_iff (residual := next.buffered)]
  cases decodeBuffered (decoder.buffered ++ chunk) #[] with
  | error => simp only [except_bind_error, reduceCtorEq]
  | ok out =>
    obtain ⟨residual, emitted⟩ := out
    cases next
    simp only [except_bind_ok, except_pure, Except.ok.injEq, Prod.mk.injEq, Decoder.mk.injEq]

/-- Even on a malformed header, re-encoding every emitted record and appending
the retained buffer reproduces the prior buffer plus the chunk, byte for byte. -/
theorem Decoder.feedIncremental_conservation {decoder next : Decoder}
    {chunk : ByteArray} {records : Array RawRecord} {err : Option Error}
    (h : decoder.feedIncremental chunk = (next, records, err)) :
    encodeRawRecords records ++ next.buffered = decoder.buffered ++ chunk := by
  unfold Decoder.feedIncremental at h
  simpa only [encodeRawRecords_empty, ByteArray.empty_append] using (decodePrefix_spec h).1

/-- Incremental framing stops precisely at the first incomplete or malformed record. -/
theorem Decoder.feedIncremental_residual {decoder next : Decoder} {chunk : ByteArray}
    {records : Array RawRecord} {err : Option Error}
    (h : decoder.feedIncremental chunk = (next, records, err)) :
    decodeStep next.buffered = err.elim (.ok none) Except.error := by
  unfold Decoder.feedIncremental at h
  exact (decodePrefix_spec h).2

/-- Successful `feed` conserves bytes. -/
theorem Decoder.feed_conservation {decoder next : Decoder}
    {chunk : ByteArray} {records : Array RawRecord}
    (h : decoder.feed chunk = .ok (next, records)) :
    encodeRawRecords records ++ next.buffered =
      decoder.buffered ++ chunk :=
  Decoder.feedIncremental_conservation (Decoder.feed_ok_iff.mp h)

/-- After a successful `feed`, the retained buffer holds no complete record:
everything frameable was emitted. -/
theorem Decoder.feed_residual {decoder next : Decoder} {chunk : ByteArray}
    {records : Array RawRecord}
    (h : decoder.feed chunk = .ok (next, records)) :
    decodeStep next.buffered = .ok none :=
  Decoder.feedIncremental_residual (Decoder.feed_ok_iff.mp h)

private theorem wellFormed_mk {ct : ContentType} {v : UInt16}
    {frag : ByteArray}
    (h : match ct with
      | .applicationData =>
          aeadTagLength + 1 ≤ frag.size ∧ frag.size ≤ maxCiphertextLength
      | _ => frag.size ≤ maxPlaintextLength) :
    RawRecord.WellFormed ⟨ct, v, frag⟩ := by
  cases ct <;> exact h

/-- Frames produced by the decoder satisfy the encoder-side length bounds. -/
theorem decodeStep_wellFormed {buffered rest : ByteArray}
    {record : RawRecord}
    (h : decodeStep buffered = .ok (some (record, rest))) :
    record.WellFormed := by
  simp only [decodeStep, decodeStepWith, Nat.zero_add, Nat.sub_zero] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i ct hct
      split at h
      · simp at h
      · rename_i hcheck
        split at h
        · simp at h
        · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hrec, hrest⟩ := h
          have hsize : (buffered.extract headerLength
              (headerLength + (getUInt16 buffered 3).toNat)).size =
              (getUInt16 buffered 3).toNat := by
            rw [ByteArray.size_extract]
            omega
          rw [← hrec]
          apply wellFormed_mk
          cases ct with
          | applicationData =>
              unfold checkFragmentLength at hcheck
              rw [if_pos (by decide)] at hcheck
              split at hcheck
              · cases hcheck
              · split at hcheck
                · cases hcheck
                · refine ⟨?_, ?_⟩ <;> (rw [hsize]; omega)
          | changeCipherSpec =>
              unfold checkFragmentLength at hcheck
              rw [if_neg (by decide)] at hcheck
              split at hcheck
              · cases hcheck
              · rw [hsize]
                omega
          | alert =>
              unfold checkFragmentLength at hcheck
              rw [if_neg (by decide)] at hcheck
              split at hcheck
              · cases hcheck
              · rw [hsize]
                omega
          | handshake =>
              unfold checkFragmentLength at hcheck
              rw [if_neg (by decide)] at hcheck
              split at hcheck
              · cases hcheck
              · rw [hsize]
                omega

/-- Framing is stable under additional input: a complete frame at the head
of the buffer decodes identically no matter how many bytes follow it. -/
theorem decodeStep_append_some {buffered rest : ByteArray}
    {record : RawRecord} (chunk : ByteArray)
    (h : decodeStep buffered = .ok (some (record, rest))) :
    decodeStep (buffered ++ chunk) = .ok (some (record, rest ++ chunk)) := by
  rw [← decodeStep_conservation h, ByteArray.append_assoc]
  exact decodeStep_encode_append (rest ++ chunk) (decodeStep_wellFormed h)

private theorem decodePrefix_accum {b : ByteArray} {next : Decoder} {err : Option Error}
    {acc ems : Array RawRecord} (recs : Array RawRecord)
    (h : decodePrefix b acc = (next, ems, err)) :
    decodePrefix b (recs ++ acc) = (next, recs ++ ems, err) := by
  rw [decodePrefix_eq] at h ⊢
  split at h
  · cases h
    rfl
  · cases h
    rfl
  · rename_i record rest hstep
    have ih := decodePrefix_accum recs h
    rwa [Array.append_push] at ih
  termination_by b.size
  decreasing_by apply decodeStep_size_lt; assumption

private theorem decodePrefix_extend {b chunk : ByteArray} {next : Decoder}
    {recs ems : Array RawRecord}
    (h : decodePrefix b recs = (next, ems, none)) :
    decodePrefix (b ++ chunk) recs = decodePrefix (next.buffered ++ chunk) ems := by
  rw [decodePrefix_eq] at h
  split at h
  · cases h
  · cases h
    rfl
  · rename_i record rest hstep
    have hmore := decodeStep_append_some chunk hstep
    have ih := decodePrefix_extend (chunk := chunk) h
    rw [decodePrefix_eq]
    split <;> simp_all
  termination_by b.size
  decreasing_by apply decodeStep_size_lt; assumption

/-- Moving a chunk boundary preserves all complete records, even if the
second chunk ends in a framing error. -/
theorem Decoder.feedIncremental_append {d d1 d2 : Decoder} {c1 c2 : ByteArray}
    {r1 r2 : Array RawRecord} {err : Option Error}
    (h1 : d.feedIncremental c1 = (d1, r1, none))
    (h2 : d1.feedIncremental c2 = (d2, r2, err)) :
    d.feedIncremental (c1 ++ c2) = (d2, r1 ++ r2, err) := by
  unfold Decoder.feedIncremental at h1 h2 ⊢
  rw [← ByteArray.append_assoc, decodePrefix_extend h1]
  simpa only [Array.append_empty] using decodePrefix_accum r1 h2

/-- **Fragmentation independence**: transport chunk boundaries are
irrelevant. Feeding `c1` and then `c2` yields exactly the records and
residual of feeding `c1 ++ c2` at once. -/
theorem Decoder.feed_append {d d1 d2 : Decoder} {c1 c2 : ByteArray}
    {r1 r2 : Array RawRecord}
    (h1 : d.feed c1 = .ok (d1, r1)) (h2 : d1.feed c2 = .ok (d2, r2)) :
    d.feed (c1 ++ c2) = .ok (d2, r1 ++ r2) := by
  rw [Decoder.feed_ok_iff] at h1 h2 ⊢
  exact Decoder.feedIncremental_append h1 h2

/-! ## Sequence numbers and nonces -/

theorem size_sequenceBytes (seq : UInt64) :
    (sequenceBytes seq).size = aeadIvLength := rfl

/-- The sequence encoding is lossless. -/
theorem sequenceBytes_inj (s t : UInt64)
    (h : sequenceBytes s = sequenceBytes t) : s = t := by
  unfold sequenceBytes at h
  simp only [ByteArray.mk.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h
  obtain ⟨-, -, -, -, h56, h48, h40, h32, h24, h16, h8, h0⟩ := h
  apply UInt64.toNat_inj.mp
  have hs := s.toNat_lt
  have ht := t.toNat_lt
  simp only [← UInt8.toNat_inj, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    show UInt64.toNat 56 % 64 = 56 from rfl,
    show UInt64.toNat 48 % 64 = 48 from rfl,
    show UInt64.toNat 40 % 64 = 40 from rfl,
    show UInt64.toNat 32 % 64 = 32 from rfl,
    show UInt64.toNat 24 % 64 = 24 from rfl,
    show UInt64.toNat 16 % 64 = 16 from rfl,
    show UInt64.toNat 8 % 64 = 8 from rfl,
    Nat.shiftRight_eq_div_pow] at h56 h48 h40 h32 h24 h16 h8 h0
  omega

theorem size_xorBytes (count : Nat) (a b : ByteArray) :
    (xorBytes count a b).size = count := by
  induction count with
  | zero => rfl
  | succ n ih => simp [xorBytes, ByteArray.size_push, ih]

theorem get!_xorBytes {count i : Nat} (a b : ByteArray) (h : i < count) :
    (xorBytes count a b).get! i = a.get! i ^^^ b.get! i := by
  induction count with
  | zero => omega
  | succ n ih =>
      show ((xorBytes n a b).push _).get! i = _
      rw [get!_push (by rw [size_xorBytes]; omega)]
      rcases Nat.lt_or_ge i n with hi | hi
      · rw [if_pos (by rw [size_xorBytes]; exact hi)]
        exact ih hi
      · have hin : i = n := by omega
        subst hin
        rw [if_neg (by rw [size_xorBytes]; omega)]

private theorem nonce_ok {keys : TrafficKeys} {n : ByteArray}
    (h : keys.nonce = .ok n) :
    keys.iv.size = aeadIvLength ∧
      n = xorBytes aeadIvLength keys.iv (sequenceBytes keys.seq) := by
  unfold TrafficKeys.nonce at h
  split at h <;>
    simp_all [except_bind_ok, except_bind_error, except_pure, except_throw]

/-- A successful nonce always has the AEAD IV width. -/
theorem TrafficKeys.size_nonce {keys : TrafficKeys} {n : ByteArray}
    (h : keys.nonce = .ok n) : n.size = aeadIvLength := by
  rw [(nonce_ok h).2, size_xorBytes]

/-- Byte `i` of the nonce is the IV byte XOR the padded big-endian sequence
byte (RFC 8446 §5.3). -/
theorem TrafficKeys.get!_nonce {keys : TrafficKeys} {n : ByteArray} {i : Nat}
    (h : keys.nonce = .ok n) (hi : i < aeadIvLength) :
    n.get! i = keys.iv.get! i ^^^ (sequenceBytes keys.seq).get! i := by
  rw [(nonce_ok h).2, get!_xorBytes _ _ hi]

/-- The per-record nonce of a traffic epoch, as a function of its static IV and
the record sequence number (RFC 8446 §5.3). `TrafficKeys.nonce` computes exactly
this; naming it separately lets the nonce laws below talk about the nonce of a
sequence number the state machine has not reached yet. -/
def nonceOf (iv : ByteArray) (seq : UInt64) : ByteArray :=
  xorBytes aeadIvLength iv (sequenceBytes seq)

theorem TrafficKeys.nonce_eq {keys : TrafficKeys} {n : ByteArray}
    (h : keys.nonce = .ok n) : n = nonceOf keys.iv keys.seq := (nonce_ok h).2

/-- For a fixed static IV, the nonce determines the record sequence number:
XOR with a constant is a bijection and the sequence encoding is lossless. -/
theorem nonceOf_inj {iv : ByteArray} {s t : UInt64}
    (h : nonceOf iv s = nonceOf iv t) : s = t := by
  have e : ∀ i, i < aeadIvLength →
      iv.get! i ^^^ (sequenceBytes s).get! i =
        iv.get! i ^^^ (sequenceBytes t).get! i := by
    intro i hi
    rw [← get!_xorBytes (count := aeadIvLength) iv (sequenceBytes s) hi,
      ← get!_xorBytes (count := aeadIvLength) iv (sequenceBytes t) hi]
    show (nonceOf iv s).get! i = (nonceOf iv t).get! i
    rw [h]
  have h56 := e 4 (by decide)
  have h48 := e 5 (by decide)
  have h40 := e 6 (by decide)
  have h32 := e 7 (by decide)
  have h24 := e 8 (by decide)
  have h16 := e 9 (by decide)
  have h8 := e 10 (by decide)
  have h0 := e 11 (by decide)
  simp only [show ∀ s : UInt64, (sequenceBytes s).get! 4 = (s >>> 56).toUInt8
      from fun _ => rfl,
    show ∀ s : UInt64, (sequenceBytes s).get! 5 = (s >>> 48).toUInt8
      from fun _ => rfl,
    show ∀ s : UInt64, (sequenceBytes s).get! 6 = (s >>> 40).toUInt8
      from fun _ => rfl,
    show ∀ s : UInt64, (sequenceBytes s).get! 7 = (s >>> 32).toUInt8
      from fun _ => rfl,
    show ∀ s : UInt64, (sequenceBytes s).get! 8 = (s >>> 24).toUInt8
      from fun _ => rfl,
    show ∀ s : UInt64, (sequenceBytes s).get! 9 = (s >>> 16).toUInt8
      from fun _ => rfl,
    show ∀ s : UInt64, (sequenceBytes s).get! 10 = (s >>> 8).toUInt8
      from fun _ => rfl,
    show ∀ s : UInt64, (sequenceBytes s).get! 11 = s.toUInt8
      from fun _ => rfl] at h56 h48 h40 h32 h24 h16 h8 h0
  refine sequenceBytes_inj s t ?_
  unfold sequenceBytes
  rw [xor_cancel_left h56, xor_cancel_left h48, xor_cancel_left h40,
    xor_cancel_left h32, xor_cancel_left h24, xor_cancel_left h16,
    xor_cancel_left h8, xor_cancel_left h0]

/-- For a fixed IV, distinct sequence numbers give distinct nonces. -/
theorem TrafficKeys.nonce_inj {k1 k2 : TrafficKeys} {n : ByteArray}
    (hiv : k1.iv = k2.iv) (h1 : k1.nonce = .ok n) (h2 : k2.nonce = .ok n) :
    k1.seq = k2.seq :=
  nonceOf_inj (iv := k1.iv)
    (by rw [← TrafficKeys.nonce_eq h1, hiv]; exact TrafficKeys.nonce_eq h2)

/-! ## Traffic-key state -/

/-- The hard limits are record counts, independent of plaintext size. -/
theorem maxRecordsPerKey_exact :
    maxRecordsPerKey .aes128GcmSha256 = 2^24 ∧
    maxRecordsPerKey .aes256GcmSha384 = 2^24 ∧
    maxRecordsPerKey .chacha20Poly1305Sha256 = 2^64 - 1 := by
  decide

/-- A successful advance is strictly below the suite limit. -/
theorem advance_ok_iff {keys keys' : TrafficKeys} :
    advance keys = .ok keys' ↔
      keys.seq.toNat < maxRecordsPerKey keys.suite ∧
        keys' = { keys with seq := keys.seq + 1 } := by
  unfold advance
  split <;> simp_all [eq_comm] <;> omega

theorem advance_error_iff {keys : TrafficKeys} {e : Error} :
    advance keys = .error e ↔
      maxRecordsPerKey keys.suite ≤ keys.seq.toNat ∧ e = .sequenceExhausted := by
  unfold advance
  split <;> simp_all [eq_comm] <;> omega

private theorem mkTrafficKeys_ok {suite : CipherSuite} {secret key iv : ByteArray}
    {keys : TrafficKeys} (h : mkTrafficKeys secret key iv suite = .ok keys) :
    keys.seq = 0 ∧ keys.secret = secret := by
  unfold mkTrafficKeys at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

private theorem deriveTrafficKeys_ok {suite : CipherSuite} {secret : ByteArray} {keys : TrafficKeys}
    (h : deriveTrafficKeys secret suite = .ok keys) :
    keys.seq = 0 ∧ keys.secret = secret := by
  unfold deriveTrafficKeys at h
  cases hv : validateSecret secret suite with
  | error e =>
      rw [hv, except_bind_error] at h
      cases h
  | ok u =>
      rw [hv, except_bind_ok] at h
      exact mkTrafficKeys_ok h

/-- A fresh key schedule starts at sequence number zero. -/
theorem seq_deriveTrafficKeys {suite : CipherSuite} {secret : ByteArray} {keys : TrafficKeys}
    (h : deriveTrafficKeys secret suite = .ok keys) : keys.seq = 0 :=
  (deriveTrafficKeys_ok h).1

/-- A key update resets the record sequence number to zero. -/
theorem TrafficKeys.seq_update {keys keys' : TrafficKeys}
    (h : keys.update = .ok keys') : keys'.seq = 0 := by
  unfold TrafficKeys.update at h
  cases hs : updateTrafficSecret keys.secret keys.suite with
  | error e =>
      rw [hs] at h
      rw [except_bind_error] at h
      cases h
  | ok next =>
      rw [hs] at h
      rw [except_bind_ok] at h
      exact seq_deriveTrafficKeys h

/-- A key update moves to the RFC 8446 §7.2 successor traffic secret: the new
epoch's secret is `updateTrafficSecret` of the old one, so a KeyUpdate really
does change the epoch, not merely the sequence number. -/
theorem TrafficKeys.secret_update {keys keys' : TrafficKeys}
    (h : keys.update = .ok keys') :
    updateTrafficSecret keys.secret keys.suite = .ok keys'.secret := by
  unfold TrafficKeys.update at h
  cases hs : updateTrafficSecret keys.secret keys.suite with
  | error e =>
      rw [hs] at h
      rw [except_bind_error] at h
      cases h
  | ok next =>
      rw [hs] at h
      rw [except_bind_ok] at h
      rw [(deriveTrafficKeys_ok h).2]

/-- KeyUpdate retains the selected algorithm as it installs the next epoch. -/
theorem TrafficKeys.update_suite {keys keys' : TrafficKeys}
    (h : keys.update = .ok keys') : keys'.suite = keys.suite := by
  unfold TrafficKeys.update at h
  cases hs : updateTrafficSecret keys.secret keys.suite with
  | error e => rw [hs, except_bind_error] at h; cases h
  | ok secret =>
      rw [hs, except_bind_ok] at h
      unfold deriveTrafficKeys at h
      cases hv : validateSecret secret keys.suite with
      | error e => rw [hv, except_bind_error] at h; cases h
      | ok unit =>
          rw [hv, except_bind_ok] at h
          unfold mkTrafficKeys at h
          split at h
          · split at h <;> cases h
            rfl
          · cases h

/-! ## RFC 8446 §7.3 and §7.2: the record layer's own derivations

The record layer performs three of the specification's derivations itself: the
AEAD key and static IV of an epoch (§7.3) and the successor traffic secret of a
KeyUpdate (§7.2). All three are `HKDF-Expand-Label` with the **empty byte
string** as context — not the hash of an empty transcript — which is exactly the
distinction `TLS13.KeySchedule.Spec.emptyContext_rfc8446` records.

As in `open_seal`, the laws are parametric: they hold for *any* `Spec.Hkdf` the
HACL\* bindings implement, so they constrain the derivation structure and assume
nothing about what HKDF computes. -/

private theorem mkTrafficKeys_fields {suite : CipherSuite} {secret key iv : ByteArray}
    {keys : TrafficKeys} (h : mkTrafficKeys secret key iv suite = .ok keys) :
    keys.secret = secret ∧ keys.key = key ∧ keys.iv = iv ∧ keys.seq = 0 ∧ keys.suite = suite := by
  unfold mkTrafficKeys at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- `keys` is the RFC 8446 §7.3 record-protection state of traffic secret
`secret`: the AEAD key and the static IV are `HKDF-Expand-Label` of the secret
under `"key"` and `"iv"` with an empty context and this cipher suite's lengths,
and the record sequence number starts at zero. -/
def TrafficKeys.DerivedFrom (H : TLS13.KeySchedule.Spec.Hkdf) (keys : TrafficKeys)
    (secret : ByteArray) : Prop :=
  keys.secret = secret ∧
    keys.key = TLS13.KeySchedule.Spec.trafficKey H secret keys.suite.keyLength ∧
    keys.iv = TLS13.KeySchedule.Spec.trafficIv H secret aeadIvLength ∧
    keys.seq = 0

/-- The traffic secret an epoch's record-protection state was derived from. -/
theorem TrafficKeys.DerivedFrom.secret_eq {H : TLS13.KeySchedule.Spec.Hkdf}
    {keys : TrafficKeys} {secret : ByteArray} (h : keys.DerivedFrom H secret) :
    keys.secret = secret := h.1

/-- **`deriveTrafficKeys` is RFC 8446 §7.3.** -/
theorem deriveTrafficKeys_spec {suite : CipherSuite} {H : TLS13.KeySchedule.Spec.Hkdf}
    (hi : TLS13.KeySchedule.ImplementsFor suite.hash H) {secret : ByteArray} {keys : TrafficKeys}
    (h : deriveTrafficKeys secret suite = .ok keys) : keys.DerivedFrom H secret := by
  unfold deriveTrafficKeys at h
  cases hv : validateSecret secret suite with
  | error e => rw [hv, except_bind_error] at h; cases h
  | ok u =>
      rw [hv, except_bind_ok] at h
      obtain ⟨hsec, hkey, hiv, hseq, hsuite⟩ := mkTrafficKeys_fields h
      refine ⟨hsec, ?_, ?_, hseq⟩
      · rw [hkey, hsuite]
        exact TLS13.KeySchedule.expandLabelFor_spec hi secret .key ByteArray.empty
          suite.keyLength
      · rw [hiv]
        exact TLS13.KeySchedule.expandLabelFor_spec hi secret .iv ByteArray.empty
          aeadIvLength

/-- The checked constructor retains the negotiated cipher suite. -/
theorem deriveTrafficKeys_suite {suite : CipherSuite} {secret : ByteArray} {keys : TrafficKeys}
    (h : deriveTrafficKeys secret suite = .ok keys) : keys.suite = suite := by
  unfold deriveTrafficKeys at h
  cases hv : validateSecret secret suite with
  | error e => rw [hv, except_bind_error] at h; cases h
  | ok unit =>
      rw [hv, except_bind_ok] at h
      exact (mkTrafficKeys_fields h).2.2.2.2

/-- **`updateTrafficSecret` is RFC 8446 §7.2**: `HKDF-Expand-Label` of the
current secret under `"traffic upd"` with an empty context, at hash length. -/
theorem updateTrafficSecret_spec {suite : CipherSuite} {H : TLS13.KeySchedule.Spec.Hkdf}
    (hi : TLS13.KeySchedule.ImplementsFor suite.hash H) {secret next : ByteArray}
    (h : updateTrafficSecret secret suite = .ok next) :
    next = TLS13.KeySchedule.Spec.nextTrafficSecret H secret := by
  unfold updateTrafficSecret at h
  cases hv : validateSecret secret suite with
  | error e => rw [hv, except_bind_error] at h; cases h
  | ok u =>
      rw [hv, except_bind_ok] at h
      obtain ⟨_, h⟩ := unless_ok h
      cases h
      rw [show suite.hash.length = H.hashLen from hi.hashLen_eq.symm]
      exact TLS13.KeySchedule.expandLabelFor_spec hi secret .trafficUpd ByteArray.empty
        H.hashLen

/-- **A KeyUpdate installs the §7.2 successor epoch, derived per §7.3.** The
new state's traffic secret is `HKDF-Expand-Label(old, "traffic upd", "", selected hash length)`
and its key, IV and sequence number are that secret's §7.3 record-protection
state. -/
theorem TrafficKeys.update_spec {H : TLS13.KeySchedule.Spec.Hkdf}
    {keys keys' : TrafficKeys} (hi : TLS13.KeySchedule.ImplementsFor keys.suite.hash H)
    (h : keys.update = .ok keys') :
    keys'.DerivedFrom H (TLS13.KeySchedule.Spec.nextTrafficSecret H keys.secret) := by
  unfold TrafficKeys.update at h
  cases hs : updateTrafficSecret keys.secret keys.suite with
  | error e => rw [hs, except_bind_error] at h; cases h
  | ok next =>
      rw [hs, except_bind_ok] at h
      rw [← updateTrafficSecret_spec hi hs]
      exact deriveTrafficKeys_spec hi h

/-! ## Seal and open

Laws about record protection. The AEAD providers are native FFI boundaries,
so the open∘seal identity is stated parametrically: *given* that an encryption
returning the expected size inverts on identical key, nonce, and additional data, `open`
recovers exactly what `seal` protected, and both directions advance the
sequence number identically. -/

/-- RFC 9846 §5.4 (Record Padding) permits `2^14` content-and-padding bytes
followed by the single inner content-type byte: the full encoded
`TLSInnerPlaintext` must not exceed `2^14 + 1` octets. This limit is
intentionally independent of the larger `TLSCiphertext` expansion allowance. -/
theorem maxInnerPlaintextLength_eq :
    maxInnerPlaintextLength = maxPlaintextLength + 1 := rfl

/-- No TLS content-type byte is zero, so the inner content type is never
mistaken for padding. -/
theorem ContentType.toUInt8_ne_zero (ct : ContentType) : ct.toUInt8 ≠ 0 := by
  cases ct <;> decide

theorem size_zeroBytes (count : Nat) : (zeroBytes count).size = count := by
  exact Array.size_replicate

theorem get!_zeroBytes {count i : Nat} (h : i < count) :
    (zeroBytes count).get! i = 0 := by
  show (Array.replicate count (0 : UInt8))[i]! = 0
  rw [getElem!_pos _ _ (by simpa using h), Array.getElem_replicate]

theorem size_innerPlaintext (ct : ContentType) (fragment : ByteArray)
    (paddingLength : Nat) :
    (innerPlaintext ct fragment paddingLength).size =
      fragment.size + 1 + paddingLength := by
  simp [innerPlaintext, ByteArray.size_append, ByteArray.size_push,
    size_zeroBytes]

/-- Every successful `seal` respected the RFC 9846 `TLSInnerPlaintext` bound. -/
theorem seal_innerPlaintext_size_le {keys next : TrafficKeys}
    {contentType : ContentType} {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    (innerPlaintext contentType fragment paddingLength).size ≤
      maxInnerPlaintextLength := by
  unfold «seal» at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hinner
        rw [size_innerPlaintext]
        omega

/-- Every successful `open` authenticated and decrypted an inner plaintext no
larger than the RFC 9846 limit. The subtraction removes the AEAD tag from the
wire fragment length. -/
theorem open_innerPlaintext_size_le {keys next : TrafficKeys} {record : RawRecord}
    {plaintext : Plaintext} (h : «open» keys record = .ok (next, plaintext)) :
    record.fragment.size - aeadTagLength ≤ maxInnerPlaintextLength := by
  unfold «open» at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · rename_i inner hdecrypt
                  split at h
                  · cases h
                  · rename_i hsize
                    split at h
                    · cases h
                    · rename_i hinner
                      have heq : inner.size =
                          record.fragment.size - aeadTagLength :=
                        Decidable.of_not_not hsize
                      omega

private theorem get!_append_right {a b : ByteArray} {i : Nat}
    (h1 : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b).get! i = b.get! (i - a.size) := by
  rw [get!_eq_getElem (by rw [ByteArray.size_append]; omega),
    get!_eq_getElem (by omega),
    ByteArray.getElem_append_right h1]

/-- The inner content-type byte sits directly after the content. -/
private theorem get!_innerPlaintext_type (ct : ContentType)
    (fragment : ByteArray) (paddingLength : Nat) :
    (innerPlaintext ct fragment paddingLength).get! fragment.size =
      ct.toUInt8 := by
  unfold innerPlaintext
  rw [get!_append_left (by rw [ByteArray.size_push]; omega),
    get!_push (by omega), if_neg (by omega)]

/-- Every byte after the inner content type is zero padding. -/
private theorem get!_innerPlaintext_pad {ct : ContentType}
    {fragment : ByteArray} {paddingLength i : Nat}
    (hlo : fragment.size + 1 ≤ i) (hhi : i < fragment.size + 1 + paddingLength) :
    (innerPlaintext ct fragment paddingLength).get! i = 0 := by
  unfold innerPlaintext
  rw [get!_append_right (by rw [ByteArray.size_push]; omega)
    (by rw [ByteArray.size_push, size_zeroBytes]; omega)]
  rw [ByteArray.size_push]
  exact get!_zeroBytes (by omega)

private theorem lastNonZero_innerPlaintext (ct : ContentType)
    (fragment : ByteArray) (paddingLength : Nat) :
    ∀ k, k ≤ paddingLength →
      lastNonZero (innerPlaintext ct fragment paddingLength)
          (fragment.size + 1 + k) =
        some fragment.size := by
  intro k
  induction k with
  | zero =>
      intro _
      show lastNonZero _ (fragment.size + 1) = _
      simp only [lastNonZero, get!_innerPlaintext_type]
      rw [if_pos (by
        cases ct <;> decide)]
  | succ n ih =>
      intro hk
      show lastNonZero (innerPlaintext ct fragment paddingLength)
        ((fragment.size + 1 + n) + 1) = some fragment.size
      simp only [lastNonZero]
      rw [get!_innerPlaintext_pad (by omega) (by omega),
        if_neg (by decide)]
      exact ih (by omega)

/-- The padding scan finds exactly the inner content-type position. -/
theorem findInnerContentType_innerPlaintext (ct : ContentType)
    (fragment : ByteArray) (paddingLength : Nat) :
    findInnerContentType (innerPlaintext ct fragment paddingLength) =
      some fragment.size := by
  unfold findInnerContentType
  rw [size_innerPlaintext]
  exact lastNonZero_innerPlaintext ct fragment paddingLength paddingLength
    (Nat.le_refl paddingLength)

private theorem get!_extract {a : ByteArray} {start stop i : Nat}
    (hstop : stop ≤ a.size) (h : i < stop - start) :
    (a.extract start stop).get! i = a.get! (start + i) := by
  have hsz : i < (a.extract start stop).size := by
    rw [ByteArray.size_extract]
    omega
  rw [get!_eq_getElem hsz, ByteArray.getElem_extract,
    get!_eq_getElem (show start + i < a.size by omega)]

/-- Truncating the inner plaintext at the content-type position recovers the
original fragment. -/
private theorem extract_innerPlaintext (ct : ContentType)
    (fragment : ByteArray) (paddingLength : Nat) :
    (innerPlaintext ct fragment paddingLength).extract 0 fragment.size =
      fragment := by
  apply ext_get!
  · rw [ByteArray.size_extract, size_innerPlaintext]
    omega
  · intro i hi
    have hi' : i < fragment.size := by
      rw [ByteArray.size_extract, size_innerPlaintext] at hi
      omega
    have hstop : fragment.size ≤ (innerPlaintext ct fragment paddingLength).size := by
      rw [size_innerPlaintext]
      omega
    rw [get!_extract hstop (by omega), Nat.zero_add]
    unfold innerPlaintext
    rw [get!_append_left (by rw [ByteArray.size_push]; omega),
      get!_push (by omega), if_pos hi']

/-- **`seal` advances the sequence number exactly once** and preserves the
secret, key, and IV: the returned traffic state is the input with `seq`
incremented and nothing else changed. -/
theorem seal_keys {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    next = { keys with seq := keys.seq + 1 } := by
  unfold «seal» at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i nextKeys hadv
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rw [← h.1]
                exact (advance_ok_iff.mp hadv).2

theorem seal_seq {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    next.seq = keys.seq + 1 := by
  rw [seal_keys h]

theorem seal_key_eq {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    next.key = keys.key := by
  rw [seal_keys h]

theorem seal_iv_eq {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    next.iv = keys.iv := by
  rw [seal_keys h]

theorem seal_secret_eq {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    next.secret = keys.secret := by
  rw [seal_keys h]

/-- **`seal` never revisits a sequence number**: it refuses to protect a record
once the counter is exhausted, so the number increases by one *without
wrapping*. This is what turns single-threaded key state into nonce
non-reuse. -/
theorem seal_seq_succ {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    next.seq.toNat = keys.seq.toNat + 1 := by
  have hkeys := seal_keys h
  have hne : keys.seq ≠ (0xffffffffffffffff : UInt64) := by
    unfold «seal» at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i nextKeys hadv
            have bound := (advance_ok_iff.mp hadv).1
            intro final
            rw [final] at bound
            revert bound; cases keys.suite <;> decide
  rw [hkeys]
  show (keys.seq + 1).toNat = keys.seq.toNat + 1
  have hlt : keys.seq.toNat < 2 ^ 64 := UInt64.toNat_lt keys.seq
  have hmax : keys.seq.toNat ≠ 2 ^ 64 - 1 := fun hc =>
    hne (UInt64.toNat_inj.mp (by rw [hc]; rfl))
  rw [UInt64.toNat_add]
  show (keys.seq.toNat + (1 : UInt64).toNat) % 2 ^ 64 = keys.seq.toNat + 1
  rw [show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- A successful `seal` consumed exactly the epoch's nonce for the sequence
number it was applied at. -/
theorem seal_nonce {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    keys.nonce = .ok (nonceOf keys.iv keys.seq) := by
  unfold «seal» at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i nonce hnonce
              rw [hnonce, TrafficKeys.nonce_eq hnonce]

/-- **`open` inverts `seal`, modulo the opaque AEAD.** `haead` states that
the selected provider round-trips on identical key, nonce, and additional data
when encryption returns the expected size. Invalid inputs and native failures
are not assumed to encrypt successfully. Under that assumption, a successful `seal`
produced the wire encoding of a single well-formed TLSCiphertext record, and
`open` under the same initial keys returns the original content type,
fragment, and padding length together with the identically advanced traffic
state. -/
theorem open_seal
    (haead : ∀ (suite : CipherSuite) key nonce aad plaintext,
      (suite.encrypt key nonce aad plaintext).size = plaintext.size + aeadTagLength →
      suite.decrypt key nonce aad
          (suite.encrypt key nonce aad plaintext) =
        some plaintext)
    {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    ∃ ciphertext : ByteArray,
      wire = encodeHeader .applicationData legacyRecordVersion
          ciphertext.size ++ ciphertext ∧
      RawRecord.WellFormed ⟨.applicationData, legacyRecordVersion, ciphertext⟩ ∧
      «open» keys ⟨.applicationData, legacyRecordVersion, ciphertext⟩ =
        .ok (next, { contentType, fragment, paddingLength }) := by
  unfold «seal» at h
  split at h
  · cases h
  · rename_i u hval
    split at h
    · cases h
    · rename_i hfrag
      split at h
      · cases h
      · rename_i hinnerLen
        split at h
        · cases h
        · rename_i nextKeys hadv
          split at h
          · cases h
          · rename_i hctLen
            split at h
            · cases h
            · rename_i nonce hnonce
              split at h
              · cases h
              · rename_i hsize
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨hnext, hwire⟩ := h
                have hcs : (sealedCiphertext keys contentType fragment
                    paddingLength nonce).size =
                    fragment.size + 1 + paddingLength + aeadTagLength :=
                  Decidable.of_not_not hsize
                refine ⟨sealedCiphertext keys contentType fragment
                  paddingLength nonce, ?_, ?_, ?_⟩
                · rw [← hwire, hcs]
                · show aeadTagLength + 1 ≤
                      (sealedCiphertext keys contentType fragment paddingLength
                        nonce).size ∧
                    (sealedCiphertext keys contentType fragment paddingLength
                      nonce).size ≤ maxCiphertextLength
                  rw [hcs]
                  exact ⟨by omega, Nat.le_of_not_lt hctLen⟩
                · have hdec : keys.suite.decrypt keys.key nonce
                      (RawRecord.header ⟨.applicationData, legacyRecordVersion,
                        sealedCiphertext keys contentType fragment paddingLength
                          nonce⟩)
                      (sealedCiphertext keys contentType fragment paddingLength
                        nonce) =
                      some (innerPlaintext contentType fragment
                        paddingLength) := by
                    rw [show RawRecord.header ⟨.applicationData,
                        legacyRecordVersion, sealedCiphertext keys contentType
                          fragment paddingLength nonce⟩ =
                        encodeHeader .applicationData legacyRecordVersion
                          (sealedCiphertext keys contentType fragment
                            paddingLength nonce).size from rfl]
                    rw [hcs]
                    rw [show sealedCiphertext keys contentType fragment
                        paddingLength nonce =
                        keys.suite.encrypt keys.key nonce
                          (encodeHeader .applicationData legacyRecordVersion
                            (fragment.size + 1 + paddingLength +
                              aeadTagLength))
                          (innerPlaintext contentType fragment paddingLength)
                      from rfl]
                    apply haead keys.suite keys.key nonce _ _
                    simpa only [sealedCiphertext, size_innerPlaintext] using hcs
                  have hg_short : ¬(fragment.size + 1 + paddingLength +
                      aeadTagLength < aeadTagLength + 1) := by
                    omega
                  have hsub : fragment.size + 1 + paddingLength +
                      aeadTagLength - aeadTagLength =
                      fragment.size + 1 + paddingLength := by
                    omega
                  have hpad : fragment.size + 1 + paddingLength -
                      fragment.size - 1 = paddingLength := by
                    omega
                  unfold «open»
                  simp only [hval, hadv, hnonce, hdec, hcs, hnext, hsub, hpad,
                    hctLen, hg_short, hinnerLen, hfrag,
                    size_innerPlaintext, findInnerContentType_innerPlaintext,
                    get!_innerPlaintext_type, ContentType.ofUInt8?_toUInt8,
                    extract_innerPlaintext]
                  simp
                  decide

/-- **Record-layer round trip**: the wire bytes of a successful `seal` frame
back (via `decodeStep`) as exactly one record with no residual, and that
record `open`s — under the AEAD round-trip assumption — to the original
plaintext with the identically advanced keys. -/
theorem decodeStep_seal_open
    (haead : ∀ (suite : CipherSuite) key nonce aad plaintext,
      (suite.encrypt key nonce aad plaintext).size = plaintext.size + aeadTagLength →
      suite.decrypt key nonce aad
          (suite.encrypt key nonce aad plaintext) =
        some plaintext)
    {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    ∃ record : RawRecord,
      decodeStep wire = .ok (some (record, ByteArray.empty)) ∧
      «open» keys record =
        .ok (next, { contentType, fragment, paddingLength }) := by
  obtain ⟨ciphertext, hwire, hwf, hopen⟩ := open_seal haead h
  refine ⟨⟨.applicationData, legacyRecordVersion, ciphertext⟩, ?_, hopen⟩
  have hencode : wire =
      RawRecord.encode ⟨.applicationData, legacyRecordVersion, ciphertext⟩ ++
        ByteArray.empty := by
    rw [ByteArray.append_empty, hwire]
    rfl
  rw [hencode]
  exact decodeStep_encode_append ByteArray.empty hwf

/-! ## Nonce non-reuse across a connection

No theorem about `seal` *alone* can establish that a connection never reuses a
nonce: a Lean `TrafficKeys` is an ordinary value, so a caller who keeps a copy
can seal twice at the same sequence number. Non-reuse is a property of a *run*
of the write path — of the sequence of `seal` calls a state machine actually
performs, each applied to the state the previous one returned.

`WriteRun` is that run, made explicit: it records every record protected, the
nonce it consumed, and the traffic-secret epoch that consumed it. Sequence
numbers restart at zero on every KeyUpdate (`TrafficKeys.seq_update`), so nonces
*do* repeat across epochs; the trace is therefore tagged by epoch secret and the
theorem is scoped accordingly. `WriteRun.nodup` is the result: the tagged trace
of any run has no repeats if the concrete traffic-secret byte strings in that
finite run are distinct (`secrets.Nodup`). This is intentionally a trace-local
condition. A fixed-size KDF cannot be globally injective, so the key schedule's
structural order does not discharge it deterministically. -/

/-- The preallocated copy loop in both engines' `concatByteArrays`. The two
implementations reduce to this definition, so the proof also covers the exact
bytes returned by multi-record application writes. -/
@[expose] def concatWire (parts : Array ByteArray) : ByteArray := Id.run do
  let total := parts.foldl (fun size part => size + part.size) 0
  let mut out := ByteArray.mk (Array.replicate total 0)
  let mut offset := 0
  for part in parts do
    out := part.copySlice 0 out offset part.size
    offset := offset + part.size
  return out

private theorem size_le_total (parts : List ByteArray) (n : Nat) :
    n ≤ parts.foldl (fun size part => size + part.size) n := by
  induction parts generalizing n with
  | nil => exact Nat.le_refl _
  | cons part _ ih => exact Nat.le_trans (Nat.le_add_right n part.size) (ih _)

/-- The copy loop preserves the prefix already written and fills the remaining
space with the concatenation of the remaining parts. -/
private theorem copyParts_eq (parts : List ByteArray) (pre dest : ByteArray)
    (hsize : dest.size = parts.foldl (fun n part => n + part.size) pre.size)
    (hwritten : dest.extract 0 pre.size = pre) :
    (parts.foldl (fun (b : MProd Nat ByteArray) part =>
      ⟨b.fst + part.size, part.copySlice 0 b.snd b.fst part.size⟩)
      ⟨pre.size, dest⟩).snd = parts.foldl (· ++ ·) pre := by
  induction parts generalizing pre dest with
  | nil =>
      simp only [List.foldl_nil] at *
      rwa [← hsize, ByteArray.extract_zero_size] at hwritten
  | cons part rest ih =>
      simp only [List.foldl_cons, ByteArray.copySlice_eq_append, hwritten, Nat.zero_add,
        ByteArray.extract_zero_size, ByteArray.size_data, Nat.sub_zero, Nat.min_self] at *
      have bound : pre.size + part.size ≤ dest.size := by
        rw [hsize]
        exact size_le_total rest _
      rw [← ByteArray.size_append]
      apply ih
      · simp only [ByteArray.size_append, ByteArray.size_extract, Nat.min_self]
        omega
      · exact ByteArray.extract_append_eq_left rfl

private theorem concatWire_eq (parts : Array ByteArray) :
    concatWire parts = parts.foldl (· ++ ·) ByteArray.empty := by
  simp only [concatWire, pure_bind, Array.forIn_pure_yield_eq_foldl, ← Array.foldl_toList]
  exact copyParts_eq parts.toList .empty ⟨Array.replicate _ 0⟩
    Array.size_replicate (by simp)

theorem concatWire_empty : concatWire #[] = ByteArray.empty := rfl

theorem concatWire_push (parts : Array ByteArray) (w : ByteArray) :
    concatWire (parts.push w) = concatWire parts ++ w := by
  rw [concatWire_eq, concatWire_eq, Array.foldl_push]

/-- The sole unprotected record permitted after installation of write keys
(RFC 8446 §D.4). -/
@[expose] def compatCCS : ByteArray := ⟨#[0x14, 0x03, 0x03, 0x00, 0x01, 0x01]⟩

theorem encodePlaintext_compatCCS :
    encodePlaintext .changeCipherSpec (ByteArray.mk #[1]) = .ok compatCCS := by
  rfl

/-- Even before key installation, only a framed plaintext handshake or fatal
alert can precede the rest of the run. In particular, a ciphertext cannot be
absorbed into an unconstrained prefix when starting from `none`. -/
inductive PlainWrite : Option TrafficKeys → ByteArray → Prop where
  | handshake {fragment wire : ByteArray}
      (h : encodePlaintext .handshake fragment = .ok wire) : PlainWrite none wire
  | alert {description : UInt8} {wire : ByteArray}
      (h : encodePlaintext .alert (ByteArray.mk #[2, description]) = .ok wire) :
      PlainWrite none wire
  | ccs {src : Option TrafficKeys} : PlainWrite src compatCCS

theorem PlainWrite.of_ccs {src : Option TrafficKeys} {wire : ByteArray}
    (h : encodePlaintext .changeCipherSpec (ByteArray.mk #[1]) = .ok wire) :
    PlainWrite src wire := by
  rw [encodePlaintext_compatCCS] at h
  cases h
  exact .ccs

/-- A write-side run of one connection direction.
`WriteRun before after secrets nonces wire` holds when a state machine starting from
write traffic state `before` (`none` when no epoch has been installed yet)
reached `after` by protecting records, using the traffic-secret epochs `secrets`
(oldest first) and consuming exactly `nonces`, in order, each paired with the
secret of the epoch that consumed it. The final index is the exact byte stream
produced by the steps, including any permitted plaintext records.

Every step is pinned to the executable record layer: `protect` carries an actual
successful `seal` of the state the previous step returned, together with the
`TrafficKeys.nonce` that `seal` used. Nothing here models the record layer — a
`WriteRun` witness *is* a certificate about real `seal` calls. -/
inductive WriteRun : Option TrafficKeys → Option TrafficKeys → List ByteArray →
    List (ByteArray × ByteArray) → ByteArray → Prop where
  /-- No traffic epoch was ever installed, so nothing was protected. -/
  | idle : WriteRun none none [] [] .empty
  /-- The run ends in epoch `keys` without protecting anything more. -/
  | done (keys : TrafficKeys) : WriteRun (some keys) (some keys) [keys.secret] [] .empty
  /-- Discard the last epoch. There is no continuation and no extra nonce. -/
  | terminate (keys : TrafficKeys) : WriteRun (some keys) none [keys.secret] [] .empty
  | plain {src dst : Option TrafficKeys} {wire rest : ByteArray}
      {secrets : List ByteArray} {nonces : List (ByteArray × ByteArray)}
      (hw : PlainWrite src wire) (hrest : WriteRun src dst secrets nonces rest) :
      WriteRun src dst secrets nonces (wire ++ rest)
  /-- One record protected under the current epoch: `seal` consumed exactly the
  epoch's nonce at its current sequence number and returned the state the rest
  of the run continues from. -/
  | protect {keys next : TrafficKeys} {dst : Option TrafficKeys}
      {contentType : ContentType} {fragment wire nonce : ByteArray}
      {paddingLength : Nat} {secrets : List ByteArray}
      {nonces : List (ByteArray × ByteArray)} {rest : ByteArray}
      (hnonce : keys.nonce = .ok nonce)
      (hseal : «seal» keys contentType fragment paddingLength = .ok (next, wire))
      (hrest : WriteRun (some next) dst secrets nonces rest) :
      WriteRun (some keys) dst secrets ((keys.secret, nonce) :: nonces) (wire ++ rest)
  /-- The current epoch is abandoned for a fresh one: `TrafficKeys.update` after
  a KeyUpdate, or the key schedule's handshake → application transition. The new
  epoch is unconstrained here; distinctness of the concrete secret byte strings
  used by this finite run is exactly the `secrets.Nodup` hypothesis of
  `WriteRun.nodup`. -/
  | rekey {keys next : TrafficKeys} {dst : Option TrafficKeys}
      {secrets : List ByteArray} {nonces : List (ByteArray × ByteArray)} {rest : ByteArray}
      (hrest : WriteRun (some next) dst secrets nonces rest) :
      WriteRun (some keys) dst (keys.secret :: secrets) nonces rest
  /-- The first epoch is installed without emitting bytes. -/
  | install {keys : TrafficKeys} {dst : Option TrafficKeys}
      {secrets : List ByteArray} {nonces : List (ByteArray × ByteArray)} {rest : ByteArray}
      (hrest : WriteRun (some keys) dst secrets nonces rest) :
      WriteRun none dst secrets nonces rest

/-- The epoch a run starts in heads its epoch list. -/
theorem WriteRun.secrets_head {keys : TrafficKeys} {dst : Option TrafficKeys}
    {secrets : List ByteArray} {nonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : WriteRun (some keys) dst secrets nonces wire) :
    ∃ rest, secrets = keys.secret :: rest := by
  generalize hsrc : (some keys : Option TrafficKeys) = src at h
  induction h generalizing keys with
  | idle => cases hsrc
  | done k | terminate k => cases hsrc; exact ⟨[], rfl⟩
  | protect hnonce hseal hrest ih =>
      cases hsrc
      obtain ⟨rest, hrest'⟩ := ih rfl
      exact ⟨rest, by rw [hrest', seal_secret_eq hseal]⟩
  | rekey hrest ih => cases hsrc; exact ⟨_, rfl⟩
  | install hrest ih => cases hsrc
  | plain _ _ ih => exact ih hsrc

/-- Every nonce a run consumes is attributed to one of the run's epochs. -/
theorem WriteRun.mem_secrets {src dst : Option TrafficKeys}
    {secrets : List ByteArray} {nonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : WriteRun src dst secrets nonces wire) : ∀ p ∈ nonces, p.1 ∈ secrets := by
  induction h with
  | idle => intro p hp; cases hp
  | done k | terminate k => intro p hp; cases hp
  | protect hnonce hseal hrest ih =>
      intro p hp
      cases hp with
      | head =>
          obtain ⟨rest, hrest'⟩ := WriteRun.secrets_head hrest
          rw [hrest', seal_secret_eq hseal]
          exact List.mem_cons_self
      | tail _ hp => exact ih p hp
  | rekey hrest ih => intro p hp; exact List.mem_cons_of_mem _ (ih p hp)
  | install hrest ih => exact ih
  | plain _ _ ih => exact ih

/-- Everything a run still consumes under the epoch it is currently in uses that
epoch's IV at a sequence number at or after the current one. Records protected
under a *later* epoch carry that epoch's secret, and the epochs are distinct, so
they cannot masquerade as this one. -/
theorem WriteRun.mem_epoch {keys : TrafficKeys} {dst : Option TrafficKeys}
    {secrets : List ByteArray} {nonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : WriteRun (some keys) dst secrets nonces wire) (hfresh : secrets.Nodup) :
    ∀ p ∈ nonces, p.1 = keys.secret →
      ∃ s : UInt64, keys.seq.toNat ≤ s.toNat ∧ p.2 = nonceOf keys.iv s := by
  generalize hsrc : (some keys : Option TrafficKeys) = src at h
  induction h generalizing keys with
  | idle => cases hsrc
  | done k | terminate k => intro p hp; cases hp
  | protect hnonce hseal hrest ih =>
      cases hsrc
      intro p hp _
      cases hp with
      | head => exact ⟨_, Nat.le_refl _, TrafficKeys.nonce_eq hnonce⟩
      | tail _ hp =>
          obtain ⟨s, hle, heq⟩ :=
            ih hfresh rfl p hp (by rw [seal_secret_eq hseal]; assumption)
          refine ⟨s, ?_, ?_⟩
          · rw [seal_seq_succ hseal] at hle; omega
          · rw [heq, seal_iv_eq hseal]
  | rekey hrest ih =>
      cases hsrc
      intro p hp hp1
      exact absurd (hp1 ▸ WriteRun.mem_secrets hrest p hp)
        (List.nodup_cons.mp hfresh).1
  | install hrest ih => cases hsrc
  | plain _ _ ih => exact ih hfresh hsrc

/-- **Nonce non-reuse.** Across a whole write-side run, no two records were
protected under the same traffic secret with the same nonce.

Within one epoch this is forced by the implementation: `seal` uses the nonce of
the current sequence number and returns the state with that number advanced
without wrapping (`seal_seq_succ`), and for a fixed static IV the nonce
determines the sequence number (`nonceOf_inj`, from `sequenceBytes` injectivity).
Across epochs it rests on the single hypothesis `hfresh`: the traffic secrets the
connection used in this finite trace are distinct. This is not derived from a
global injectivity property of HKDF: no fixed-size KDF has such a property.
Cryptographic collision resistance justifies treating `hfresh` as overwhelmingly
likely for a feasible connection, but it is not a deterministic Lean theorem
about the opaque HACL\* binding. -/
theorem WriteRun.nodup {src dst : Option TrafficKeys}
    {secrets : List ByteArray} {nonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : WriteRun src dst secrets nonces wire) (hfresh : secrets.Nodup) :
    nonces.Nodup := by
  induction h with
  | idle => exact List.nodup_nil
  | done k | terminate k => exact List.nodup_nil
  | protect hnonce hseal hrest ih =>
      rename_i keys next _ _ _ _ nonce _ _ _ _
      refine List.nodup_cons.mpr ⟨?_, ih hfresh⟩
      intro hmem
      obtain ⟨s, hle, heq⟩ :=
        WriteRun.mem_epoch hrest hfresh _ hmem (seal_secret_eq hseal).symm
      have hnonce' : nonce = nonceOf keys.iv keys.seq :=
        TrafficKeys.nonce_eq hnonce
      rw [seal_iv_eq hseal] at heq
      have hseq : keys.seq = s := nonceOf_inj (by rw [← hnonce', ← heq])
      rw [seal_seq_succ hseal, ← hseq] at hle
      omega
  | rekey hrest ih => exact ih (List.nodup_cons.mp hfresh).2
  | install hrest ih => exact ih hfresh
  | plain _ _ ih => exact ih hfresh

/-! ### The actual AEAD key--nonce trace

`WriteRun` deliberately tags each consumed nonce with its traffic secret because
that is the identity refined by the TLS key schedule.  AEAD nonce-misuse safety,
however, is scoped by the concrete AEAD key rather than by the secret from which
that key was derived.  `AeadWriteRun` records the same executable `seal` steps
with `(keys.key, nonce)` pairs and therefore exposes the cryptographically
relevant trace directly.

Distinct traffic secrets do not deterministically imply distinct derived AEAD
keys.  Accordingly, `AeadWriteRun.nodup` uses its own finite, explicit
sufficient condition: the concrete AEAD keys of the epochs in this run are
pairwise distinct. -/

/-- A write-side run whose trace is tagged by the actual AEAD key used for each
record. `aeadKeys` lists the concrete AEAD key of every epoch, oldest first;
`keyNonces` lists the `(AEAD key, nonce)` pair consumed by each successful
`seal`, in wire order. The wire index includes every byte, including
pre-key plaintext and any compatibility CCS. -/
inductive AeadWriteRun : Option TrafficKeys → Option TrafficKeys →
    List ByteArray → List (ByteArray × ByteArray) → ByteArray → Prop where
  | idle : AeadWriteRun none none [] [] .empty
  | done (keys : TrafficKeys) :
      AeadWriteRun (some keys) (some keys) [keys.key] [] .empty
  /-- Discard the last epoch. There is no continuation and no extra nonce. -/
  | terminate (keys : TrafficKeys) : AeadWriteRun (some keys) none [keys.key] [] .empty
  | plain {src dst : Option TrafficKeys} {wire rest : ByteArray}
      {aeadKeys : List ByteArray} {keyNonces : List (ByteArray × ByteArray)}
      (hw : PlainWrite src wire) (hrest : AeadWriteRun src dst aeadKeys keyNonces rest) :
      AeadWriteRun src dst aeadKeys keyNonces (wire ++ rest)
  | protect {keys next : TrafficKeys} {dst : Option TrafficKeys}
      {contentType : ContentType} {fragment wire nonce : ByteArray}
      {paddingLength : Nat} {aeadKeys : List ByteArray}
      {keyNonces : List (ByteArray × ByteArray)} {rest : ByteArray}
      (hnonce : keys.nonce = .ok nonce)
      (hseal : «seal» keys contentType fragment paddingLength = .ok (next, wire))
      (hrest : AeadWriteRun (some next) dst aeadKeys keyNonces rest) :
      AeadWriteRun (some keys) dst aeadKeys ((keys.key, nonce) :: keyNonces) (wire ++ rest)
  | rekey {keys next : TrafficKeys} {dst : Option TrafficKeys}
      {aeadKeys : List ByteArray} {keyNonces : List (ByteArray × ByteArray)} {rest : ByteArray}
      (hrest : AeadWriteRun (some next) dst aeadKeys keyNonces rest) :
      AeadWriteRun (some keys) dst (keys.key :: aeadKeys) keyNonces rest
  | install {keys : TrafficKeys} {dst : Option TrafficKeys}
      {aeadKeys : List ByteArray} {keyNonces : List (ByteArray × ByteArray)} {rest : ByteArray}
      (hrest : AeadWriteRun (some keys) dst aeadKeys keyNonces rest) :
      AeadWriteRun none dst aeadKeys keyNonces rest

/-- Forget the key-schedule tag of a `WriteRun` and recover the trace of actual
AEAD key--nonce pairs for the same successful `seal` steps.  The final equality
makes explicit that this conversion preserves the nonce sequence exactly; only
the first component of each trace entry changes. -/
theorem WriteRun.toAeadWriteRun {src dst : Option TrafficKeys}
    {secrets : List ByteArray} {nonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : WriteRun src dst secrets nonces wire) :
    ∃ aeadKeys keyNonces,
      AeadWriteRun src dst aeadKeys keyNonces wire ∧
        keyNonces.map Prod.snd = nonces.map Prod.snd := by
  induction h with
  | idle => exact ⟨[], [], AeadWriteRun.idle, rfl⟩
  | terminate keys => exact ⟨[keys.key], [], .terminate keys, rfl⟩
  | done keys => exact ⟨[keys.key], [], AeadWriteRun.done keys, rfl⟩
  | protect hnonce hseal hrest ih =>
      obtain ⟨aeadKeys, keyNonces, haead, hnonces⟩ := ih
      exact ⟨aeadKeys, (_, _) :: keyNonces,
        AeadWriteRun.protect hnonce hseal haead, by simp [hnonces]⟩
  | rekey hrest ih =>
      obtain ⟨aeadKeys, keyNonces, haead, hnonces⟩ := ih
      exact ⟨_ :: aeadKeys, keyNonces, AeadWriteRun.rekey haead, hnonces⟩
  | install hrest ih =>
      obtain ⟨aeadKeys, keyNonces, haead, hnonces⟩ := ih
      exact ⟨aeadKeys, keyNonces, AeadWriteRun.install haead, hnonces⟩
  | plain hw _ ih =>
      obtain ⟨aeadKeys, keyNonces, haead, hnonces⟩ := ih
      exact ⟨aeadKeys, keyNonces, .plain hw haead, hnonces⟩

private theorem AeadWriteRun.keys_head {keys : TrafficKeys}
    {dst : Option TrafficKeys} {aeadKeys : List ByteArray}
    {keyNonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : AeadWriteRun (some keys) dst aeadKeys keyNonces wire) :
    ∃ rest, aeadKeys = keys.key :: rest := by
  generalize hsrc : (some keys : Option TrafficKeys) = src at h
  induction h generalizing keys with
  | idle => cases hsrc
  | done k | terminate k => cases hsrc; exact ⟨[], rfl⟩
  | protect hnonce hseal hrest ih =>
      cases hsrc
      obtain ⟨rest, hrest'⟩ := ih rfl
      exact ⟨rest, by rw [hrest', seal_key_eq hseal]⟩
  | rekey hrest ih => cases hsrc; exact ⟨_, rfl⟩
  | install hrest ih => cases hsrc
  | plain _ _ ih => exact ih hsrc

private theorem AeadWriteRun.mem_keys {src dst : Option TrafficKeys}
    {aeadKeys : List ByteArray} {keyNonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : AeadWriteRun src dst aeadKeys keyNonces wire) :
    ∀ p ∈ keyNonces, p.1 ∈ aeadKeys := by
  induction h with
  | idle => intro p hp; cases hp
  | done keys | terminate keys => intro p hp; cases hp
  | protect hnonce hseal hrest ih =>
      intro p hp
      cases hp with
      | head =>
          obtain ⟨rest, hrest'⟩ := AeadWriteRun.keys_head hrest
          rw [hrest', seal_key_eq hseal]
          exact List.mem_cons_self
      | tail _ hp => exact ih p hp
  | rekey hrest ih => intro p hp; exact List.mem_cons_of_mem _ (ih p hp)
  | install hrest ih => exact ih
  | plain _ _ ih => exact ih

private theorem AeadWriteRun.mem_epoch {keys : TrafficKeys}
    {dst : Option TrafficKeys} {aeadKeys : List ByteArray}
    {keyNonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : AeadWriteRun (some keys) dst aeadKeys keyNonces wire)
    (hfresh : aeadKeys.Nodup) :
    ∀ p ∈ keyNonces, p.1 = keys.key →
      ∃ s : UInt64, keys.seq.toNat ≤ s.toNat ∧
        p.2 = nonceOf keys.iv s := by
  generalize hsrc : (some keys : Option TrafficKeys) = src at h
  induction h generalizing keys with
  | idle => cases hsrc
  | done k | terminate k => intro p hp; cases hp
  | protect hnonce hseal hrest ih =>
      cases hsrc
      intro p hp _
      cases hp with
      | head => exact ⟨_, Nat.le_refl _, TrafficKeys.nonce_eq hnonce⟩
      | tail _ hp =>
          obtain ⟨s, hle, heq⟩ :=
            ih hfresh rfl p hp (by rw [seal_key_eq hseal]; assumption)
          refine ⟨s, ?_, ?_⟩
          · rw [seal_seq_succ hseal] at hle; omega
          · rw [heq, seal_iv_eq hseal]
  | rekey hrest ih =>
      cases hsrc
      intro p hp hp1
      exact absurd (hp1 ▸ AeadWriteRun.mem_keys hrest p hp)
        (List.nodup_cons.mp hfresh).1
  | install hrest ih => cases hsrc
  | plain _ _ ih => exact ih hfresh hsrc

/-- **AEAD key--nonce non-reuse.** If the concrete AEAD keys installed by the
epochs of a finite executable write run are pairwise distinct, no two records
in that run use the same `(AEAD key, nonce)` pair.  Within an epoch this follows
unconditionally from sequence advancement and nonce injectivity; `hfresh` is
the explicit sufficient collision condition across epochs. -/
theorem AeadWriteRun.nodup {src dst : Option TrafficKeys}
    {aeadKeys : List ByteArray} {keyNonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : AeadWriteRun src dst aeadKeys keyNonces wire)
    (hfresh : aeadKeys.Nodup) : keyNonces.Nodup := by
  induction h with
  | idle => exact List.nodup_nil
  | done keys | terminate keys => exact List.nodup_nil
  | protect hnonce hseal hrest ih =>
      rename_i keys next _ _ _ _ nonce _ _ _ _
      refine List.nodup_cons.mpr ⟨?_, ih hfresh⟩
      intro hmem
      obtain ⟨s, hle, heq⟩ :=
        AeadWriteRun.mem_epoch hrest hfresh _ hmem (seal_key_eq hseal).symm
      have hnonce' : nonce = nonceOf keys.iv keys.seq :=
        TrafficKeys.nonce_eq hnonce
      rw [seal_iv_eq hseal] at heq
      have hseq : keys.seq = s := nonceOf_inj (by rw [← hnonce', ← heq])
      rw [seal_seq_succ hseal, ← hseq] at hle
      omega
  | rekey hrest ih => exact ih (List.nodup_cons.mp hfresh).2
  | install hrest ih => exact ih hfresh
  | plain _ _ ih => exact ih hfresh

private theorem feed_single {wire : ByteArray} {record : RawRecord} (hw : record.WellFormed)
    (eq : wire = record.encode) :
    Decoder.feed {} wire = .ok ({}, #[record]) := by
  rw [eq, Decoder.feed_ok_iff]
  unfold Decoder.feedIncremental
  change decodePrefix (.empty ++ record.encode) #[] = _
  have h := decodeStep_encode_append .empty hw
  rw [ByteArray.append_empty] at h
  rw [ByteArray.empty_append, decodePrefix_eq, h]
  simp only
  rw [decodePrefix_eq]
  rfl

private theorem seal_frame {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    ∃ record : RawRecord, Decoder.feed {} wire = .ok ({}, #[record]) ∧
      (record.contentType == .applicationData) = true := by
  unfold «seal» at h
  repeat' first | split at h | cases h
  rename_i limit _ nonce _ hsize _
  have size := Decidable.of_not_not hsize
  let ct := sealedCiphertext keys contentType fragment paddingLength nonce
  have wf : RawRecord.WellFormed ⟨.applicationData, legacyRecordVersion, ct⟩ := by
    change aeadTagLength + 1 ≤ ct.size ∧ ct.size ≤ maxCiphertextLength
    rw [show ct.size = _ from size]
    exact ⟨by omega, Nat.le_of_not_lt limit⟩
  rw [← size]
  exact ⟨_, feed_single wf rfl, rfl⟩

private theorem PlainWrite.frame {src : Option TrafficKeys} {wire : ByteArray}
    (h : PlainWrite src wire) :
    ∃ record : RawRecord, Decoder.feed {} wire = .ok ({}, #[record]) ∧
      (record.contentType == .applicationData) = false := by
  suffices ∃ ct fragment, encodePlaintext ct fragment = .ok wire ∧
      (ct == .applicationData) = false by
    obtain ⟨ct, fragment, encoded, plain⟩ := this
    unfold encodePlaintext at encoded
    split at encoded
    · cases encoded
    · rename_i len
      cases encoded
      have wf : RawRecord.WellFormed ⟨ct, legacyRecordVersion, fragment⟩ := by
        cases ct <;> first | exact Nat.le_of_not_lt len | cases plain
      exact ⟨_, feed_single wf rfl, plain⟩
  cases h with
  | ccs => exact ⟨_, _, encodePlaintext_compatCCS, rfl⟩
  | alert hw | handshake hw => exact ⟨_, _, hw, rfl⟩

/-- Decoding the emitted stream consumes every byte. The number of outer
application-data records equals the number of nonce uses, even for a run that
begins before the first key installation. No AEAD round-trip premise is
needed to check record boundaries. -/
theorem AeadWriteRun.protected_count {src dst : Option TrafficKeys}
    {aeadKeys : List ByteArray} {keyNonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : AeadWriteRun src dst aeadKeys keyNonces wire) :
    ∃ records, Decoder.feed {} wire = .ok ({}, records) ∧
      keyNonces.length = records.toList.countP (fun r => r.contentType == .applicationData) := by
  induction h with
  | idle | done | terminate =>
      refine ⟨#[], ?_, rfl⟩
      rw [Decoder.feed_ok_iff]
      unfold Decoder.feedIncremental
      rw [decodePrefix_eq]
      rfl
  | install _ ih | rekey _ ih => exact ih
  | plain hw _ ih =>
      obtain ⟨record, decoded, ty⟩ := hw.frame
      obtain ⟨records, rest, count⟩ := ih
      refine ⟨_, Decoder.feed_append decoded rest, ?_⟩
      simp [ty, count]
  | protect _ hs _ ih =>
      obtain ⟨record, decoded, ty⟩ := seal_frame hs
      obtain ⟨records, rest, count⟩ := ih
      refine ⟨_, Decoder.feed_append decoded rest, ?_⟩
      simp [ty, count]

/-- With write keys installed, an empty nonce trace accounts for exactly zero
or more copies of the six-byte compatibility CCS. Rekeying cannot reset this
restriction, and a protected record always contributes a nonce. -/
theorem AeadWriteRun.protected_nonempty_of_wire {keys : TrafficKeys}
    {dst : Option TrafficKeys} {aeadKeys : List ByteArray}
    {keyNonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : AeadWriteRun (some keys) dst aeadKeys keyNonces wire) (hempty : keyNonces = []) :
    ∃ n : Nat, wire = (List.replicate n compatCCS).foldr (· ++ ·) ByteArray.empty := by
  generalize hsrc : (some keys : Option TrafficKeys) = src at h
  induction h generalizing keys with
  | idle | install => cases hsrc
  | done | terminate => exact ⟨0, rfl⟩
  | protect => cases hempty
  | rekey _ ih => exact ih hempty rfl
  | plain hw _ ih =>
      cases hsrc
      cases hw
      obtain ⟨n, rfl⟩ := ih hempty rfl
      exact ⟨n + 1, by rw [List.replicate_succ, List.foldr_cons]⟩

/-- Erasure changes only the final state. Every seal, epoch and byte is retained. -/
theorem WriteRun.eraseLast {src dst : Option TrafficKeys} {epochs : List ByteArray}
    {nonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : WriteRun src dst epochs nonces wire) :
    WriteRun src none epochs nonces wire := by
  induction h with
  | idle => exact .idle
  | done k | terminate k => exact .terminate k
  | plain hw _ ih => exact .plain hw ih
  | protect hn hs _ ih => exact .protect hn hs ih
  | rekey _ ih => exact .rekey ih
  | install _ ih => exact .install ih

/-- Erasure changes only the final state. Every seal, epoch and byte is retained. -/
theorem AeadWriteRun.eraseLast {src dst : Option TrafficKeys} {epochs : List ByteArray}
    {nonces : List (ByteArray × ByteArray)} {wire : ByteArray}
    (h : AeadWriteRun src dst epochs nonces wire) :
    AeadWriteRun src none epochs nonces wire := by
  induction h with
  | idle => exact .idle
  | done k | terminate k => exact .terminate k
  | plain hw _ ih => exact .plain hw ih
  | protect hn hs _ ih => exact .protect hn hs ih
  | rekey _ ih => exact .rekey ih
  | install _ ih => exact .install ih

/-- The write-side effect of one state-machine step, phrased as a transformer
over whatever the connection does next. Steps compose by `Extends.trans`, so a
whole run's `WriteRun` is assembled from one lemma per engine operation without
ever naming an intermediate trace. -/
def Extends (before after : Option TrafficKeys) (wire : ByteArray) : Prop :=
  ∀ dst secrets nonces rest, WriteRun after dst secrets nonces rest →
    ∃ opened emitted, WriteRun before dst (opened ++ secrets) (emitted ++ nonces) (wire ++ rest)

theorem Extends.plain {a : Option TrafficKeys} {wire : ByteArray}
    (hw : PlainWrite a wire) : Extends a a wire :=
  fun _ _ _ _ h => ⟨[], [], .plain hw h⟩

theorem Extends.refl (a : Option TrafficKeys) : Extends a a .empty :=
  fun _ _ _ _ h => ⟨[], [], by rwa [ByteArray.empty_append]⟩

theorem Extends.trans {a b c : Option TrafficKeys} {x y : ByteArray}
    (h1 : Extends a b x) (h2 : Extends b c y) : Extends a c (x ++ y) := by
  intro dst secrets nonces rest h
  obtain ⟨o2, e2, h2'⟩ := h2 dst secrets nonces rest h
  obtain ⟨o1, e1, h1'⟩ := h1 dst _ _ _ h2'
  exact ⟨o1 ++ o2, e1 ++ e2, by rwa [List.append_assoc, List.append_assoc, ByteArray.append_assoc]⟩

theorem Extends.protect {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire nonce : ByteArray} {paddingLength : Nat}
    (hnonce : keys.nonce = .ok nonce)
    (hseal : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    Extends (some keys) (some next) wire :=
  fun _ _ _ _ h => ⟨[], [(keys.secret, nonce)], WriteRun.protect hnonce hseal h⟩

/-- Protecting one record with the state machine's own write keys, storing the
returned state back. -/
theorem Extends.of_seal {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    Extends (some keys) (some next) wire :=
  Extends.protect (seal_nonce h) h

/-- Replacing the write epoch outright (KeyUpdate, or handshake → application
traffic keys). -/
theorem Extends.rekey (keys next : TrafficKeys) :
    Extends (some keys) (some next) .empty :=
  fun _ _ _ _ h => ⟨[keys.secret], [], by rw [ByteArray.empty_append]; exact .rekey h⟩

/-- Installing the first write epoch. -/
theorem Extends.install (keys : TrafficKeys) : Extends none (some keys) .empty :=
  fun _ _ _ _ h => ⟨[], [], by rw [ByteArray.empty_append]; exact .install h⟩

/-- Read back the run a chain of steps certifies. -/
theorem Extends.run {before after : Option TrafficKeys} {wire : ByteArray}
    (h : Extends before after wire) :
    ∃ secrets nonces, WriteRun before after secrets nonces wire := by
  cases after with
  | none =>
      obtain ⟨o, e, h'⟩ := h none [] [] .empty WriteRun.idle
      rw [ByteArray.append_empty] at h'
      exact ⟨_, _, h'⟩
  | some k =>
      obtain ⟨o, e, h'⟩ := h (some k) _ _ .empty (WriteRun.done k)
      rw [ByteArray.append_empty] at h'
      exact ⟨_, _, h'⟩

/-- A successful first seal fixes the first key and nonce, even when more
records follow or the tail of the run changes epochs. -/
theorem Extends.seal_mem_nonces {keys next : TrafficKeys} {dst : Option TrafficKeys}
    {contentType : ContentType} {fragment wire rest : ByteArray} {paddingLength : Nat}
    (hs : «seal» keys contentType fragment paddingLength = .ok (next, wire))
    (h : Extends (some next) dst rest) :
    ∃ aeadKeys keyNonces nonce, keys.nonce = .ok nonce ∧
      AeadWriteRun (some keys) dst aeadKeys ((keys.key, nonce) :: keyNonces) (wire ++ rest) := by
  obtain ⟨_, _, run⟩ := h.run
  obtain ⟨_, _, tail, _⟩ := run.toAeadWriteRun
  exact ⟨_, _, _, seal_nonce hs, .protect (seal_nonce hs) hs tail⟩

/-! ## Refining a finite trace by the key schedule

`Traced` indexes the write path by its exact installations. `SpecExtends`
adds a §7.3 key and IV derivation for each one and a schedule proof for the
same secrets. `EpochsFrom` records the strictly increasing RFC 8446 §7.1 /
§7.2 derivation histories.

Distinct derivation histories can yield identical bytes.
`SpecExtends.finite_nonce_trace` proves non-repetition under the finite
condition that the installed AEAD keys are distinct. -/

open TLS13.KeySchedule

/-- A key-schedule epoch carries the cipher suite whose HKDF interprets its
nodes. This prevents a trace from silently interpreting SHA-384 epochs with
SHA-256 while retaining the RFC's stage/KeyUpdate ordering. -/
structure Epoch where
  parent : ByteArray
  label : Spec.Label
  context : ByteArray
  updates : Nat
  suite : CipherSuite := .chacha20Poly1305Sha256

@[expose] def Epoch.toSpec (epoch : Epoch) : Spec.Epoch :=
  ⟨epoch.parent, epoch.label, epoch.context, epoch.updates⟩

@[expose] def Epoch.secret (H : CipherSuite → Spec.Hkdf) (epoch : Epoch) : ByteArray :=
  epoch.toSpec.secret (H epoch.suite)

@[expose] def Epoch.Valid (epoch : Epoch) : Prop := epoch.label ≠ Spec.Label.trafficUpd
@[expose] def Epoch.next (epoch : Epoch) : Epoch := { epoch with updates := epoch.updates + 1 }
@[expose] def Epoch.Lt (left right : Epoch) : Prop :=
  left.label.stage < right.label.stage ∨
    (left.suite = right.suite ∧ left.parent = right.parent ∧ left.label = right.label ∧
      left.context = right.context ∧ left.updates < right.updates)
@[expose] def Epoch.Le (left right : Epoch) : Prop := left = right ∨ left.Lt right
@[expose] def Epoch.LeOpt : Option Epoch → Epoch → Prop
  | none, _ => True
  | some left, right => left.Le right

theorem Epoch.secret_next (H : CipherSuite → Spec.Hkdf) (epoch : Epoch) :
    epoch.next.secret H = Spec.nextTrafficSecret (H epoch.suite) (epoch.secret H) := rfl

theorem Epoch.next_valid {epoch : Epoch} (valid : epoch.Valid) : epoch.next.Valid := valid

theorem Epoch.Le.refl (epoch : Epoch) : epoch.Le epoch := .inl rfl

theorem Epoch.lt_next (epoch : Epoch) : epoch.Lt epoch.next :=
  .inr ⟨rfl, rfl, rfl, rfl, Nat.lt_succ_self _⟩

theorem Epoch.Lt.trans {a b c : Epoch} (ab : a.Lt b) (bc : b.Lt c) : a.Lt c :=
by
  rcases ab with ab | ⟨s1, p1, l1, c1, u1⟩ <;>
    rcases bc with bc | ⟨s2, p2, l2, c2, u2⟩
  · exact .inl (Nat.lt_trans ab bc)
  · exact .inl (l2 ▸ ab)
  · exact .inl (l1 ▸ bc)
  · exact .inr ⟨s1.trans s2, p1.trans p2, l1.trans l2, c1.trans c2, Nat.lt_trans u1 u2⟩

theorem Epoch.lt_of_lt_of_le {a b c : Epoch} (ab : a.Lt b) (bc : b.Le c) : a.Lt c := by
  rcases bc with rfl | bc
  · exact ab
  · exact ab.trans bc

theorem Epoch.Lt.ne {a b : Epoch} (ab : a.Lt b) : a ≠ b :=
by
  intro equal
  subst equal
  rcases ab with ab | ⟨_, _, _, _, ab⟩ <;> omega

theorem Epoch.LeOpt.none_le (epoch : Epoch) : Epoch.LeOpt none epoch := trivial

/-- The epoch a write traffic state is in: `none` before any epoch is installed,
and otherwise the key-schedule node whose traffic secret the state carries. -/
def EpochOf (H : CipherSuite → Spec.Hkdf) : Option Epoch → Option TrafficKeys → Prop
  | none, none => True
  | some e, some k => k.secret = e.secret H ∧ k.suite = e.suite
  | _, _ => False

/-- A state that carries the traffic secret of epoch `e` is in epoch `e`. -/
theorem EpochOf.intro {H : CipherSuite → Spec.Hkdf} {e : Epoch} {k : TrafficKeys}
    (h : k.secret = e.secret H) (suite : k.suite = e.suite) : EpochOf H (some e) (some k) := ⟨h, suite⟩

theorem EpochOf.idle {H : CipherSuite → Spec.Hkdf} : EpochOf H none none := trivial

/-- The traffic secret of the epoch a state is in. -/
theorem EpochOf.secret_eq {H : CipherSuite → Spec.Hkdf} {e : Epoch} {k : TrafficKeys}
    (h : EpochOf H (some e) (some k)) : k.secret = e.secret H := h.1

/-- A state that carries traffic keys is in a definite epoch. -/
theorem EpochOf.some_inv {H : CipherSuite → Spec.Hkdf} {o : Option Epoch} {k : TrafficKeys}
    (h : EpochOf H o (some k)) : ∃ e, o = some e ∧ k.secret = e.secret H ∧ k.suite = e.suite := by
  cases o with
  | none => exact ((h : False)).elim
  | some e => exact ⟨e, rfl, h⟩

/-- A state with no traffic keys is in no epoch. -/
theorem EpochOf.none_inv {H : CipherSuite → Spec.Hkdf} {o : Option Epoch}
    (h : EpochOf H o none) : o = none := by
  cases o with
  | none => rfl
  | some e => exact ((h : False)).elim

/-- The traffic-secret list of a run, described by the key schedule: it is the
list of secrets of a strictly increasing sequence of epochs, each of them a §7.1
derivation (`Epoch.Valid`) rather than a bare update, and none of them
earlier than `o`. -/
def EpochsFrom (H : CipherSuite → Spec.Hkdf) (o : Option Epoch) (secrets : List ByteArray) :
    Prop :=
  ∃ epochs : List Epoch,
    secrets = epochs.map (Epoch.secret H) ∧
      List.Pairwise Epoch.Lt epochs ∧
      ∀ e ∈ epochs, e.Valid ∧ Epoch.LeOpt o e

/-- Forgetting a lower bound on a run's epochs. -/
theorem EpochsFrom.mono {H : CipherSuite → Spec.Hkdf} {o o' : Option Epoch}
    {secrets : List ByteArray} (hle : ∀ e, Epoch.LeOpt o' e → Epoch.LeOpt o e)
    (h : EpochsFrom H o' secrets) : EpochsFrom H o secrets := by
  obtain ⟨epochs, hmap, hchain, hmem⟩ := h
  exact ⟨epochs, hmap, hchain, fun e he => ⟨(hmem e he).1, hle e (hmem e he).2⟩⟩

/-- `keys` protects records under traffic secret `secret` per RFC 8446 §7.3.
The same as `DerivedFrom` except that the record sequence number may already
have advanced, which is what a `DerivedFrom` epoch becomes after it has
protected or opened a record. -/
def TrafficKeys.ProtectsWith (H : Spec.Hkdf) (keys : TrafficKeys)
    (secret : ByteArray) : Prop :=
  keys.secret = secret ∧
    keys.key = Spec.trafficKey H secret keys.suite.keyLength ∧
    keys.iv = Spec.trafficIv H secret aeadIvLength

theorem TrafficKeys.DerivedFrom.protectsWith {H : Spec.Hkdf} {keys : TrafficKeys}
    {secret : ByteArray} (h : keys.DerivedFrom H secret) : keys.ProtectsWith H secret :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem TrafficKeys.ProtectsWith.secret_eq {H : Spec.Hkdf} {keys : TrafficKeys}
    {secret : ByteArray} (h : keys.ProtectsWith H secret) : keys.secret = secret := h.1

/-- The write path, indexed by the concrete keys installed *during* it.
A seal advances the active state without adding an epoch. Each installation
contributes its exact input keys, even when their bytes equal an older epoch's.
The initially active keys are supplied separately by the source index. -/
inductive Traced : Option TrafficKeys → Option TrafficKeys → ByteArray → List TrafficKeys → Prop where
  | refl (a : Option TrafficKeys) : Traced a a .empty []
  | plain {a : Option TrafficKeys} {wire : ByteArray} (hw : PlainWrite a wire) :
      Traced a a wire []
  | of_seal {keys next : TrafficKeys} {contentType : ContentType}
      {fragment wire : ByteArray} {paddingLength : Nat}
      (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
      Traced (some keys) (some next) wire []
  | install (keys : TrafficKeys) : Traced none (some keys) .empty [keys]
  | rekey (keys next : TrafficKeys) : Traced (some keys) (some next) .empty [next]
  | trans {a b c : Option TrafficKeys} {x y : ByteArray} {xs ys : List TrafficKeys}
      (h1 : Traced a b x xs) (h2 : Traced b c y ys) : Traced a c (x ++ y) (xs ++ ys)

/-- Project both tags from the same sequence of successful seals. The
continuation accounts for the active epoch and any further installations. -/
private def ParallelRuns (src dst : Option TrafficKeys) (wire : ByteArray)
    (epochs : List TrafficKeys) : Prop :=
  ∃ taggedNonces keyNonces,
    WriteRun src dst (epochs.map TrafficKeys.secret) taggedNonces wire ∧
    AeadWriteRun src dst (epochs.map TrafficKeys.key) keyNonces wire ∧
    keyNonces.map Prod.snd = taggedNonces.map Prod.snd

private theorem Traced.prepend {a b dst : Option TrafficKeys} {wire rest : ByteArray}
    {installed tail : List TrafficKeys} (h : Traced a b wire installed)
    (cont : ParallelRuns b dst rest (b.toList ++ tail)) :
    ParallelRuns a dst (wire ++ rest) (a.toList ++ (installed ++ tail)) := by
  induction h generalizing rest tail with
  | refl => rwa [ByteArray.empty_append]
  | plain hw =>
    obtain ⟨_, _, hs, hk, eq⟩ := cont
    exact ⟨_, _, .plain hw hs, .plain hw hk, eq⟩
  | of_seal h =>
    obtain ⟨_, _, hs, hk, eq⟩ := cont
    simp only [Option.toList_some, List.cons_append, List.nil_append, List.map_cons,
      seal_secret_eq h, seal_key_eq h] at hs hk
    exact ⟨_, _, .protect (seal_nonce h) h hs, .protect (seal_nonce h) h hk,
      congrArg (List.cons _) eq⟩
  | install =>
    rw [ByteArray.empty_append]
    obtain ⟨_, _, hs, hk, eq⟩ := cont
    exact ⟨_, _, .install hs, .install hk, eq⟩
  | rekey =>
    rw [ByteArray.empty_append]
    obtain ⟨_, _, hs, hk, eq⟩ := cont
    exact ⟨_, _, .rekey hs, .rekey hk, eq⟩
  | trans _ _ ih1 ih2 =>
    rw [ByteArray.append_assoc, List.append_assoc]
    exact ih1 (ih2 cont)

theorem Traced.run {a b : Option TrafficKeys} {wire : ByteArray} {installed : List TrafficKeys}
    (h : Traced a b wire installed) :
    let epochs := a.toList ++ installed
    ∃ taggedNonces keyNonces,
      WriteRun a b (epochs.map TrafficKeys.secret) taggedNonces wire ∧
      AeadWriteRun a b (epochs.map TrafficKeys.key) keyNonces wire ∧
      keyNonces.map Prod.snd = taggedNonces.map Prod.snd := by
  have done : ParallelRuns b b .empty (b.toList ++ []) := by
    cases b with
    | none => exact ⟨_, _, .idle, .idle, rfl⟩
    | some k => exact ⟨_, _, .done k, .done k, rfl⟩
  have runs := h.prepend done
  rw [ByteArray.append_empty, List.append_nil] at runs
  exact runs

theorem Traced.nonce_nodup {before after : Option TrafficKeys} {wire : ByteArray}
    {installed : List TrafficKeys} (h : Traced before after wire installed) :
    ∃ keyNonces,
      AeadWriteRun before after ((before.toList ++ installed).map TrafficKeys.key) keyNonces wire ∧
      (((before.toList ++ installed).map TrafficKeys.key).Nodup → keyNonces.Nodup) := by
  obtain ⟨_, _, _, haead, _⟩ := h.run
  exact ⟨_, haead, haead.nodup⟩

theorem protects_derive {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {suite : CipherSuite}
    {secret : ByteArray} {keys : TrafficKeys} (hd : deriveTrafficKeys secret suite = .ok keys) :
    keys.ProtectsWith (H keys.suite) keys.secret := by
  have h := deriveTrafficKeys_spec (hi suite) hd
  rw [deriveTrafficKeys_suite hd, h.secret_eq]
  exact h.protectsWith

theorem protects_update {H : CipherSuite → Spec.Hkdf}
    (hi : ∀ suite, ImplementsFor suite.hash (H suite)) {keys next : TrafficKeys}
    (hu : keys.update = .ok next) : next.ProtectsWith (H next.suite) next.secret := by
  have h := TrafficKeys.update_spec (hi _) hu
  rw [TrafficKeys.update_suite hu, h.secret_eq]
  exact h.protectsWith

/-- A concrete trace with §7.3 key and IV derivation at every installation.
The schedule transformer prepends these same installations to any continuation
whose active epoch is the one left by this step. -/
structure SpecExtends (H : CipherSuite → Spec.Hkdf) (o o' : Option Epoch)
    (before after : Option TrafficKeys) (wire : ByteArray) (installed : List TrafficKeys) : Prop where
  traced : Traced before after wire installed
  protects : ∀ k ∈ installed, k.ProtectsWith (H k.suite) k.secret
  schedule : ∀ tail, EpochsFrom H o' ((after.toList ++ tail).map TrafficKeys.secret) →
    EpochsFrom H o ((before.toList ++ (installed ++ tail)).map TrafficKeys.secret)

theorem SpecExtends.plain {H : CipherSuite → Spec.Hkdf} {o : Option Epoch}
    {a : Option TrafficKeys} {wire : ByteArray} (hw : PlainWrite a wire) :
    SpecExtends H o o a a wire [] :=
  ⟨.plain hw, by simp, fun _ h => h⟩

theorem SpecExtends.refl {H : CipherSuite → Spec.Hkdf} (o : Option Epoch)
    (a : Option TrafficKeys) : SpecExtends H o o a a .empty [] :=
  ⟨.refl a, by simp, fun _ h => h⟩

theorem SpecExtends.trans {H : CipherSuite → Spec.Hkdf} {o₁ o₂ o₃ : Option Epoch}
    {a b c : Option TrafficKeys} {x y : ByteArray} {xs ys : List TrafficKeys}
    (h1 : SpecExtends H o₁ o₂ a b x xs) (h2 : SpecExtends H o₂ o₃ b c y ys) :
    SpecExtends H o₁ o₃ a c (x ++ y) (xs ++ ys) := by
  refine ⟨h1.traced.trans h2.traced, ?_, ?_⟩
  · intro k hk
    exact (List.mem_append.mp hk).elim (h1.protects k) (h2.protects k)
  · intro tail h
    rw [List.append_assoc xs]
    exact h1.schedule _ (h2.schedule _ h)

theorem SpecExtends.of_seal {H : CipherSuite → Spec.Hkdf} {o : Option Epoch}
    {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    SpecExtends H o o (some keys) (some next) wire [] := by
  refine ⟨.of_seal h, by simp, fun tail hs => ?_⟩
  rw [seal_keys h] at hs
  exact hs

theorem SpecExtends.install {H : CipherSuite → Spec.Hkdf} {o' : Option Epoch}
    {keys : TrafficKeys} (hp : keys.ProtectsWith (H keys.suite) keys.secret) :
    SpecExtends H none o' none (some keys) .empty [keys] :=
  ⟨.install keys, by simpa using hp, fun _ h => h.mono (fun _ _ => trivial)⟩

theorem SpecExtends.rekey {H : CipherSuite → Spec.Hkdf} {e e' : Epoch}
    {keys next : TrafficKeys} (hsecret : keys.secret = e.secret H)
    (hvalid : e.Valid) (hlt : e.Lt e') (hp : next.ProtectsWith (H next.suite) next.secret) :
    SpecExtends H (some e) (some e') (some keys) (some next) .empty [next] := by
  refine ⟨.rekey keys next, by simpa using hp, ?_⟩
  intro tail hl
  obtain ⟨epochs, hmap, hchain, hmem⟩ := hl
  refine ⟨e :: epochs, ?_, ?_, ?_⟩
  · exact (congrArg (List.cons · _) hsecret).trans (congrArg (List.cons _) hmap)
  · exact List.pairwise_cons.mpr
      ⟨fun x hx => Epoch.lt_of_lt_of_le hlt (hmem x hx).2, hchain⟩
  · intro x hx
    cases hx with
    | head => exact ⟨hvalid, Epoch.Le.refl e⟩
    | tail _ hx =>
        exact ⟨(hmem x hx).1, .inr (Epoch.lt_of_lt_of_le hlt (hmem x hx).2)⟩

/-- Seals and plaintext emissions preserve the active epoch and contribute
no new entries to the installation list. -/
structure WithinEpoch (H : CipherSuite → Spec.Hkdf) (before after : Option TrafficKeys)
    (wire : ByteArray) : Prop where
  traced : Traced before after wire []
  apply : ∀ {o}, EpochOf H o before → EpochOf H o after ∧ SpecExtends H o o before after wire []

theorem WithinEpoch.plain {H : CipherSuite → Spec.Hkdf}
    {a : Option TrafficKeys} {wire : ByteArray} (hw : PlainWrite a wire) :
    WithinEpoch H a a wire :=
  ⟨.plain hw, fun ho => ⟨ho, .plain hw⟩⟩

theorem WithinEpoch.refl {H : CipherSuite → Spec.Hkdf} (a : Option TrafficKeys) :
    WithinEpoch H a a .empty := ⟨.refl _, fun ho => ⟨ho, .refl _ _⟩⟩

theorem WithinEpoch.trans {H : CipherSuite → Spec.Hkdf} {a b c : Option TrafficKeys}
    {x y : ByteArray} (h1 : WithinEpoch H a b x) (h2 : WithinEpoch H b c y) :
    WithinEpoch H a c (x ++ y) := by
  refine ⟨h1.traced.trans h2.traced, fun ho => ?_⟩
  obtain ⟨hb, hx⟩ := h1.apply ho
  obtain ⟨hc, hy⟩ := h2.apply hb
  exact ⟨hc, hx.trans hy⟩

private theorem plaintextHandshake_induction {P : ByteArray → Prop}
    (single : ∀ {bytes wire}, encodePlaintext .handshake bytes = .ok wire → P wire)
    (append : ∀ {first rest}, P first → P rest → P (first ++ rest))
    {bytes wire : ByteArray} {offset : Nat}
    (h : encodeHandshakeFrom bytes offset = .ok wire) : P wire := by
  unfold encodeHandshakeFrom at h
  dsimp only at h
  cases encoded : encodePlaintext .handshake (bytes.extract offset (offset + maxPlaintextLength)) with
  | error err => rw [encoded, except_bind_error] at h; cases h
  | ok first =>
    rw [encoded, except_bind_ok] at h
    split at h
    · cases h
      exact single encoded
    · cases after : encodeHandshakeFrom bytes (offset + maxPlaintextLength) with
      | error err => rw [after, except_bind_error] at h; cases h
      | ok rest =>
        rw [after, except_bind_ok] at h
        cases h
        exact append (single encoded) (plaintextHandshake_induction single append after)
  termination_by bytes.size - offset
  decreasing_by
    have : 0 < maxPlaintextLength := by decide
    omega

theorem encodePlaintextHandshake_write {bytes wire : ByteArray}
    (h : encodePlaintextHandshake bytes = .ok wire) : Extends none none wire :=
  plaintextHandshake_induction (P := Extends none none)
    (fun h => .plain (.handshake h)) (fun a b => a.trans b) h

theorem encodePlaintextHandshake_epochs {H : CipherSuite → Spec.Hkdf} {bytes wire : ByteArray}
    (h : encodePlaintextHandshake bytes = .ok wire) : WithinEpoch H none none wire :=
  plaintextHandshake_induction (P := WithinEpoch H none none)
    (fun h => .plain (.handshake h)) (fun a b => a.trans b) h

theorem WithinEpoch.of_seal {H : CipherSuite → Spec.Hkdf} {keys next : TrafficKeys}
    {contentType : ContentType} {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    WithinEpoch H (some keys) (some next) wire := by
  refine ⟨.of_seal h, fun ho => ?_⟩
  obtain ⟨e, rfl, hsec, hsuite⟩ := EpochOf.some_inv ho
  exact ⟨EpochOf.intro (by rw [seal_secret_eq h]; exact hsec)
    (by rw [seal_keys h]; exact hsuite), .of_seal h⟩

theorem SpecExtends.epochs {H : CipherSuite → Spec.Hkdf} {o o' : Option Epoch}
    {before after : Option TrafficKeys} {wire : ByteArray} {installed : List TrafficKeys}
    (h : SpecExtends H o o' before after wire installed) (hafter : EpochOf H o' after)
    (hvalid : ∀ e, o' = some e → e.Valid) :
    EpochsFrom H o ((before.toList ++ installed).map TrafficKeys.secret) := by
  have last : EpochsFrom H o' ((after.toList ++ []).map TrafficKeys.secret) := by
    cases after with
    | none =>
      exact ⟨[], rfl, .nil, by simp⟩
    | some k =>
      obtain ⟨e, rfl, hk, _⟩ := EpochOf.some_inv hafter
      exact ⟨[e], by simp [hk], List.pairwise_singleton _ _,
        by simpa [Epoch.LeOpt] using And.intro (hvalid e rfl) (Epoch.Le.refl e)⟩
  simpa only [List.append_nil] using h.schedule [] last

theorem SpecExtends.run {H : CipherSuite → Spec.Hkdf} {o o' : Option Epoch}
    {before after : Option TrafficKeys} {wire : ByteArray} {installed : List TrafficKeys}
    (h : SpecExtends H o o' before after wire installed) (hafter : EpochOf H o' after)
    (hvalid : ∀ e, o' = some e → e.Valid) :
    let secrets := (before.toList ++ installed).map TrafficKeys.secret
    ∃ nonces, WriteRun before after secrets nonces wire ∧ EpochsFrom H o secrets := by
  obtain ⟨nonces, _, hs, _⟩ := h.traced.run
  exact ⟨nonces, hs, h.epochs hafter hvalid⟩

/-- Both projections are fixed by the same concrete installations. An active
source epoch needs its own §7.3 evidence. From a fresh connection this premise
is empty, and each installation supplies its own evidence. -/
theorem SpecExtends.finite_nonce_trace {H : CipherSuite → Spec.Hkdf}
    {o o' : Option Epoch} {before after : Option TrafficKeys}
    {wire : ByteArray} {installed : List TrafficKeys}
    (h : SpecExtends H o o' before after wire installed) (hafter : EpochOf H o' after)
    (hvalid : ∀ e, o' = some e → e.Valid)
    (hbefore : ∀ k ∈ before.toList, k.ProtectsWith (H k.suite) k.secret) :
    let epochs := before.toList ++ installed
    ∃ taggedNonces keyNonces,
      EpochsFrom H o (epochs.map TrafficKeys.secret) ∧
      (∀ k ∈ epochs, k.ProtectsWith (H k.suite) k.secret) ∧
      WriteRun before after (epochs.map TrafficKeys.secret) taggedNonces wire ∧
      AeadWriteRun before after (epochs.map TrafficKeys.key) keyNonces wire ∧
      keyNonces.map Prod.snd = taggedNonces.map Prod.snd ∧
      ((epochs.map TrafficKeys.key).Nodup → keyNonces.Nodup) := by
  obtain ⟨_, _, hs, hk, same⟩ := h.traced.run
  exact ⟨_, _, h.epochs hafter hvalid,
    fun k hk => (List.mem_append.mp hk).elim (hbefore k) (h.protects k),
    hs, hk, same, hk.nodup⟩

/-! ## Rolling an epoch forward

Once an epoch is installed, the only thing the engines do to it is protect or
open records under it — which changes the sequence number and nothing else — or
replace it by its RFC 8446 §7.2 successor at a KeyUpdate. `Rolled` is that
relation, and it is what lets a law about the epochs a transition *installs*
survive the transitions that follow it in the same `feed`. -/

/-- **`open` advances the sequence number exactly once** and preserves the
secret, key and IV — the read-side mirror of `seal_keys`. -/
theorem open_keys {keys next : TrafficKeys} {record : RawRecord}
    {plaintext : Plaintext} (h : «open» keys record = .ok (next, plaintext)) :
    next = { keys with seq := keys.seq + 1 } := by
  unfold «open» at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i nextKeys hadv
              split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · split at h
                        · cases h
                        · split at h
                          · cases h
                          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                            rw [← h.1]
                            exact (advance_ok_iff.mp hadv).2

theorem trafficIter_add (H : Spec.Hkdf) (secret : ByteArray) (m n : Nat) :
    Spec.trafficIter H (Spec.trafficIter H secret m) n =
      Spec.trafficIter H secret (m + n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show Spec.nextTrafficSecret H _ = Spec.nextTrafficSecret H _
      rw [ih, show m.add k = m + k from rfl]

/-- The traffic state moved from an epoch to that epoch rolled forward by some
number of §7.2 KeyUpdates — possibly none, and possibly with records protected
or opened along the way. -/
def Rolled (H : CipherSuite → Spec.Hkdf) (before after : Option TrafficKeys) : Prop :=
  ∀ (k : TrafficKeys) (secret : ByteArray), before = some k →
    k.ProtectsWith (H k.suite) secret →
    ∃ (k' : TrafficKeys) (n : Nat), after = some k' ∧
      k'.suite = k.suite ∧ k'.ProtectsWith (H k.suite) (Spec.trafficIter (H k.suite) secret n)

theorem Rolled.apply {H : CipherSuite → Spec.Hkdf} {before after : Option TrafficKeys}
    (h : Rolled H before after) {k : TrafficKeys} {secret : ByteArray}
    (hk : before = some k) (hp : k.ProtectsWith (H k.suite) secret) :
    ∃ (k' : TrafficKeys) (n : Nat), after = some k' ∧
      k'.suite = k.suite ∧ k'.ProtectsWith (H k.suite) (Spec.trafficIter (H k.suite) secret n) := h k secret hk hp

theorem Rolled.refl (a : Option TrafficKeys) {H : CipherSuite → Spec.Hkdf} : Rolled H a a :=
  fun k _ hk hp => ⟨k, 0, hk, rfl, hp⟩

theorem Rolled.of_eq {H : CipherSuite → Spec.Hkdf} {before after : Option TrafficKeys}
    (h : after = before) : Rolled H before after := by
  rw [h]; exact Rolled.refl _

theorem Rolled.trans {H : CipherSuite → Spec.Hkdf} {a b c : Option TrafficKeys}
    (h1 : Rolled H a b) (h2 : Rolled H b c) : Rolled H a c := by
  intro k secret hk hp
  obtain ⟨k', n, hk', suite', hp'⟩ := h1 k secret hk hp
  obtain ⟨k'', m, hk'', suite'', hp''⟩ := h2 k' _ hk' (by simpa only [suite'] using hp')
  exact ⟨k'', n + m, hk'', suite''.trans suite', by
    rw [suite'] at hp''
    rw [← trafficIter_add]; exact hp''⟩

theorem Rolled.of_seal {H : CipherSuite → Spec.Hkdf} {keys next : TrafficKeys}
    {contentType : ContentType} {fragment wire : ByteArray} {paddingLength : Nat}
    (h : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    Rolled H (some keys) (some next) := by
  intro k secret hk hp
  cases hk
  exact ⟨next, 0, rfl, by rw [seal_keys h], by rw [seal_keys h]; exact hp⟩

theorem Rolled.of_open {H : CipherSuite → Spec.Hkdf} {keys next : TrafficKeys}
    {record : RawRecord} {plaintext : Plaintext}
    (h : «open» keys record = .ok (next, plaintext)) :
    Rolled H (some keys) (some next) := by
  intro k secret hk hp
  cases hk
  exact ⟨next, 0, rfl, by rw [open_keys h], by rw [open_keys h]; exact hp⟩

/-- A KeyUpdate rolls the epoch forward by exactly one §7.2 step. -/
theorem Rolled.of_update {H : CipherSuite → Spec.Hkdf}
    {keys keys' : TrafficKeys} (hi : ∀ suite, TLS13.KeySchedule.ImplementsFor suite.hash (H suite)) (h : keys.update = .ok keys') :
    Rolled H (some keys) (some keys') := by
  intro k secret hk hp
  cases hk
  refine ⟨keys', 1, rfl, TrafficKeys.update_suite h, ?_⟩
  have hd := (TrafficKeys.update_spec (hi keys.suite) h).protectsWith
  rw [hp.secret_eq] at hd
  exact hd

end Record
end Tls
