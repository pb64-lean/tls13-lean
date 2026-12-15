import Tls.Record

/-!
Focused RFC 9846 §5.4 boundary checks for the encoded `TLSInnerPlaintext`
(which must not exceed `2^14 + 1` octets). The outer
`TLSCiphertext` allowance is deliberately larger, so the oversized `open` case
constructs an authenticated record directly and verifies that the inner limit,
not outer framing or authentication, rejects it.
-/

open Tls

private def repeated (n : Nat) (byte : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate n byte)

private def keys : Record.TrafficKeys := {
  secret := repeated TLS13.KeySchedule.hashLen 0x00
  key := repeated Record.aeadKeyLength 0x11
  iv := repeated Record.aeadIvLength 0x22
}

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def unwrap (label : String) (result : Except Record.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: unexpected error: {error}")

private def expectInnerPlaintextTooLong (label : String) (expected : Nat)
    (result : Except Record.Error α) : IO Unit :=
  match result with
  | .error (.innerPlaintextTooLong actual) =>
      check s!"{label}: reported length {actual}, expected {expected}"
        (actual == expected)
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

/-- Build an authenticated record without using `seal`, so `open` is tested
independently of `seal`'s matching length guard. -/
private def authenticatedRecord (contentType : Record.ContentType)
    (fragment : ByteArray) (paddingLength : Nat) :
    Except Record.Error Record.RawRecord := do
  let nonce ← keys.nonce
  pure {
    contentType := .applicationData
    legacyVersion := Record.legacyRecordVersion
    fragment := Record.sealedCiphertext keys contentType fragment paddingLength nonce
  }

private def usageLimits : IO Unit := do
  for suite in CipherSuite.all do
    let limit := Record.maxRecordsPerKey suite
    check "incorrect suite limit" (limit == if suite == .chacha20Poly1305Sha256 then 2^64-1 else 2^24)
    let initial ← unwrap "traffic keys" (Record.deriveTrafficKeys (repeated suite.hash.length 17) suite)
    check "premature rekey" (!({initial with seq := (limit - 1025).toUInt64}).shouldRekey)
    check "missing soft rekey" ({initial with seq := (limit - 1024).toUInt64}).shouldRekey
    let last := {initial with seq := (limit - 1).toUInt64}
    let (endKeys, wire) ← unwrap "last permitted record" (Record.seal last .applicationData .empty)
    let (_, records) ← unwrap "last record frame" (({} : Record.Decoder).feed wire)
    let some record := records[0]? | throw (IO.userError "record missing")
    let (readEnd, _) ← unwrap "last permitted open" (Record.open last record)
    check "incorrect final sequence" (endKeys.seq.toNat == limit && readEnd.seq.toNat == limit)
    match Record.seal endKeys .applicationData .empty, Record.open readEnd record with
    | .error .sequenceExhausted, .error .sequenceExhausted => pure ()
    | _, _ => throw (IO.userError "suite record limit not enforced")

/-- Small reference decoder using one standalone step per suffix. -/
private def referencePrefix (bytes : ByteArray) :
    Record.Decoder × Array Record.RawRecord × Option Record.Error := Id.run do
  let mut rest := bytes
  let mut records := #[]
  for _ in [:bytes.size / Record.headerLength + 1] do
    match Record.decodeStep rest with
    | .error e => return (⟨rest⟩, records, some e)
    | .ok none => break
    | .ok (some (record, next)) =>
      records := records.push record
      rest := next
  return (⟨rest⟩, records, none)

private def incrementalFraming : IO Unit := do
  let input := Record.encodeRawRecords #[
    { contentType := .handshake, legacyVersion := 0x301, fragment := repeated 31 0x47 },
    { contentType := .alert, fragment := ⟨#[1, 90]⟩ },
    { contentType := .handshake },
    { contentType := .applicationData, fragment := repeated 17 0x11 }]
  for tail in #[ByteArray.empty, ByteArray.mk #[22, 3, 3], ByteArray.mk #[22, 3, 3, 0, 3, 1],
      ByteArray.mk #[0, 3, 3, 0, 0, 14], ByteArray.mk #[22, 3, 3, 64, 1],
      ByteArray.mk #[23, 3, 3, 0, 16]] do
    let bytes := input ++ tail
    let expected := referencePrefix bytes
    for splitAt in [:bytes.size + 1] do
      let first := bytes.extract 0 splitAt
      let (d, rs, err) := Record.Decoder.feedIncremental {} first
      check "first chunk diverged from record reference" ((d, rs, err) == referencePrefix first)
      if err.isNone then
        let (d', rs', err') := d.feedIncremental (bytes.extract splitAt bytes.size)
        check "cursor lost bytes across chunks" ((d', rs ++ rs', err') == expected)
  -- Coalesced minimum-size records stress both cursor progress and tail recursion.
  let record : Record.RawRecord := { contentType := .handshake }
  let batch := Array.replicate 65536 record
  let suffix := ByteArray.mk #[22, 3, 3, 0]
  let (d, rs, err) := Record.Decoder.feedIncremental {} (Record.encodeRawRecords batch ++ suffix)
  check "large coalesced batch" (err.isNone && rs == batch && d.buffered == suffix)

private def initialVersion : IO Unit := do
  let bytes := repeated (Record.maxPlaintextLength + 1) 0xaa
  let wire ← unwrap "frame ClientHello" (Record.encodeInitialClientHello bytes)
  let (d, records) ← unwrap "read ClientHello" (Record.Decoder.feed {} wire)
  let #[first, second] := records | throw (IO.userError "wrong ClientHello record count")
  check "ClientHello compatibility version or fragmentation"
    (d.buffered.isEmpty && first.legacyVersion == 0x0301 && second.legacyVersion == 0x0303 &&
      first.fragment ++ second.fragment == bytes)

def main : IO Unit := do
  usageLimits
  incrementalFraming
  initialVersion
  check "bulk zero padding" (Record.zeroBytes 16384 == repeated 16384 0)
  let (_, padded) ← unwrap "full-length padding"
    (Record.seal keys .applicationData .empty Record.maxPlaintextLength)
  let (_, records) ← unwrap "decode full-length padding" (Record.Decoder.feed {} padded)
  let #[record] := records | throw (IO.userError "missing fully padded record")
  let (_, clear) ← unwrap "open full-length padding" (Record.open keys record)
  check "full-length padding changed" (clear.paddingLength == 16384 && clear.fragment.isEmpty)
  check "TLSInnerPlaintext maximum is not 2^14 + 1"
    (Record.maxInnerPlaintextLength == (1 <<< 14) + 1)

  let fullFragment := repeated Record.maxPlaintextLength 0x5a
  let rejectedInnerLength := Record.maxInnerPlaintextLength + 1

  let (sealedNext, wire) ← unwrap "seal at TLSInnerPlaintext maximum"
    (Record.seal keys .applicationData fullFragment 0)
  check "seal at maximum did not advance exactly once" (sealedNext.seq == 1)
  check "seal at maximum emitted the wrong wire length"
    (wire.size == Record.headerLength + Record.maxInnerPlaintextLength +
      Record.aeadTagLength)

  expectInnerPlaintextTooLong "seal above TLSInnerPlaintext maximum"
    rejectedInnerLength (Record.seal keys .applicationData fullFragment 1)

  -- Keep one padding byte in the accepted `open` case so the backward scan and
  -- recovered padding count are exercised at the boundary too.
  let paddedFragment := repeated (Record.maxPlaintextLength - 1) 0x6b
  let acceptedRecord ← unwrap "construct maximum authenticated record"
    (authenticatedRecord .applicationData paddedFragment 1)
  let (openedNext, plaintext) ← unwrap "open at TLSInnerPlaintext maximum"
    (Record.open keys acceptedRecord)
  check "open at maximum did not advance exactly once" (openedNext.seq == 1)
  check "open at maximum changed the fragment" (plaintext.fragment == paddedFragment)
  check "open at maximum changed the content type"
    (plaintext.contentType == .applicationData)
  check "open at maximum changed the padding" (plaintext.paddingLength == 1)

  let oversizedRecord ← unwrap "construct oversized authenticated record"
    (authenticatedRecord .applicationData fullFragment 1)
  expectInnerPlaintextTooLong "open above TLSInnerPlaintext maximum"
    rejectedInnerLength (Record.open keys oversizedRecord)
