import HaclStar.Hex
import TLS13.X509.PrivateKey
import TLS13.X509.PeerURI
import Tls.Client
import Tls.Server

/-!
Deterministic mutation and property tests. Each section has its own SplitMix64
stream so extending a section does not perturb any other section's corpus.
All secrets, clocks and trust anchors are fixed test inputs.
-/

open Tls

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

@[nospecialize] private def result [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok x => pure x
  | .error e => throw (IO.userError (toString e))

private def repeatByte (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

private abbrev Gen := StateT UInt64 IO

private def splitMix64 : Gen UInt64 := do
  let s := (← get) + 0x9e3779b97f4a7c15
  set s
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  return z ^^^ (z >>> 31)

private def below (n : Nat) : Gen Nat := do
  return ((← splitMix64) % n.toUInt64).toNat

private def bytes (n : Nat) : Gen ByteArray := do
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [:(n + 7) / 8] do
    let mut word ← splitMix64
    for _ in [:min 8 (n - out.size)] do
      out := out.push word.toUInt8
      word := word >>> 8
  return out

private def flipAt (b : ByteArray) (i : Nat) : Gen ByteArray := do
  return b.set! i (b[i]! ^^^ (1 <<< ((← splitMix64).toUInt8 % 8)))

private def mutate (b : ByteArray) : Gen ByteArray := do
  let i ← below b.size
  match ← below 5 with
  | 0 => return b.extract 0 i
  | 1 => return b.extract 0 i ++ b.extract (i + 1) b.size
  | 2 => return b.extract 0 i ++ (← bytes (1 + (← below 8))) ++ b.extract i b.size
  | _ => flipAt b i

private def randomRecord : Gen Record.RawRecord := do
  match ← below 4 with
  | 0 => return {contentType := .changeCipherSpec, fragment := ⟨#[1]⟩}
  | 1 => return {contentType := .alert, fragment := ⟨#[2, (← splitMix64).toUInt8]⟩}
  | 2 => return {contentType := .handshake, fragment := ← bytes (← below 257),
                 legacyVersion := if (← below 2) == 0 then 0x0301 else 0x0303}
  | _ => return {contentType := .applicationData, fragment := ← bytes (17 + (← below 257))}

/-- The expected records, suffix and exact terminal error come from generation,
independently of either framer. Include truncated headers and fragments. -/
private def tailBytes (kind : Nat) : Gen (ByteArray × Option Record.Error) := do
  let junk ← bytes (← below 80)
  match kind with
  | 0 => return (.empty, none)
  | 1 => return (← bytes (1 + (← below 4)), none)
  | 2 => return (ByteArray.mk #[22,3,3,0,80] ++ junk, none)
  | 3 =>
    let bad := (24 + (← below 232)).toUInt8
    return (ByteArray.mk #[bad,3,3,0,0] ++ junk, some (.unsupportedContentType bad))
  | 4 => return (ByteArray.mk #[22,3,3,64,1] ++ junk, some (.plaintextTooLong 16385))
  | 5 => return (ByteArray.mk #[23,3,3,65,1] ++ junk, some (.ciphertextTooLong 16641))
  | _ =>
    let short ← below 17
    return (ByteArray.mk #[23,3,3,0,short.toUInt8] ++ junk, some (.ciphertextTooShort short))

private def checkChunk (d : Record.Decoder) (chunk : ByteArray) (label : String) :
    IO (Record.Decoder × Array Record.RawRecord × Option Record.Error) := do
  let (next, rs, err) := d.feedIncremental chunk
  check (label ++ " lost bytes")
    (Record.encodeRawRecords rs ++ next.buffered == d.buffered ++ chunk)
  match d.feed chunk, err with
  | .ok (next', rs'), none => check label (next' == next && rs' == rs)
  | .error e, some e' => check label (e == e')
  | _, _ => throw (IO.userError (label ++ " framing disagreement"))
  return (next, rs, err)

private def framing : Gen Unit := do
  for i in [:2048] do
    let mut records := #[]
    for _ in [:1 + (← below 8)] do records := records.push (← randomRecord)
    let (tail, err) ← tailBytes (i % 7)
    let wire := Record.encodeRawRecords records ++ tail
    let label := s!"framing case {i}"
    let (whole, rs, e) ← checkChunk {} wire label
    check label (rs == records && whole.buffered == tail && e == err)
    let mut d : Record.Decoder := {}
    let mut pos := 0
    let mut emitted := #[]
    let mut failure := none
    while pos < wire.size do
      let stop := min wire.size (pos + 1 + (← below 64))
      let (next, batch, problem) ← checkChunk d (wire.extract pos stop) label
      emitted := emitted ++ batch
      d := next
      pos := stop
      failure := problem
      if failure.isSome then break
    -- On the first bad header the caller still owns the unsubmitted suffix.
    check label (emitted == rs && failure == e &&
      d.buffered ++ wire.extract pos wire.size == whole.buffered)

section
open Tls.Handshake

private def extensionsVector (es : Array Extension) : IO ByteArray :=
  result (encodeVector16 (extensionsBytes es.toList))

private def serverHelloBody (random session : ByteArray) (suite : UInt16)
    (extensions : Array Extension) : IO ByteArray := do
  return appendUInt16 .empty legacyTls12Version ++ random ++ (← result (encodeVector8 session)) ++
    (appendUInt16 .empty suite).push 0 ++ (← extensionsVector extensions)

/-- Rebuild from parsed fields, preserving opaque extensions and wire order.
A successful parse must also retain the exact bytes used by the transcript. -/
private def typedRoundtrip (m : Message) (label : String) : IO Bool := do
  let compare := fun (encoded body : ByteArray) => check label (encoded == m.encoded && body == m.body)
  match m.msgType with
  | 1 =>
    let .ok ch := parseClientHello m | return false
    let body := clientHelloBody ch.random ch.legacySessionId ch.cipherSuites.toList
      ch.extensions.toList ch.legacyVersion
    -- A pre-TLS 1.3 ClientHello can omit even the empty extension length.
    let omitted := ch.extensions.isEmpty && body.size == m.body.size + 2
    compare ch.encoded (if omitted then body.extract 0 (body.size - 2) else body)
  | 2 =>
    if isHelloRetryRequest m then
      let .ok hrr := parseHelloRetryRequest m | return false
      compare hrr.encoded (← serverHelloBody helloRetryRequestRandom hrr.legacySessionIdEcho
        hrr.cipherSuite hrr.extensions)
    else
      let .ok sh := parseServerHello m | return false
      compare sh.encoded (← serverHelloBody sh.random sh.legacySessionIdEcho sh.cipherSuite sh.extensions)
  | 8 =>
    let .ok ee := parseEncryptedExtensions m | return false
    compare ee.encoded (← extensionsVector ee.extensions)
  | 11 =>
    let .ok cert := parseCertificate m | return false
    let mut entries := ByteArray.empty
    for entry in cert.entries do
      entries := entries ++ (← result (encodeVector24 entry.der)) ++ (← extensionsVector entry.extensions)
    compare cert.encoded ((← result (encodeVector8 cert.requestContext)) ++ (← result (encodeVector24 entries)))
  | 13 =>
    let .ok req := parseCertificateRequest m | return false
    -- CertificateRequest exposes only policy fields. Preserve unmodeled
    -- extensions and reconstruct the required signature schemes in place.
    let (block, _) ← result (({bytes := m.body, offset := 1} : Reader).readVector16)
    let es ← result (parseExtensions block)
    let rebuilt := es.map fun e => if e.extensionType == signatureAlgorithmsExtension then
      clientSignatureAlgorithmsExtension req.signatureAlgorithms.toList else e
    check label (ByteArray.mk #[0] ++ (← extensionsVector rebuilt) == m.body)
  | 15 =>
    let .ok cv := parseCertificateVerify m | return false
    compare cv.encoded (← result (encodeCertificateVerify cv.algorithm cv.signature)).body
  | 20 =>
    let hash : TLS13.KeySchedule.Hash := if m.body.size == 48 then .sha384 else .sha256
    let .ok f := parseFinished m hash | return false
    compare f.encoded (← result (encodeFinished f.verifyData hash)).body
  | 4 =>
    let .ok t := parseNewSessionTicket m | return false
    let base ← result (encodeNewSessionTicket t.ticketLifetime t.ticketAgeAdd t.ticketNonce t.ticket)
    compare t.encoded (base.body.extract 0 (base.body.size - 2) ++ (← extensionsVector t.extensions))
  | 24 =>
    let .ok ku := parseKeyUpdate m | return false
    compare ku.encoded (← result (encodeKeyUpdate ku.request)).body
  | _ => return false
  return true

private def checkMessage (wire : ByteArray) (label : String) : IO Bool := do
  match decodeOne wire, decode wire with
  | .error _, .error _ => return false
  | .ok (m, rest), decoded =>
    let rebuilt ← result (frame m.msgType m.body)
    check label (rebuilt.encoded == m.encoded && m.encoded ++ rest == wire)
    check label (decoded.toOption == if rest.isEmpty then some m else none)
    typedRoundtrip m label
  | _, _ => throw (IO.userError (label ++ " inconsistent handshake framing"))

private def shuffled (m : Message) (es : Array Extension) : Gen ByteArray := do
  let mut order := es
  for i in [1:es.size] do
    order := order.swapIfInBounds i (← below (i + 1))
  let block ← extensionsVector order
  return m.encoded.extract 0 (m.encoded.size - block.size) ++ block

private structure Seeds where
  ch : Message
  sh : Message
  certificate : Message
  certificateVerify : Message
  finished : Message

private def handshakes (seeds : Seeds) : Gen Unit := do
  let ch := seeds.ch
  let sh := seeds.sh
  let hrr ← result (encodeHelloRetryRequest (repeatByte 32 85) (some .secp256r1)
    (cookie := some "retry".toUTF8))
  let ee ← result (encodeEncryptedExtensions (some "h2"))
  let eeExt := (← result (parseEncryptedExtensions ee)).extensions.push ⟨serverNameExtension, .empty⟩
  let req ← result encodeCertificateRequest
  let (reqBlock, _) ← result (({bytes := req.body, offset := 1} : Reader).readVector16)
  -- Last column points to an inner length field when present.
  let corpus : Array (Message × Array Extension × Option Nat) := #[
    (ch, (← result (parseClientHello ch)).extensions, some 34),
    (sh, (← result (parseServerHello sh)).extensions, some 34),
    (hrr, (← result (parseHelloRetryRequest hrr)).extensions, some 34),
    (← result (frame encryptedExtensionsType (← extensionsVector eeExt)), eeExt, some 1),
    (seeds.certificate, #[], some 3),
    (req, ← result (parseExtensions reqBlock), some 2),
    (seeds.certificateVerify, #[], some 3),
    (seeds.finished, #[], none),
    (← result (encodeFinished (← bytes 48) .sha384), #[], none),
    (← result (encodeNewSessionTicket 3600 1234 (← bytes 8) (← bytes 80)), #[], some 8),
    (← result (encodeKeyUpdate .updateRequested), #[], none)]
  for (m, es, len) in corpus do
    let name := s!"handshake {m.msgType}, size {m.body.size}, HRR = {isHelloRetryRequest m}"
    check name (← checkMessage m.encoded name)
    for i in [:512] do
      let wire ← match i % 8 with
        | 0 => flipAt m.encoded (4 + (← below m.body.size))
        | 1 => pure (m.encoded.extract 0 (← below m.encoded.size))
        | 2 => flipAt m.encoded (1 + (← below 3))
        | 3 => if es.size > 1 then shuffled m es else mutate m.encoded
        | 4 => bytes (← below 256)
        | 5 => pure (← result (frame m.msgType (← bytes (← below 128)))).encoded
        | 6 => pure (← result (frame m.msgType (← mutate m.body))).encoded
        | _ => flipAt m.encoded (4 + len.getD 0)
      let label := s!"{name} case {i}"
      let accepted ← checkMessage wire label
      if i % 8 == 3 && es.size > 1 then check (label ++ " rejected extension shuffle") accepted

end

section
open TLS13.X509

private def certificateBytes (input : ByteArray) (label : String) : IO Unit := do
  if let .ok v := DER.decode input then
    check label (v.encoded == input && v.offset == 0 && v.headerSize + v.contents.size == input.size &&
      v.contents == input.extract v.headerSize input.size)
  for parse in #[Certificate.decode, Certificate.decodePeer] do
    if let .ok cert := parse input then
      let outer ← result (DER.decode input)
      let (tbs, rest) ← result outer.reader.readTLV
      let (algorithm, _) ← result rest.readTLV
      check label (cert.encoded == input && cert.tbsCertificate.encoded == tbs.encoded &&
        tbs.encoded == input.extract tbs.offset (tbs.offset + tbs.encoded.size) &&
        cert.signatureAlgorithm.encoded == algorithm.encoded)

/-- Exercise the text APIs even for non-UTF8 byte strings. Map every byte
to its corresponding code point when there is no valid UTF-8 decoding. -/
private def asText (b : ByteArray) : String :=
  (String.fromUTF8? b).getD (String.ofList (b.data.toList.map fun x => Char.ofNat x.toNat))

private def armor (pem key label : String) : IO Unit := do
  if let .ok ders := PEM.decodeCertificates pem then
    let blocks ← result (PEM.decodeBlocks pem)
    check label (!ders.isEmpty && ders == (blocks.filter (·.label == "CERTIFICATE")).map (·.der))
    for der in ders do certificateBytes der label
  if let .ok (store, errors) := Chain.TrustStore.decodePEMResilient pem then
    let blocks := PEM.certificateBlocks pem
    let accepted := blocks.filterMap fun block =>
      block.toOption.filter (fun der => (Certificate.decode der).isOk)
    check label (!accepted.isEmpty && accepted.size + errors.size == blocks.size &&
      store.anchors.map (·.encoded) == accepted)
  if let .ok parsed := PrivateKey.decodePEM key then
    let #[block] ← result (PEM.decodeBlocks key) | throw (IO.userError label)
    let outer ← result (DER.decode block.der)
    check label (outer.encoded == block.der && (PrivateKey.decodeDER block.der).isOk)
    if let .ed25519 seed := parsed then
      let fields ← result (DER.decodeAll outer.contents)
      let some field := fields[2]? | throw (IO.userError label)
      check label (seed.size == 32 && (← result (DER.decode field.contents)).contents == seed)

private def names (leaf : Certificate) (uri ip : ByteArray) (host label : String) : IO Unit := do
  if let .ok u := PeerURI.parse uri then
    -- Go-compatible rendering normalizes escaping. Check the decoded bytes
    -- of both escaped components, including cases with a preserved raw path.
    let path := PeerURI.escapedPart u.path u.rawPath .path
    let fragment := PeerURI.escapedPart u.fragment u.rawFragment .fragment
    check label ((PeerURI.unescape path .path).toOption == some u.path &&
      (PeerURI.unescape fragment .fragment).toOption == some u.fragment)
  if let .ok addr := PeerIP.parseAddr ip then
    check label (if addr.is4 then addr.zone.isEmpty && PeerIP.classify ip == .ipv4
      else addr.bytes.size == 16 && PeerIP.classify ip == .ipv6 &&
        (addr.zone.isEmpty || ip.extract (ip.size - addr.zone.size) ip.size == addr.zone))
  -- The fixed leaf has exactly one localhost dNSName and one IPv4 SAN.
  let matchesSAN := host == "127.0.0.1" || host.toLower == "localhost" || host.toLower == "localhost."
  check label ((Hostname.verifyHostname host leaf).isOk == matchesSAN)

private def identities (leaf : Certificate) (pem key : String) : Gen Unit := do
  check "valid certificate" ((← result (Certificate.decode leaf.encoded)) == leaf)
  let (store, errors) ← result (Chain.TrustStore.decodePEMResilient pem)
  check "valid trust store" (store.anchors == #[leaf] && errors.isEmpty)
  let .ed25519 seed ← result (PrivateKey.decodePEM key) | throw (IO.userError "expected Ed25519 key")
  check "valid Ed25519 seed" (seed.size == 32)
  certificateBytes leaf.encoded "valid certificate"
  armor pem key "valid armor"
  let workload := "spiffe://example.org/workload"
  let loopback := "::1"
  names leaf workload.toUTF8 loopback.toUTF8 "LOCALHOST." "valid names"
  let spiffe : PeerURI.Parsed := {scheme := "spiffe".toUTF8, host := "example.org".toUTF8}
  let uris : Array (String × PeerURI.Parsed) := #[
    ("spiffe://example.org/ns/a", {spiffe with path := "/ns/a".toUTF8}),
    ("https://user:p%20w@[::1]:443/a%2fb?q#x%23y", {
      scheme := "https".toUTF8, user := some ⟨"user".toUTF8, some "p w".toUTF8⟩
      host := "[::1]:443".toUTF8, path := "/a/b".toUTF8, rawPath := "/a%2fb".toUTF8
      rawQuery := "q".toUTF8, fragment := "x#y".toUTF8 }),
    ("mailto:a@b", {scheme := "mailto".toUTF8, opaquePart := "a@b".toUTF8})]
  for (input, expected) in uris.push (workload, {spiffe with path := "/workload".toUTF8}) do
    let .ok parsed := PeerURI.parse input.toUTF8 | throw (IO.userError s!"rejected valid URI {input}")
    check s!"wrong URI fields for {input}" (parsed == expected)
  let ips := #[
    ("127.0.0.1", true, "7f000001", ""),
    ("2001:db8::11", false, "20010db8000000000000000000000011", ""),
    ("fe80::1%eth0", false, "fe800000000000000000000000000001", "eth0"),
    ("::ffff:192.0.2.1", false, "00000000000000000000ffffc0000201", "")]
  for (input, is4, hex, zone) in ips.push (loopback, false, "00000000000000000000000000000001", "") do
    let .ok addr := PeerIP.parseAddr input.toUTF8 | throw (IO.userError s!"rejected valid IP {input}")
    check s!"wrong IP fields for {input}"
      (addr.is4 == is4 && addr.bytes == HaclStar.Hex.decode! hex && addr.zone == zone.toUTF8)
  let hosts := #["localhost", "LOCALHOST.", "127.0.0.1", "*.example.org", "[::1]"]
  for i in [:2048] do
    let label := s!"random identity case {i}"
    let noise ← bytes (← below 256)
    let text := asText noise
    certificateBytes noise label
    armor text text label
    names leaf noise noise text label
    let label := s!"mutated identity case {i}"
    certificateBytes (← mutate leaf.encoded) label
    let bad := asText (← mutate pem.toUTF8)
    let bundle := if i % 4 == 0 then bad ++ "\n" ++ pem else bad
    armor bundle (asText (← mutate key.toUTF8)) label
    names leaf (← mutate uris[i % uris.size]!.1.toUTF8) (← mutate ips[i % ips.size]!.1.toUTF8)
      (asText (← mutate hosts[i % hosts.size]!.toUTF8)) label

end

private inductive Endpoint where
  | client (state : Client.State)
  | server (state : Server.State)

private def Endpoint.readKeys : Endpoint → Option Record.TrafficKeys
  | .client s => s.readKeys?
  | .server s => s.readKeys?

private def Endpoint.cleanEOF : Endpoint → Bool
  | .client s => (Client.receiveEOF s).isOk
  | .server s => (Server.receiveEOF s).isOk

private def Endpoint.connected : Endpoint → Bool
  | .client s => s.connected
  | .server s => s.connected

private def terminal (ep : Endpoint) (label : String) : IO Unit := do
  check label (!ep.cleanEOF && ep.readKeys.isNone)
  match ep with
  | .client s =>
    check label (s.fatalClosed && s.closed && s.writeKeys?.isNone &&
      (Client.feed s ⟨#[0]⟩ matches .error .connectionClosed) &&
      (Client.sealApplication s ⟨#[1]⟩).toOption.isNone && (Client.closeNotify s).toOption.isNone &&
      (Client.sealFatalAlert s 80).toOption.isNone)
  | .server s =>
    check label (s.fatalClosed && s.closed && s.writeKeys?.isNone &&
      (Server.feed s ⟨#[0]⟩ matches .error .connectionClosed) &&
      (Server.sealApplication s ⟨#[1]⟩).toOption.isNone && (Server.closeNotify s).toOption.isNone &&
      (Server.sealFatalAlert s 80).toOption.isNone)

private inductive Outcome where
  | accepted (ep : Endpoint) (applicationData : ByteArray)
  | peerFatal (description : UInt8)
  | localFatal (authenticationFailed : Bool)

/-- Peer fatal alerts terminate immediately. On a local protocol error the
caller must first seal its alert using the failure's last committed state. -/
private def feed (ep : Endpoint) (chunk : ByteArray) (label : String) : IO Outcome := do
  match ep with
  | .client s =>
    match Client.feedWithFailure s chunk with
    | .ok out => return .accepted (.client out.state) out.plaintext
    | .error failure =>
      check label (!(Client.receiveEOF failure.state).isOk)
      if let .peerAlert _ d := failure.error then
        terminal (.client failure.state) label
        return .peerFatal d
      let some d := failure.error.fatalAlertDescription?
        | throw (IO.userError s!"{label} unexpected client failure {failure.error}")
      let sent ← result (Client.sealFatalAlert failure.state d)
      check label (!sent.wireBytes.isEmpty)
      terminal (.client sent.state) label
      return .localFatal (failure.error matches .recordLayer .authenticationFailed)
  | .server s =>
    match Server.feedWithFailure s chunk with
    | .ok out => return .accepted (.server out.state) out.plaintext
    | .error failure =>
      check label (!(Server.receiveEOF failure.state).isOk)
      if let .peerAlert _ d := failure.error then
        terminal (.server failure.state) label
        return .peerFatal d
      let sent ← result (Server.sealFailureAlert failure.state failure.error)
      check label (!sent.wireBytes.isEmpty)
      terminal (.server sent.state) label
      return .localFatal (failure.error matches .recordLayer .authenticationFailed)

private def incoming (ep : Endpoint) (kind : Record.ContentType) (body : ByteArray) : IO ByteArray := do
  match ep.readKeys with
  | some keys => return (← result (Record.seal keys kind body)).2
  | none => result (Record.encodePlaintext kind body)

private def recordsOf (wire : ByteArray) : IO (Array Record.RawRecord) := do
  let (d, records) ← result (Record.Decoder.feed {} wire)
  check "incomplete stream fixture" (d.buffered.isEmpty && !records.isEmpty)
  return records

/-- Withhold the last tag byte to catch plaintext released before authentication. -/
private def feedProtected (ep : Endpoint) (wire : ByteArray) (label : String) : IO Outcome := do
  let cut := wire.size - 1
  let first ← feed ep (wire.extract 0 cut) label
  let .accepted pending early := first | return first
  check (label ++ " delivered plaintext with incomplete tag") early.isEmpty
  feed pending (wire.extract cut wire.size) label

/-- Require local failure on the damaged record in isolation, then advance
with the intact control to test the next sequence number or key epoch. -/
private def protectedCases (initial : Endpoint) (records : Array Record.RawRecord)
    (expected : Array ByteArray) (phase : String) : IO Unit := do
  check phase (records.size == expected.size)
  let mut ep := initial
  for record in records, plain in expected, i in [:records.size] do
    let label := s!"{phase} record {i}"
    check label (record.contentType == .applicationData && record.fragment.size > Record.aeadTagLength)
    let wire := record.encode
    for (part, pos) in #[("header", 2), ("ciphertext", Record.headerLength),
                          ("tag", wire.size - Record.aeadTagLength)] do
      let damaged := wire.set! pos (wire[pos]! ^^^ 1)
      let name := s!"{label} flipped {part}"
      let .localFatal authFailed ← feedProtected ep damaged name
        | throw (IO.userError (name ++ " did not fail locally"))
      if pos >= Record.headerLength then check (name ++ " wrong authentication error") authFailed
    let .accepted next delivered ← feedProtected ep wire label
      | throw (IO.userError (label ++ " rejected valid record"))
    check (label ++ " wrong plaintext") (delivered == plain)
    ep := next

/-- Only the intact prefix of the fixture can contribute plaintext. For a bit
flip, stop at the changed record's declared end so no later failure can mask
acceptance. -/
private def streamBounds (records : Array Record.RawRecord) (expected : Array ByteArray)
    (sample : ByteArray) (flipped : Bool) : IO (Nat × ByteArray) := do
  let mut start := 0
  let mut allowed := ByteArray.empty
  for record in records, plain in expected do
    let stop := start + Record.headerLength + record.fragment.size
    if sample.extract start stop != record.encode then
      if !flipped then return (sample.size, allowed)
      let length := (Record.getUInt16 sample (start + 3)).toNat
      return (start + Record.headerLength + length, allowed)
    start := stop
    allowed := allowed ++ plain
  check "single-bit flip left protected stream unchanged" (!flipped)
  return (sample.size, allowed)

private def streamCases (initial : Endpoint) (wire : ByteArray) (phase : String)
    (expected : Array ByteArray := #[]) : Gen Unit := do
  let records ← recordsOf wire
  check phase (records.size > 1 && !initial.cleanEOF)
  let .accepted control controlData ← feed initial wire phase
    | throw (IO.userError (phase ++ " rejected valid control"))
  check phase (!control.cleanEOF)
  check (phase ++ " wrong control plaintext") (controlData == expected.foldl (· ++ ·) ByteArray.empty)
  if initial.connected then
    check (phase ++ " empty control plaintext") (!controlData.isEmpty)
    protectedCases initial records expected phase
  let update ← result (Handshake.encodeKeyUpdate .updateRequested)
  let alerts : Array UInt8 := #[10, 20, 40, 47, 50, 80, 110]
  for i in [:384] do
    let label := s!"{phase} stream {i}"
    let d := alerts[← below alerts.size]!
    let sample ← match i % 8 with
      | 0 => flipAt wire (← below wire.size)
      | 1 => pure (wire.extract 0 (← below wire.size))
      | 2 => pure (Record.encodeRawRecords (records.swapIfInBounds 0 (1 + (← below (records.size - 1)))))
      | 3 => pure (records[0]!.encode ++ wire)
      | 4 => flipAt wire (3 + (← below 2))
      | 5 => bytes (← below 256)
      -- Authenticate some malformed bodies to get past the AEAD check.
      | 6 => incoming initial .handshake (← mutate update.encoded)
      | _ => pure ((← incoming initial .alert ⟨#[2,d]⟩) ++ wire)
    let protectedFlip := initial.connected && (i % 8 == 0 || i % 8 == 4)
    let (limit, allowed) ← streamBounds records expected sample protectedFlip
    let mut delivered := ByteArray.empty
    let mut pos := 0
    let mut ep := initial
    let mut peerFatal := none
    let mut localFatal := false
    while pos < limit do
      -- A length flip may ask for more bytes than the entire fixture contains.
      -- Complete just that fragment without drawing extra random chunks.
      let (stop, chunk) ← if pos == sample.size then pure (limit, repeatByte (limit - pos) 0)
        else do
          let stop := min (min limit sample.size) (pos + 1 + (← below 64))
          pure (stop, sample.extract pos stop)
      match ← feed ep chunk label with
      | .accepted next applicationData =>
        delivered := delivered ++ applicationData
        check (label ++ " unauthorized plaintext") (delivered == allowed.extract 0 delivered.size)
        -- None of these generated streams contains a close_notify.
        check (label ++ " accepted bare EOF") (!next.cleanEOF)
        ep := next
      | .peerFatal actual =>
        peerFatal := some actual
        break
      | .localFatal _ =>
        localFatal := true
        break
      pos := stop
    if protectedFlip then check (label ++ " accepted flipped protected record") localFatal
    if i % 8 == 7 then check (label ++ " missed fatal alert") (peerFatal == some d)
    -- Connected fixtures contain only protected records. Reordering or
    -- replay changes the sequence number used to authenticate a record.
    if initial.connected && (i % 8 == 2 || i % 8 == 3) then
      check (label ++ " accepted reordered or replayed records") localFatal

/-- Regression from mutating the client's compatibility CCS in front of
Finished. The peer must see unexpected_message under the application keys. -/
private def malformedCCS (server : Server.State) (client : Client.State) : IO Unit := do
  let wire ← result (Record.encodePlaintext .changeCipherSpec ⟨#[2]⟩)
  let .error failure := Server.feedWithFailure server wire
    | throw (IO.userError "server accepted invalid CCS")
  check "wrong CCS failure" (failure.error matches .invalidCompatibilityChangeCipherSpec)
  let sent ← result (Server.sealFailureAlert failure.state failure.error)
  terminal (.server sent.state) "CCS sender"
  let .peerFatal 10 ← feed (.client client) sent.wireBytes "CCS recipient"
    | throw (IO.userError "expected fatal unexpected_message for invalid CCS")

/-- Snapshot both engines before and after installing handshake keys and
after authentication. Reuse each snapshot only within this offline test. -/
private def machines (leaf : TLS13.X509.Certificate) : Gen Seeds := do
  let hello ← result (Client.start {
    clientRandom := repeatByte 32 17, x25519Private := repeatByte 32 34
    legacySessionId := repeatByte 32 85, serverName := some "localhost"
    alpnProtocols := #["h2", "http/1.1"]
    peerAuth := some {
      trustStore := ⟨#[leaf]⟩, hostname := "localhost"
      now := leaf.tbsCertificate.validity.notBefore.unixSeconds + 1 } })
  let initial := Server.start {
    serverRandom := repeatByte 32 51, x25519Private := repeatByte 32 68
    certificateChain := #[leaf.encoded], alpnProtocols := ["h2"], cipherSuites := [.chacha20Poly1305Sha256]
    signingKey := .ed25519 (HaclStar.Hex.decode!
      "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be") }
  let flight ← result (Server.feed initial hello.wireBytes)
  let #[first] ← recordsOf hello.wireBytes | throw (IO.userError "expected one ClientHello")
  let serverRecords ← recordsOf flight.wireBytes
  let sh := serverRecords[0]!
  let protectedClient ← result (Client.feed hello.state sh.encode)
  let rest := Record.encodeRawRecords (serverRecords.extract 1 serverRecords.size)
  let finished ← result (Client.feed protectedClient.state rest)
  let done ← result (Server.feed flight.state finished.wireBytes)
  let c := finished.state
  let s := done.state
  check "test handshake" (c.connected && s.connected)
  malformedCCS flight.state c
  let split := first.fragment.size / 2
  let part1 := {first with fragment := first.fragment.extract 0 split}
  let part2 := {first with fragment := first.fragment.extract split first.fragment.size}
  streamCases (.server initial) (part1.encode ++ part2.encode) "server waiting for ClientHello"
  streamCases (.client hello.state) flight.wireBytes "client waiting for ServerHello"
  streamCases (.client protectedClient.state) rest "client waiting for EncryptedExtensions"
  streamCases (.server flight.state) finished.wireBytes "server waiting for Finished"
  let request ← result (Client.sealApplication c "request".toUTF8)
  let rekey ← result (Client.requestKeyUpdate request.state true)
  let more ← result (Client.sealApplication rekey.state "more".toUTF8)
  streamCases (.server s) (request.wireBytes ++ rekey.wireBytes ++ more.wireBytes) "connected server"
    #["request".toUTF8, .empty, "more".toUTF8]
  let reply ← result (Server.sealApplication s "response".toUTF8)
  let rekey ← result (Server.requestKeyUpdate reply.state true)
  let more ← result (Server.sealApplication rekey.state "more".toUTF8)
  streamCases (.client c) (reply.wireBytes ++ rekey.wireBytes ++ more.wireBytes) "connected client"
    #["response".toUTF8, .empty, "more".toUTF8]
  let cClose ← result (Client.closeNotify c)
  let sClose ← result (Server.closeNotify s)
  check "local close mistaken for peer close"
    (!(Client.receiveEOF cClose.state).isOk && !(Server.receiveEOF sClose.state).isOk)
  let cClosed ← result (Client.feed c sClose.wireBytes)
  let sClosed ← result (Server.feed s cClose.wireBytes)
  check "EOF after close_notify" ((Client.receiveEOF cClosed.state).isOk && (Server.receiveEOF sClosed.state).isOk)
  -- Seed the message mutator with the exact CertificateVerify and Finished
  -- from the authenticated flight, including the valid signature and MAC.
  let some keys := protectedClient.state.readKeys? | throw (IO.userError "missing handshake keys")
  let #[encrypted] := serverRecords.filter (·.contentType == .applicationData)
    | throw (IO.userError "expected one protected handshake record")
  let (_, plain) ← result (Record.open keys encrypted)
  let (_, rest) ← result (Handshake.decodeOne plain.fragment)
  let (certificate, rest) ← result (Handshake.decodeOne rest)
  let (certificateVerify, rest) ← result (Handshake.decodeOne rest)
  return {
    ch := ← result (Handshake.decode first.fragment)
    sh := ← result (Handshake.decode sh.fragment)
    certificate, certificateVerify, finished := ← result (Handshake.decode rest) }

def main (args : List String) : IO Unit := do
  let [certPath, keyPath] := args | throw (IO.userError "expected certificate and key fixtures")
  let pem ← IO.FS.readFile certPath
  let key ← IO.FS.readFile keyPath
  let #[leaf] ← result (TLS13.X509.Certificate.decodePEM pem) | throw (IO.userError "expected one leaf")
  discard <| result (TLS13.X509.Certificate.decodePeer leaf.encoded)
  discard <| result (TLS13.X509.PrivateKey.decodePEM key)
  check "SplitMix64 first word" ((← splitMix64.run' 0) == 0xe220a8397b1dcdaf)
  framing.run' 0x1b040001
  let seeds ← (machines leaf).run' 0x1b040002
  (handshakes seeds).run' 0x1b040003
  (identities leaf pem key).run' 0x1b040004
