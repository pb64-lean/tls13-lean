import Tls.Server
import Tls.Client

/-!
Wire-level tests for the shared TLS 1.3 handshake codecs. The rich ClientHello
deliberately looks unlike `encodeClientHello`: extensions are reordered, GREASE
and unknown values are present, and a 1216-byte X25519MLKEM768 share precedes
GREASE, P-256, and classical X25519 shares. This protects the server input
boundary from becoming coupled to the minimal in-repo client encoder.
-/

open Tls

private def resolveFixture (path : String) : IO String := do
  if ← System.FilePath.pathExists path then pure path
  else pure ("../tls13-lean+/" ++ path)

-- Keep comparisons generic to avoid importing private specialization IR in 4.35.
@[nospecialize] private def same [BEq α] (left right : α) : Bool := BEq.beq left right
local infix:50 (priority := high) " == " => same

private def u16 (n : UInt16) : ByteArray :=
  (ByteArray.empty.push (n >>> 8).toUInt8).push n.toUInt8

private def u32 (n : UInt32) : ByteArray :=
  (((ByteArray.empty.push (n >>> 24).toUInt8).push
    (n >>> 16).toUInt8).push (n >>> 8).toUInt8).push n.toUInt8

private def v8 (bytes : ByteArray) : ByteArray :=
  ByteArray.empty.push (UInt8.ofNat bytes.size) ++ bytes

private def v16 (bytes : ByteArray) : ByteArray :=
  u16 (UInt16.ofNat bytes.size) ++ bytes

private def ext (extensionType : UInt16) (data : ByteArray) : ByteArray :=
  u16 extensionType ++ v16 data

private def repeated (n : Nat) (byte : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate n byte)

private def keyShare (group : UInt16) (keyExchange : ByteArray) : ByteArray :=
  u16 group ++ v16 keyExchange

private def pskExtension (identity : String) (age : UInt32)
    (binderByte : UInt8) : ByteArray :=
  let identities := v16 identity.toUTF8 ++ u32 age
  let binders := v8 (repeated 32 binderByte)
  ext Handshake.preSharedKeyExtension (v16 identities ++ v16 binders)

-- Retain the hybrid offer alongside classical fallback and unknown GREASE.
private def x25519Mlkem768Group : UInt16 := Handshake.x25519mlkem768Group

private def makeClientHello (extensions : Option ByteArray)
    (compression : ByteArray := ByteArray.empty.push 0)
    (cipherSuites : ByteArray :=
      u16 0x0a0a ++ u16 0x1301 ++ u16 Handshake.tlsChaCha20Poly1305Sha256) :
    Except String Handshake.Message := do
  let mut body := u16 Handshake.legacyTls12Version
  body := body ++ repeated 32 0x42
  -- Deliberately nonstandard length: real ClientHellos need not use the
  -- common 32-byte compatibility value.
  body := body ++ v8 (repeated 17 0xa5)
  body := body ++ v16 cipherSuites
  body := body ++ v8 compression
  if let some extensionBytes := extensions then
    body := body ++ v16 extensionBytes
  Handshake.frame Handshake.clientHelloType body

private def unwrap (label : String) (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: unexpected error: {error}")

private def unwrapRecord (label : String) (result : Except Record.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: unexpected error: {error}")

private def unwrapServer (label : String) (result : Except Server.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: unexpected error: {error}")

private def expectNoCipher (label : String) (result : Except Server.Error α) : IO Unit :=
  match result with
  | .error .noSupportedCipherSuite => pure ()
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectMissingExtension (label : String) (extensionType : UInt16)
    (result : Except Server.Error α) : IO Unit :=
  match result with
  | .error error@(.missingRequiredExtension actual) =>
      unless actual == extensionType && error.fatalAlertDescription? == some 109 do
        throw (IO.userError
          s!"{label}: wrong missing extension {actual}, expected {extensionType}")
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectInvalidRetry (label : String) (result : Except Server.Error α) : IO Unit :=
  match result with
  | .error error@(.invalidRetryClientHello _) =>
      unless error.fatalAlertDescription? == some 47 do
        throw (IO.userError s!"{label} did not map to illegal_parameter")
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectUnexpectedRecord (label : String)
    (result : Except Server.Error α) : IO Unit :=
  match result with
  | .error (.unexpectedRecord _ _) => pure ()
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectError (label : String) (result : Except String α) : IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def checkRetryFlight (label : String) (offered : Handshake.Message)
    (flight : Server.Output) : IO Unit := do
  let hello ← unwrap s!"{label}: parse offered ClientHello"
    (Handshake.parseClientHello offered)
  check s!"{label}: wrong retry state"
    (flight.state.phase == .waitingSecondClientHello &&
      flight.state.retryGroup? == some .x25519 &&
      !flight.state.connected && flight.state.readKeys?.isNone &&
      flight.state.writeKeys?.isNone && flight.state.compatibilityCcsSent)
  let (decoder, records) ← unwrapRecord s!"{label}: decode retry records"
    (({} : Record.Decoder).feed flight.wireBytes)
  check s!"{label}: wrong retry flight or trailing bytes"
    (decoder.buffered.isEmpty &&
      records.map (·.contentType) == #[.handshake, .changeCipherSpec])
  check s!"{label}: wrong compatibility CCS"
    (records[1]!.fragment == ByteArray.mk #[1])
  let message ← unwrap s!"{label}: decode HelloRetryRequest"
    (Handshake.decode records[0]!.fragment)
  check s!"{label}: response was not HelloRetryRequest"
    (Handshake.isHelloRetryRequest message)
  let retry ← unwrap s!"{label}: parse HelloRetryRequest"
    (Handshake.parseHelloRetryRequest message)
  check s!"{label}: wrong retry group, cipher, or session ID"
    (retry.selectedGroup == some .x25519 && retry.cookie.isNone &&
      retry.cipherSuite == Handshake.tlsChaCha20Poly1305Sha256 &&
      retry.legacySessionIdEcho == hello.legacySessionId)
  let (synthetic, tail) ← unwrap s!"{label}: decode retry transcript"
    (Handshake.decodeOne flight.state.transcript)
  check s!"{label}: retry transcript did not retain exact ClientHello hash"
    (synthetic.msgType == Handshake.messageHashType &&
      synthetic.body == HaclStar.sha256 offered.encoded &&
      tail == message.encoded)

private def richExtensions : ByteArray :=
  let greaseExtension := ext 0x1a1a (ByteArray.mk #[0xde, 0xad, 0xbe, 0xef, 0x01])
  let shares :=
    keyShare x25519Mlkem768Group (repeated 1216 0x91) ++
    keyShare 0x2a2a (ByteArray.mk #[0x99, 0x98, 0x97]) ++
    keyShare Handshake.secp256r1Group
      (ByteArray.empty.push 4 ++ repeated 64 0x33) ++
    keyShare Handshake.x25519Group (repeated 32 0x44)
  let keyShareExtension := ext Handshake.keyShareExtension (v16 shares)
  let alpnNames :=
    v8 (ByteArray.mk #[0xff, 0xfe]) ++ v8 "h2".toUTF8 ++ v8 "http/1.1".toUTF8
  let alpn := ext Handshake.alpnExtension (v16 alpnNames)
  let versions := ext Handshake.supportedVersionsExtension
    (v8 (u16 0x7a7a ++ u16 Handshake.tls13Version ++ u16 0x0303))
  let hostName := ByteArray.empty.push 0 ++ v16 "interop.example".toUTF8
  let sni := ext Handshake.serverNameExtension (v16 hostName)
  let signatures := ext Handshake.signatureAlgorithmsExtension
    (v16 (u16 0x3a3a ++ u16 Handshake.ed25519 ++
      u16 Handshake.ecdsaSecp256r1Sha256))
  let groups := ext Handshake.supportedGroupsExtension
    (v16 (u16 x25519Mlkem768Group ++ u16 0x2a2a ++
      u16 Handshake.secp256r1Group ++ u16 Handshake.x25519Group))
  -- In particular, supported_versions and supported_groups are not first and
  -- key_share precedes supported_groups.
  greaseExtension ++ keyShareExtension ++ alpn ++ versions ++ sni ++ signatures ++ groups

/-- Build a retry independently of the encoder so invalid and reordered
extensions reach the parser unchanged. -/
private def makeRetry (extensions : ByteArray) : IO Handshake.Message :=
  unwrap "frame retry" (Handshake.frame Handshake.serverHelloType
    (u16 0x0303 ++ Handshake.helloRetryRequestRandom ++ v8 .empty ++
      u16 0x1302 ++ ByteArray.mk #[0] ++ v16 extensions))

private def testRetryCodecs : IO Unit := do
  let version := ext 43 (u16 0x0304)
  let share := ext 51 (u16 Handshake.secp256r1Group)
  let cookie := ByteArray.mk #[0, 0xff, 3, 0]
  let cookieExt := ext 44 (v16 cookie)
  let reordered ← makeRetry (cookieExt ++ share ++ version)
  let parsed ← unwrap "parse reordered HRR" (Handshake.parseHelloRetryRequest reordered)
  check "reordered HRR fields"
    (parsed.selectedGroup == some .secp256r1 && parsed.cookie == some cookie &&
      parsed.cipherSuite == 0x1302 && parsed.encoded == reordered.encoded)
  for (label, extensions) in [
      ("no change", version), ("missing version", share),
      ("wrong version", ext 43 (u16 0x0303) ++ cookieExt),
      ("trailing version", ext 43 ((u16 0x0304).push 0) ++ share),
      ("duplicate version", version ++ share ++ version),
      ("duplicate key_share", version ++ share ++ share),
      ("duplicate cookie", version ++ cookieExt ++ cookieExt),
      ("unknown group", version ++ ext 51 (u16 0x7a7a)),
      ("trailing group", version ++ ext 51 ((u16 Handshake.x25519Group).push 0)),
      ("unknown extension", version ++ share ++ ext 0x7a7a .empty),
      ("disallowed PSK", version ++ cookieExt ++ ext 41 (u16 0))] do
    expectError s!"HRR accepted {label}" (Handshake.parseHelloRetryRequest (← makeRetry extensions))

  let config : Handshake.ClientHelloConfig := {
    random := repeated 32 0x81, x25519PublicKey := repeated 32 0x82
    p256PublicKey := ByteArray.mk #[4] ++ repeated 64 0x83
    offeredKeyShareGroups := some #[.secp256r1] }
  expectError "encoded HRR requesting no change" (Handshake.encodeHelloRetryRequest .empty none)
  for invalid in [ByteArray.empty, repeated 65536 0xff] do
    expectError "encoded invalid HRR cookie"
      (Handshake.encodeHelloRetryRequest .empty (some .x25519) 0x1302 (some invalid))
    expectError "encoded invalid ClientHello cookie"
      (Handshake.encodeClientHello {config with cookie := some invalid})
  for badBody in [ByteArray.empty, u16 0, (u16 2).push 1, (v16 cookie).push 0] do
    let badExt := ext 44 badBody
    expectError "HRR accepted malformed cookie"
      (Handshake.parseHelloRetryRequest (← makeRetry (version ++ share ++ badExt)))
    let ch ← unwrap "frame malformed cookie" (makeClientHello (some (richExtensions ++ badExt)))
    expectError "ClientHello accepted malformed cookie" (Handshake.parseClientHello ch)
  for bytes in [ByteArray.mk #[0], cookie, repeated 257 0x55] do
    for group in [none, some Handshake.NamedGroup.secp256r1] do
      let hrr ← unwrap "encode retry with cookie"
        (Handshake.encodeHelloRetryRequest .empty group 0x1302 (some bytes))
      let retry ← unwrap "parse retry with cookie" (Handshake.parseHelloRetryRequest hrr)
      check "HRR cookie length or payload changed"
        (retry.selectedGroup == group && retry.cookie == some bytes &&
          retry.extensions.any (fun e => e.extensionType == 44 && e.data == v16 bytes))
    let encoded ← unwrap "encode ClientHello cookie"
      (Handshake.encodeClientHello {config with cookie := some bytes})
    let ch ← unwrap "parse ClientHello cookie" (Handshake.parseClientHello encoded)
    check "ClientHello cookie length or payload changed"
      (ch.cookie == some bytes && ch.extensions.any
        (fun e => e.extensionType == 44 && e.data == v16 bytes))
    check "advertised groups coupled to eager shares"
      (ch.supportedGroups == #[.x25519, .secp256r1] &&
        ch.keyShareGroupIds == #[Handshake.secp256r1Group] &&
        ch.keyShares.map (·.keyExchange) == config.p256PublicKey.toArray)

private def testRetryCookies (config : Server.Config) : IO Unit := do
  let wire := fun extensions => do
    let message ← unwrap "frame retry ClientHello" (makeClientHello (some extensions))
    unwrapRecord "record retry ClientHello" (Record.encodePlaintext .handshake message.encoded)
  let cookie := ByteArray.mk #[0x81, 0, 0xff]
  let server := Server.start {config with retryCookie := some cookie}
  let baseExtensions := ext 43 (v8 (u16 0x0304)) ++
    ext 10 (v16 (u16 0x7a7a ++ u16 Handshake.x25519Group)) ++
    ext 13 (v16 (u16 Handshake.ed25519))
  let share := keyShare Handshake.x25519Group (repeated 32 0x61)
  let grease := keyShare 0x7a7a (ByteArray.mk #[0xaa])
  let eager := baseExtensions ++ ext 51 (v16 (grease ++ share))
  let deferred := baseExtensions ++ ext 51 (v16 .empty)
  let single := baseExtensions ++ ext 51 (v16 share)
  for invalid in [ByteArray.empty, repeated 65536 0xff] do
    let .error (.invalidConfig _) := Server.feed
        (Server.start {config with retryCookie := some invalid}) (← wire eager)
      | throw (IO.userError "server allowed an invalid retryCookie configuration")
  let noCookie ← unwrapServer "request key share only"
    (Server.feed (Server.start config) (← wire deferred))
  expectInvalidRetry "unrequested CH2 cookie"
    (Server.feed noCookie.state (← wire (single ++ ext 44 (v16 cookie))))
  for cookieOnly in [true, false] do
    let first := if cookieOnly then eager else deferred
    let second := if cookieOnly then eager else single
    let flight ← unwrapServer "request retry cookie" (Server.feed server (← wire first))
    check "wrong cookie retry state" (flight.state.expectedCookie? == some cookie &&
      flight.state.retryGroup? == (if cookieOnly then none else some .x25519))
    expectMissingExtension "missing CH2 cookie" Handshake.cookieExtension
      (Server.feed flight.state (← wire second))
    expectInvalidRetry "mismatched CH2 cookie"
      (Server.feed flight.state (← wire (second ++ ext 44 (v16 (cookie.set! 0 0x82)))))
    if cookieOnly then
      -- A changed opaque share is invisible in the list of recognized groups.
      for changed in [share, grease.set! (grease.size - 1) 0xbb ++ share,
          grease ++ share.set! (share.size - 1) 0x62] do
        let altered := baseExtensions ++ ext 51 (v16 changed) ++ ext 44 (v16 cookie)
        expectInvalidRetry "cookie-only retry changed key_share"
          (Server.feed flight.state (← wire altered))
    let greaseExt := ext 0x7a7a (ByteArray.mk #[0x01, 0x00, 0xff])
    let withOpaque ← unwrapServer "retry with GREASE and padding"
      (Server.feed server (← wire (first ++ greaseExt ++ ext 21 (repeated 3 0) ++ ext 42 .empty)))
    let echoed := second ++ ext 44 (v16 cookie) ++ ext 21 (repeated 8 0)
    for extra in [ByteArray.empty, greaseExt.set! (greaseExt.size - 1) 0, greaseExt ++ ext 0x9a9a .empty] do
      expectInvalidRetry "changed, missing or added opaque CH2 extension"
        (Server.feed withOpaque.state (← wire (echoed ++ extra)))
    expectInvalidRetry "CH2 non-delta extension moved"
      (Server.feed withOpaque.state (← wire (greaseExt ++ echoed)))
    let _ ← unwrapServer "allow CH2 padding change, early_data removal and cookie/share changes"
      (Server.feed withOpaque.state (← wire (echoed ++ greaseExt)))
    let accepted ← unwrapServer "accept echoed cookie"
      (Server.feed flight.state (← wire (second ++ ext 44 (v16 cookie))))
    check "server retained retry cookie after CH2"
      (accepted.state.phase == .waitingClientFinished && accepted.state.expectedCookie?.isNone &&
        accepted.state.retryCookie.isNone && accepted.state.retryHello?.isNone &&
        accepted.state.retryGroup?.isNone)

private def testRequiredExtensionAndEmptyRecordFailures
    (serverConfig : Server.Config) : IO Unit := do
  let emptyHandshakeRecord ← unwrapRecord "frame empty Handshake record"
    (Record.encodePlaintext .handshake ByteArray.empty)
  expectUnexpectedRecord "server accepted an empty Handshake record"
    (Server.feed (Server.start serverConfig) emptyHandshakeRecord)

  let noSupportedGroups :=
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version)) ++
    ext Handshake.keyShareExtension
      (v16 (keyShare Handshake.x25519Group (repeated 32 0x44))) ++
    ext Handshake.signatureAlgorithmsExtension (v16 (u16 Handshake.ed25519))
  let noSupportedGroupsMessage ← unwrap "frame missing supported_groups"
    (makeClientHello (some noSupportedGroups))
  let noSupportedGroupsWire ← unwrapRecord "record missing supported_groups"
    (Record.encodePlaintext .handshake noSupportedGroupsMessage.encoded)
  expectMissingExtension "missing supported_groups" Handshake.supportedGroupsExtension
    (Server.feed (Server.start serverConfig) noSupportedGroupsWire)
  match Server.feed (Server.start {serverConfig with compatProfile := .go124}) noSupportedGroupsWire with
  | .error .noSupportedGroup => pure ()
  | .error error =>
      throw (IO.userError s!"missing supported_groups: wrong error: {error}")
  | .ok _ => throw (IO.userError "server accepted missing supported_groups")
  check "missing supported_groups does not map to handshake_failure"
    (Server.Error.fatalAlertDescription? .noSupportedGroup == some 40)

  let noKeyShare :=
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version)) ++
    ext Handshake.supportedGroupsExtension (v16 (u16 Handshake.x25519Group)) ++
    ext Handshake.signatureAlgorithmsExtension (v16 (u16 Handshake.ed25519))
  let noKeyShareMessage ← unwrap "frame missing key_share"
    (makeClientHello (some noKeyShare))
  let noKeyShareWire ← unwrapRecord "record missing key_share"
    (Record.encodePlaintext .handshake noKeyShareMessage.encoded)
  check "missing key_share confused with empty key_share"
    (!(← IO.ofExcept (Handshake.parseClientHello noKeyShareMessage)).hasKeyShareExtension)
  expectMissingExtension "missing key_share" Handshake.keyShareExtension
    (Server.feed (Server.start serverConfig) noKeyShareWire)
  let noKeyShareRetry ← unwrapServer "Go server retries absent key_share"
    (Server.feed (Server.start {serverConfig with compatProfile := .go124}) noKeyShareWire)
  checkRetryFlight "absent key_share" noKeyShareMessage noKeyShareRetry

  let noSignatureAlgorithms :=
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version)) ++
    ext Handshake.supportedGroupsExtension (v16 (u16 Handshake.x25519Group)) ++
    ext Handshake.keyShareExtension
      (v16 (keyShare Handshake.x25519Group (repeated 32 0x44)))
  let noSignatureMessage ← unwrap "frame missing signature_algorithms"
    (makeClientHello (some noSignatureAlgorithms))
  let noSignatureWire ← unwrapRecord "record missing signature_algorithms"
    (Record.encodePlaintext .handshake noSignatureMessage.encoded)
  expectMissingExtension "server accepted missing signature_algorithms"
    Handshake.signatureAlgorithmsExtension
    (Server.feed (Server.start serverConfig) noSignatureWire)
  check "missing extension does not map to missing_extension alert"
    (Server.Error.fatalAlertDescription?
      (.missingRequiredExtension Handshake.signatureAlgorithmsExtension) == some 109)

private def expectServerAlert (label : String) (alert : UInt8)
    (result : Except Server.Error Server.Output) : IO Unit := do
  let .error e := result | throw (IO.userError s!"{label} unexpectedly accepted")
  check s!"{label} expected {alert}, got {e}" (e.fatalAlertDescription? == some alert)

/-- Exercise policy through the record decoder, including non-UTF-8 ALPN and
PSK syntax when no ticket keys are installed. -/
private def testProfiles (config : Server.Config) : IO Unit := do
  let strict := Server.start {config with alpnProtocols := ["h2"]}
  let compat := Server.start {config with alpnProtocols := ["h2"], compatProfile := .go124}
  check "server did not default to strict" (strict.compatProfile == .strict)
  let noSessionId ← IO.ofExcept (Client.start {
    clientRandom := repeated 32 0x50, x25519Private := repeated 32 0x51})
  let flight ← unwrapServer "empty legacy_session_id" (Server.feed strict noSessionId.wireBytes)
  let (_, records) ← unwrapRecord "empty session ID flight"
    (({} : Record.Decoder).feed flight.wireBytes)
  check "server sent compatibility CCS without a session ID"
    (!flight.state.compatibilityCcsSent && !records.any (·.contentType == .changeCipherSpec))
  let wire := fun (extensions : ByteArray) (version : UInt16) => do
    let msg ← IO.ofExcept (makeClientHello (some extensions))
    let bytes := u16 version ++ msg.body.extract 2 msg.body.size
    let frame ← IO.ofExcept (Handshake.frame Handshake.clientHelloType bytes)
    unwrapRecord "profile ClientHello" (Record.encodePlaintext .handshake frame.encoded)
  let base := ext 43 (v8 (u16 0x0304)) ++ ext 13 (v16 (u16 Handshake.ed25519))
  let supported := ext 10 (v16 (u16 0x7a7a ++ u16 Handshake.x25519Group))
  let x := keyShare Handshake.x25519Group (repeated 32 0x44)
  let shares := fun bytes => ext 51 (v16 bytes)
  let regular := base ++ supported ++ shares x
  for extensions in [none, some .empty, some supported,
      some (ext Handshake.supportedVersionsExtension (v8 (u16 0x0303)))] do
    let old ← IO.ofExcept (makeClientHello extensions (cipherSuites := u16 0xc02f))
    let legacy ← unwrapRecord "legacy ClientHello" (Record.encodePlaintext .handshake old.encoded)
    for server in [strict, compat] do
      expectServerAlert "ClientHello without TLS 1.3" 70 (Server.feed server legacy)
  let misplaced ← wire (regular ++ ext Handshake.oidFiltersExtension (v16 .empty)) 0x0303
  expectServerAlert "oid_filters in ClientHello" 47 (Server.feed strict misplaced)
  discard <| unwrapServer "Go ignores ClientHello oid_filters" (Server.feed compat misplaced)
  for version in [0x0301, 0x0302, 0x0304] do
    let hello ← wire regular version
    expectServerAlert "invalid legacy_version" 70 (Server.feed strict hello)
    let selected ← unwrapServer "Go legacy_version" (Server.feed compat hello)
    check "Go legacy_version did not complete the flight"
      (selected.state.phase == .waitingClientFinished)
  for entries in [x ++ x, x ++ keyShare 0x7a7a (repeated 1 1),
      keyShare 0x1a1a (repeated 1 1) ++ x] do
    let hello ← wire (base ++ supported ++ shares entries) 0x0303
    expectServerAlert "duplicate, reordered or unadvertised key share" 47 (Server.feed strict hello)
    let _ ← unwrapServer "Go loose key shares" (Server.feed compat hello)
  let duplicateGroups := ext 10 (v16 (u16 Handshake.x25519Group ++ u16 Handshake.x25519Group))
  expectServerAlert "duplicate shares even with repeated group IDs" 47
    (Server.feed strict (← wire (base ++ duplicateGroups ++ shares (x ++ x)) 0x0303))
  let psk := fun binders => ext 41 (v16 (v16 "identity".toUTF8 ++ u32 0) ++ v16 binders)
  let modes := ext 45 (v8 (ByteArray.mk #[1]))
  let full := v8 (repeated 32 0x11)
  for (binders, alert) in [(v8 (repeated 31 0x11), 50), (full ++ full, 47)] do
    let hello ← wire (regular ++ modes ++ psk binders) 0x0303
    expectServerAlert "invalid PSK binder shape" alert (Server.feed strict hello)
    let _ ← unwrapServer "Go PSK fallback" (Server.feed compat hello)
  let nonfinal ← wire (regular ++ modes ++ psk full ++ ext 21 .empty) 0x0303
  let compressed ← IO.ofExcept (makeClientHello (some regular) ⟨#[1]⟩)
  for hello in [nonfinal, ← unwrapRecord "compression" (Record.encodePlaintext .handshake compressed.encoded)] do
    for (state, version, description) in [(strict, 3, 47), (compat, 1, 10)] do
      let .error failed := Server.feedWithFailure state hello
        | throw (IO.userError "invalid ClientHello parameter accepted")
      let alert ← unwrapServer "ClientHello parameter alert" (Server.sealFailureAlert failed.state failed.error)
      check "ClientHello parameter alert description or legacy_record_version"
        (failed.error.fatalAlertDescription? == some description &&
          alert.wireBytes == ByteArray.mk #[21,3,version,0,2,2,description])
  for offer in [ByteArray.empty, psk full] do
    let emptyModes ← wire (regular ++ ext 45 (v8 .empty) ++ offer) 0x0303
    expectServerAlert "empty PSK modes" 50 (Server.feed strict emptyModes)
    let _ ← unwrapServer "Go empty PSK modes" (Server.feed compat emptyModes)
  let early ← wire (regular ++ ext 42 .empty ++ modes ++ psk full) 0x0303
  expectServerAlert "Go early_data" 110 (Server.feed compat early)
  let declined ← unwrapServer "decline early_data"
    (Server.feed {strict with requestClientCertificate := true} early)
  check "early_data interrupted the full handshake" (declined.state.phase == .waitingClientFinished)
  let (_, tail) ← IO.ofExcept (Handshake.decodeOne declined.state.transcript)
  let (_, tail) ← IO.ofExcept (Handshake.decodeOne tail)
  let (msg, _) ← IO.ofExcept (Handshake.decodeOne tail)
  let ee ← IO.ofExcept (Handshake.parseEncryptedExtensions msg)
  check "early_data advertised by server" (!ee.extensions.any (·.extensionType == 42))
  let alpn := fun names => ext 16 (v16 names)
  let http ← wire (regular ++ alpn (v8 "http/1.1".toUTF8)) 0x0303
  expectServerAlert "h2-only mismatch" 120 (Server.feed strict http)
  let bypass ← unwrapServer "Go h2 mismatch fallback" (Server.feed compat http)
  check "Go fallback incorrectly selected ALPN" bypass.state.alpnSelected.isNone
  let binary := v8 (ByteArray.mk #[0xff, 0x00, 0xfe])
  expectServerAlert "opaque ALPN request treated as absent" 120
    (Server.feed strict (← wire (regular ++ alpn binary) 0x0303))
  let mixed ← unwrapServer "mixed binary ALPN negotiation"
    (Server.feed strict (← wire (regular ++ alpn (binary ++ v8 "h2".toUTF8)) 0x0303))
  check "ALPN byte match was lost" (mixed.state.alpnSelected == some "h2")
  -- Both offers have the same UTF-8 projection, and both negotiate h2.
  let opaqueOffer := fun b => alpn (v8 "h2".toUTF8 ++ v8 (ByteArray.mk #[b]))
  let first ← wire (base ++ supported ++ shares .empty ++ opaqueOffer 0xff) 0x0303
  let retry ← unwrapServer "Go opaque ALPN retry" (Server.feed compat first)
  check "expected HRR for empty key_share" (retry.state.phase == .waitingSecondClientHello)
  let unchanged ← unwrapServer "unchanged opaque ALPN"
    (Server.feed retry.state (← wire (regular ++ opaqueOffer 0xff) 0x0303))
  check "retry lost h2" (unchanged.state.alpnSelected == some "h2")
  expectServerAlert "Go changed opaque ALPN after HRR" 47
    (Server.feed retry.state (← wire (regular ++ opaqueOffer 0xfe) 0x0303))

private def testLargeExtensionBlock : IO Unit := do
  -- Fill the 16-bit vector to within three bytes of its maximum length.
  let mut bytes := ByteArray.empty
  for i in [:16383] do
    bytes := Handshake.appendUInt16 (Handshake.appendUInt16 bytes i.toUInt16) 0
  let parsed ← IO.ofExcept (Handshake.parseExtensions bytes)
  check "large extension block lost wire order" (parsed.size == 16383 &&
    parsed[0]!.extensionType == 0 && parsed[16382]!.extensionType == 16382)
  expectError "duplicate at end of large extension block"
    (Handshake.parseExtensions (bytes ++ ext 0 .empty))

private def expectClientAlert (label : String) (alert : UInt8)
    (result : Except Client.Error Client.Output) : IO Unit := do
  let .error e := result | throw (IO.userError s!"{label} unexpectedly accepted")
  check s!"{label} expected {alert}, got {e}" (e.fatalAlertDescription? == some alert)

private def protectedHandshake (state : Client.State) (bytes : ByteArray) : IO ByteArray := do
  let some keys := state.readKeys? | throw (IO.userError "missing handshake read keys")
  pure (← unwrapRecord "seal server flight" (Record.«seal» keys .handshake bytes)).2

private def testClientExtensions (certDer : ByteArray) : IO Unit := do
  let config : Client.Config := {clientRandom := repeated 32 0x10, x25519Private := repeated 32 0x20}
  let client ← IO.ofExcept (Client.start config)
  check "initial record is not 0x0301" (client.wireBytes.extract 1 3 == u16 0x0301)
  let strict := client.state
  let hello := fun extra => do
    let share := keyShare Handshake.x25519Group (HaclStar.X25519.base (repeated 32 0x30))
    let exts := ext 43 (u16 0x0304) ++ ext 51 share ++ extra
    let msg ← IO.ofExcept (Handshake.frame Handshake.serverHelloType
      (u16 0x0303 ++ repeated 32 0x40 ++ v8 .empty ++ u16 0x1303 ++
        ByteArray.mk #[0] ++ v16 exts))
    unwrapRecord "ServerHello" (Record.encodePlaintext .handshake msg.encoded)
  for t in [0, 5, 10, 13, 16, 21, 42, 44, 45, 48, 50] do
    expectClientAlert s!"misplaced ServerHello extension {t}" 47
      (Client.feed strict (← hello (ext t .empty)))
  for extra in [ext 0x7a7a .empty, ext 41 (u16 0)] do
    expectClientAlert "unknown or unsolicited ServerHello extension" 110
      (Client.feed strict (← hello extra))
  let accepted ← IO.ofExcept (Client.feed strict (← hello .empty))
  let ee := fun exts => IO.ofExcept (Handshake.frame Handshake.encryptedExtensionsType (v16 exts))
  let sendEE := fun state exts => do
    let wire ← protectedHandshake state (← ee exts).encoded
    pure (Client.feed state wire)
  for t in [5, 13, 21, 41, 43, 44, 45, 48, 50, 51] do
    expectClientAlert s!"misplaced EncryptedExtensions extension {t}" 47
      (← sendEE accepted.state (ext t .empty))
  let alpn := ext 16 (v16 (v8 "h2".toUTF8))
  for extra in [ext 0x7a7a .empty, ext 0 .empty, ext 42 .empty, alpn] do
    expectClientAlert "unknown or unsolicited EncryptedExtensions" 110
      (← sendEE accepted.state extra)
  let withOffers ← IO.ofExcept (Client.start {config with
    serverName := some "localhost", alpnProtocols := #["h2"]})
  let offered ← IO.ofExcept (Client.feed withOffers.state (← hello .empty))
  expectClientAlert "nonempty server_name acknowledgment" 50
    (← sendEE offered.state (ext 0 (ByteArray.mk #[1])))
  let selected ← IO.ofExcept (← sendEE offered.state
    (ext 0 .empty ++ alpn ++ ext 10 (v16 (u16 Handshake.x25519Group))))
  check "valid solicited extensions rejected" (selected.state.alpnSelected == some "h2")
  let waiting ← IO.ofExcept (← sendEE accepted.state .empty)
  let entry ← IO.ofExcept (Handshake.encodeVector24 certDer)
  let sendCert := fun list => do
    let body := v8 .empty ++ (← IO.ofExcept (Handshake.encodeVector24 list))
    let msg ← IO.ofExcept (Handshake.frame Handshake.certificateType body)
    pure (Client.feed waiting.state (← protectedHandshake waiting.state msg.encoded))
  let sendRequestWith := fun extensions => do
    let msg ← IO.ofExcept (Handshake.frame Handshake.certificateRequestType
      (v8 .empty ++ v16 extensions))
    pure (Client.feed waiting.state (← protectedHandshake waiting.state msg.encoded))
  let sendRequest := fun extra => sendRequestWith (ext 13 (v16 (u16 Handshake.ed25519)) ++ extra)
  for exts in [ByteArray.empty, ext 50 (v16 (u16 Handshake.ed25519))] do
    let .error err@(.missingRequiredExtension 13) := ← sendRequestWith exts
      | throw (IO.userError "CertificateRequest without signature_algorithms lost missing_extension")
    check "wrong missing_extension alert" (err.fatalAlertDescription? == some 109)
  for body in [ByteArray.empty, v16 .empty] do
    expectClientAlert "empty CertificateRequest signature_algorithms" 50
      (← sendRequestWith (ext 13 body))
  let connected := {waiting.state with phase := .connected}
  let sendTicket := fun extra => do
    let msg ← IO.ofExcept (Handshake.frame Handshake.newSessionTicketType
      (u32 60 ++ u32 0 ++ v8 .empty ++ v16 "ticket".toUTF8 ++ v16 extra))
    pure (Client.feed connected (← protectedHandshake connected msg.encoded))
  for t in [0, 10, 16, 21, 41, 43, 44, 45, 49, 51] do
    let misplaced := ext t .empty
    expectClientAlert s!"misplaced CertificateEntry extension {t}" 47
      (← sendCert (entry ++ v16 misplaced))
    expectClientAlert s!"misplaced CertificateRequest extension {t}" 47 (← sendRequest misplaced)
    expectClientAlert s!"misplaced NewSessionTicket extension {t}" 47 (← sendTicket misplaced)
  for t in [13, 47, 48, 50] do
    expectClientAlert s!"misplaced intermediate extension {t}" 47
      (← sendCert (entry ++ v16 .empty ++ entry ++ v16 (ext t .empty)))
    expectClientAlert s!"misplaced NewSessionTicket extension {t}" 47 (← sendTicket (ext t .empty))
  expectClientAlert "early_data in CertificateRequest" 47 (← sendRequest (ext 42 (u32 123)))
  expectClientAlert "malformed early_data in NewSessionTicket" 50 (← sendTicket (ext 42 (u16 123)))
  let unknown := ext 0x7a7a .empty
  let _ ← IO.ofExcept (← sendRequest (unknown ++ ext 5 .empty ++ ext 18 .empty))
  let _ ← IO.ofExcept (← sendTicket (unknown ++ ext 42 (u32 123)))
  for extra in [unknown, ext 5 .empty, ext 18 .empty, ext 34 .empty, ext 52 .empty] do
    expectClientAlert "unsolicited CertificateEntry extension" 110
      (← sendCert (entry ++ v16 extra))
  expectClientAlert "unsolicited extension on intermediate" 110
    (← sendCert (entry ++ v16 .empty ++ entry ++ v16 unknown))
  expectClientAlert "duplicate CertificateEntry extension" 50
    (← sendCert (entry ++ v16 (unknown ++ unknown)))
  let chain ← IO.ofExcept (Handshake.encodeCertificate (Array.replicate 16 certDer))
  let ok ← IO.ofExcept (Client.feed waiting.state (← protectedHandshake waiting.state chain.encoded))
  check "16 certificate entries must be accepted" (ok.state.peerCertificates.size == 16)
  -- Deliberately invalid DER tests that the count limit runs first.
  let bad ← IO.ofExcept (Handshake.encodeCertificate (Array.replicate 17 (ByteArray.mk #[0])))
  let .error (.handshakeCodec "too many certificate entries") :=
      Client.feed waiting.state (← protectedHandshake waiting.state bad.encoded)
    | throw (IO.userError "17 entries reached DER decoding")

private def testRequestedExtensions (config : Server.Config) : IO Unit := do
  let client ← IO.ofExcept (Client.start {
    clientRandom := repeated 32 0x28, x25519Private := repeated 32 0x29})
  let flight ← unwrapServer "request-only flight"
    (Server.feed (Server.start {config with requestClientCertificate := true}) client.wireBytes)
  let some keys := flight.state.readKeys? | throw (IO.userError "missing client handshake keys")
  let entry ← IO.ofExcept (Handshake.encodeVector24 config.certificateChain[0]!)
  for (kind, alert) in [(51, 47), (13, 47), (34, 110), (52, 110), (0x7a7a, 110)] do
    let withExtension := entry ++ v16 (ext kind .empty)
    for entries in [withExtension, entry ++ v16 .empty ++ withExtension] do
      let list ← IO.ofExcept (Handshake.encodeVector24 entries)
      let msg ← IO.ofExcept (Handshake.frame Handshake.certificateType (v8 .empty ++ list))
      let (_, wire) ← unwrapRecord "client Certificate" (Record.«seal» keys .handshake msg.encoded)
      expectServerAlert s!"request-only client CertificateEntry extension {kind}" alert
        (Server.feed flight.state wire)
      let compat ← unwrapServer "Go request-only extension"
        (Server.feed {flight.state with compatProfile := .go124} wire)
      check "Go request-only certificate was discarded" compat.state.pendingPeerIdentity.isSome

private def testOidFilters (serverPem : String) : IO Unit := do
  let pem ← IO.FS.readFile (← resolveFixture "Test/Fixtures/Identity/client.pem")
  let key ← IO.FS.readBinFile (← resolveFixture "Test/Fixtures/Identity/client-key.der")
  let chain ← IO.ofExcept (TLS13.X509.PEM.decodeCertificates pem)
  let leaf ← IO.ofExcept (TLS13.X509.Certificate.decode chain[0]!)
  let now := leaf.tbsCertificate.validity.notBefore.unixSeconds + 1
  let identity ← IO.ofExcept (Identity.create chain (key.extract 16 48) .clientAuth now true)
  let trustStore ← IO.ofExcept (TLS13.X509.Chain.TrustStore.decodePEM serverPem)
  let client ← IO.ofExcept (Client.start {
    clientRandom := repeated 32 0x31, x25519Private := repeated 32 0x32,
    identity := some identity, peerAuth := some {trustStore, now, hostname := "localhost"}})
  let sh ← IO.ofExcept (Handshake.encodeServerHello (repeated 32 0x33) .empty
    .x25519 (HaclStar.X25519.base (repeated 32 0x34)))
  let ee ← IO.ofExcept (Handshake.encodeEncryptedExtensions none)
  let accepted ← IO.ofExcept (Client.feed client.state
    (← unwrapRecord "OID ServerHello" (Record.encodePlaintext .handshake sh.encoded)))
  let waiting ← IO.ofExcept (Client.feed accepted.state (← protectedHandshake accepted.state ee.encoded))
  let request := fun filters => Handshake.frame Handshake.certificateRequestType
    (v8 .empty ++ v16 (ext 13 (v16 (u16 Handshake.ed25519)) ++ ext 48 (v16 filters)))
  let filterOid := fun id values =>
    v8 (ByteArray.mk #[6, 3, 0x55, 0x1d, id]) ++ v16 values
  let purpose := fun id => ByteArray.mk #[6, 8, 0x2b, 6, 1, 5, 5, 7, 3, id]
  let eku := fun purposes => filterOid 37 (ByteArray.mk #[0x30, purposes.size.toUInt8] ++ purposes)
  let clientAuth := eku (purpose 2)
  let digitalSig := filterOid 15 (ByteArray.mk #[3, 2, 7, 0x80])
  let encipherment := filterOid 15 (ByteArray.mk #[3, 2, 5, 0x20])
  let unknown := filterOid 0x7f (ByteArray.mk #[0xff])
  for (filters, wanted) in [
      (ByteArray.empty, true), (unknown, true), (filterOid 37 .empty, true),
      (clientAuth, true), (clientAuth ++ digitalSig ++ unknown, true),
      (eku (purpose 1), false), (eku (purpose 2 ++ purpose 1), false),
      (clientAuth ++ encipherment, false)] do
    let msg ← IO.ofExcept (request filters)
    let checked ← IO.ofExcept (Client.feed waiting.state (← protectedHandshake waiting.state msg.encoded))
    check "wrong client credential selection for oid_filters"
      (checked.state.certificateRequested && checked.state.clientCredential?.isSome == wanted)
  let anyPurpose := eku (ByteArray.mk #[6, 4, 0x55, 0x1d, 37, 0])
  for filters in [clientAuth ++ clientAuth, unknown ++ unknown, anyPurpose,
      filterOid 37 (purpose 2), v8 .empty ++ v16 .empty, clientAuth.push 0] do
    let msg ← IO.ofExcept (request filters)
    expectClientAlert "malformed oid_filters" 50
      (Client.feed waiting.state (← protectedHandshake waiting.state msg.encoded))

set_option maxRecDepth 2048 in
def main : IO Unit := do
  let certificatePem ← IO.FS.readFile (← resolveFixture "Test/Fixtures/Tls/server_cert.pem")
  let certificates ← unwrap "decode server certificate fixture"
    (TLS13.X509.PEM.decodeCertificates certificatePem)
  let certificateDer ← match certificates[0]? with
    | some der => pure der
    | none => throw (IO.userError "server certificate fixture was empty")
  let richMessage ← unwrap "frame rich ClientHello" (makeClientHello (some richExtensions))
  let hello ← unwrap "parse rich ClientHello" (Handshake.parseClientHello richMessage)
  check "rich ClientHello did not offer TLS 1.3" hello.offersTls13
  check "supported versions lost unknown/GREASE values"
    (hello.supportedVersionIds == #[0x7a7a, Handshake.tls13Version, 0x0303])
  check "cipher suites lost unknown/GREASE values"
    (hello.cipherSuites == #[0x0a0a, 0x1301, Handshake.tlsChaCha20Poly1305Sha256])
  check "raw supported-group IDs were not retained"
    (hello.supportedGroupIds ==
      #[x25519Mlkem768Group, 0x2a2a,
        Handshake.secp256r1Group, Handshake.x25519Group])
  check "known supported groups were not filtered in wire order"
    (hello.supportedGroups == #[.x25519mlkem768, .secp256r1, .x25519])
  check "unknown key share was not ignored"
    (hello.keyShares.map (·.group) == #[.x25519mlkem768, .secp256r1, .x25519])
  check "raw key-share group IDs were not retained"
    (hello.keyShareGroupIds ==
      #[x25519Mlkem768Group, 0x2a2a,
        Handshake.secp256r1Group, Handshake.x25519Group])
  check "hybrid key share was not retained"
    (hello.keyShares[0]!.keyExchange.size == 1216)
  check "variable-sized P-256 key share was not retained"
    (hello.keyShares[1]!.keyExchange.size == 65)
  check "X25519 key share was not retained"
    (hello.keyShares[2]!.keyExchange.size == 32)
  check "signature scheme list changed"
    (hello.signatureAlgorithms ==
      #[0x3a3a, Handshake.ed25519, Handshake.ecdsaSecp256r1Sha256])
  check "SNI did not parse" (hello.serverName == some "interop.example")
  check "opaque ALPN bytes were lost" (hello.alpnProtocolBytes ==
    #[ByteArray.mk #[0xff, 0xfe], "h2".toUTF8, "http/1.1".toUTF8])
  check "ALPN list changed" (hello.alpnProtocols == #["h2", "http/1.1"])
  check "exact ClientHello transcript bytes were not retained"
    (hello.encoded == richMessage.encoded)

  -- The server must apply policy to this mainstream-shaped offer rather than
  -- assuming its own encoder's ordering. AES and GREASE precede ChaCha in the
  -- client's list, and P-256 precedes X25519 in supported_groups, but the
  -- software-only server prefers ChaCha and its first mutual group.
  let richWire ← unwrapRecord "frame rich ClientHello record"
    (Record.encodePlaintext .handshake richMessage.encoded)
  let richServerConfig : Server.Config := {
    serverRandom := repeated 32 0x71
    x25519Private := repeated 32 0x72
    certificateChain := #[certificateDer]
    signingKey := .ed25519 (repeated 32 0x73)
    alpnProtocols := ["http/1.1", "h2"]
  }
  testRetryCodecs
  testRetryCookies richServerConfig
  testLargeExtensionBlock
  testProfiles richServerConfig
  testClientExtensions certificateDer
  testRequestedExtensions richServerConfig
  testOidFilters certificatePem

  -- Reassemble one PQ-sized ClientHello across three handshake records and
  -- three unrelated TCP delivery boundaries. The first TCP chunk even ends
  -- inside the first record header; the second ends inside record two.
  check "PQ-rich ClientHello was not large enough to exercise fragmentation"
    (richMessage.encoded.size > 1400)
  let firstFragment := richMessage.encoded.extract 0 311
  let secondFragment := richMessage.encoded.extract 311 977
  let thirdFragment := richMessage.encoded.extract 977 richMessage.encoded.size
  let firstRecord0 ← unwrapRecord "frame first fragmented ClientHello record"
    (Record.encodePlaintext .handshake firstFragment)
  let firstRecord := (firstRecord0.set! 1 0x03).set! 2 0x01
  let secondRecord ← unwrapRecord "frame second fragmented ClientHello record"
    (Record.encodePlaintext .handshake secondFragment)
  let thirdRecord ← unwrapRecord "frame third fragmented ClientHello record"
    (Record.encodePlaintext .handshake thirdFragment)
  let fragmentedWire := firstRecord ++ secondRecord ++ thirdRecord
  let tcpCut1 := 3
  let tcpCut2 := firstRecord.size + 197
  let partialHeader ← unwrapServer "buffer incomplete TLS record header"
    (Server.feed (Server.start richServerConfig)
      (fragmentedWire.extract 0 tcpCut1))
  check "incomplete record header produced output" partialHeader.wireBytes.isEmpty
  check "incomplete record header advanced handshake phase"
    (partialHeader.state.phase == .waitingClientHello)
  let partialSecondRecord ← unwrapServer "buffer fragmented handshake records"
    (Server.feed partialHeader.state
      (fragmentedWire.extract tcpCut1 tcpCut2))
  check "incomplete multi-record ClientHello produced output"
    partialSecondRecord.wireBytes.isEmpty
  check "incomplete multi-record ClientHello advanced handshake phase"
    (partialSecondRecord.state.phase == .waitingClientHello)
  let fragmentedFlight ← unwrapServer "complete fragmented ClientHello"
    (Server.feed partialSecondRecord.state
      (fragmentedWire.extract tcpCut2 fragmentedWire.size))
  check "fragmented ClientHello did not complete the server flight"
    (fragmentedFlight.state.phase == .waitingClientFinished)
  check "PQ-hybrid offer prevented classical X25519 selection"
    (fragmentedFlight.state.groupSelected == some .x25519)

  let prematureCcs ← unwrapRecord "frame premature compatibility CCS"
    (Record.encodePlaintext .changeCipherSpec (ByteArray.empty.push 1))
  expectUnexpectedRecord "server accepted CCS before a complete first ClientHello"
    (Server.feed (Server.start richServerConfig) prematureCcs)
  testRequiredExtensionAndEmptyRecordFailures richServerConfig

  let richFlight ← unwrapServer "server accepts rich ClientHello"
    (Server.feed (Server.start richServerConfig) richWire)
  check "server did not advance after rich ClientHello"
    (richFlight.state.phase == .waitingClientFinished)
  check "server did not select supported ChaCha suite"
    (richFlight.state.cipherSuiteSelected ==
      some Handshake.tlsChaCha20Poly1305Sha256)
  check "server did not select its preferred mutual X25519 group"
    (richFlight.state.groupSelected == some .x25519)
  check "server did not retain rich ClientHello SNI"
    (richFlight.state.peerServerName == some "interop.example")
  check "server did not apply server-preference ALPN"
    (richFlight.state.alpnSelected == some "http/1.1")
  let (_, richRecords) ← unwrapRecord "decode rich server flight"
    (({} : Record.Decoder).feed richFlight.wireBytes)
  check "rich server flight should be ServerHello, CCS, ciphertext"
    (richRecords.map (·.contentType) ==
      #[.handshake, .changeCipherSpec, .applicationData])
  let selectedMessage ← unwrap "decode selected ServerHello"
    (Handshake.decode richRecords[0]!.fragment)
  let selectedHello ← unwrap "parse selected ServerHello"
    (Handshake.parseServerHello selectedMessage)
  check "selected ServerHello did not echo variable session ID"
    (selectedHello.legacySessionIdEcho == hello.legacySessionId)
  check "selected ServerHello used the wrong suite"
    (selectedHello.cipherSuite == Handshake.tlsChaCha20Poly1305Sha256)
  check "selected ServerHello used the wrong group"
    (selectedHello.selectedGroup == .x25519)

  -- AES-GCM is supported; AES-CCM (0x1304) remains outside the supported set.
  let noCipherMessage ← unwrap "frame no-overlap ClientHello"
    (makeClientHello (some richExtensions)
      (cipherSuites := u16 0x0a0a ++ u16 0x1304))
  let noCipherWire ← unwrapRecord "frame no-overlap ClientHello record"
    (Record.encodePlaintext .handshake noCipherMessage.encoded)
  expectNoCipher "server must report no cipher overlap"
    (Server.feed (Server.start richServerConfig) noCipherWire)
  check "no-cipher alert is not handshake_failure"
    (Server.Error.fatalAlertDescription? .noSupportedCipherSuite == some 40)

  -- RFC 8446 explicitly permits the initial ClientHello record to use the
  -- TLS 1.0 legacy record version. OpenSSL uses this compatibility form.
  let legacyRecordWire := (richWire.set! 1 0x03).set! 2 0x01
  let legacyRecordFlight ← unwrapServer "server accepts 0x0301 ClientHello record"
    (Server.feed (Server.start richServerConfig) legacyRecordWire)
  check "0x0301 ClientHello record did not negotiate"
    (legacyRecordFlight.state.phase == .waitingClientFinished)
  let ignoredVersionWire := (richWire.set! 1 0x7a).set! 2 0x7a
  let ignoredVersionFlight ← unwrapServer "server ignores TLSPlaintext legacy version"
    (Server.feed (Server.start richServerConfig) ignoredVersionWire)
  check "nonstandard TLSPlaintext legacy version affected negotiation"
    (ignoredVersionFlight.state.phase == .waitingClientFinished)

  -- An empty KeyShareClientHello vector is explicitly allowed to request HRR.
  let emptyShares :=
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version)) ++
    ext Handshake.supportedGroupsExtension (v16 (u16 Handshake.x25519Group)) ++
    ext Handshake.keyShareExtension (v16 ByteArray.empty) ++
    ext Handshake.signatureAlgorithmsExtension
      (v16 (u16 Handshake.ed25519))
  let emptyShareMessage ← unwrap "frame empty key_share"
    (makeClientHello (some emptyShares))
  let emptyShareHello ← unwrap "parse empty key_share"
    (Handshake.parseClientHello emptyShareMessage)
  check "empty key_share was not accepted"
    (emptyShareHello.hasKeyShareExtension && emptyShareHello.keyShares.isEmpty)
  check "supported group was lost with empty key_share"
    (emptyShareHello.supportedGroups == #[.x25519])

  -- An empty first-flight key_share for a mutually supported group drives the
  -- real server machine through HRR. The transcript must replace CH1 with the
  -- synthetic message_hash before appending HRR and CH2.
  let emptyShareWire ← unwrapRecord "frame HRR ClientHello record"
    (Record.encodePlaintext .handshake emptyShareMessage.encoded)
  let retryFlight ← unwrapServer "server emits HRR"
    (Server.feed (Server.start richServerConfig) emptyShareWire)
  check "server did not wait for a second ClientHello"
    (retryFlight.state.phase == .waitingSecondClientHello)
  check "server did not request X25519"
    (retryFlight.state.retryGroup? == some .x25519)
  let (_, retryRecords) ← unwrapRecord "decode HRR flight"
    (({} : Record.Decoder).feed retryFlight.wireBytes)
  check "HRR compatibility flight should be HRR followed by CCS"
    (retryRecords.map (·.contentType) == #[.handshake, .changeCipherSpec])
  let retryMessage ← unwrap "decode emitted HRR"
    (Handshake.decode retryRecords[0]!.fragment)
  check "server's retry was not recognized as HRR"
    (Handshake.isHelloRetryRequest retryMessage)
  let parsedRetry ← unwrap "parse emitted HRR"
    (Handshake.parseHelloRetryRequest retryMessage)
  check "server's HRR requested the wrong group"
    (parsedRetry.selectedGroup == some .x25519 && parsedRetry.cookie.isNone)
  check "server's HRR did not echo session ID"
    (parsedRetry.legacySessionIdEcho == emptyShareHello.legacySessionId)

  let (syntheticHash, transcriptTail) ← unwrap "decode synthetic message_hash"
    (Handshake.decodeOne retryFlight.state.transcript)
  check "synthetic transcript message has the wrong type"
    (syntheticHash.msgType == Handshake.messageHashType)
  check "synthetic transcript did not hash exact CH1 bytes"
    (syntheticHash.body == HaclStar.sha256 emptyShareMessage.encoded)
  check "HRR was not appended to the synthetic transcript"
    (transcriptTail == retryMessage.encoded)

  let secondShares :=
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version)) ++
    ext Handshake.supportedGroupsExtension (v16 (u16 Handshake.x25519Group)) ++
    ext Handshake.keyShareExtension
      (v16 (keyShare Handshake.x25519Group (repeated 32 0x61))) ++
    ext Handshake.signatureAlgorithmsExtension
      (v16 (u16 Handshake.ed25519))
  let secondMessage ← unwrap "frame second ClientHello"
    (makeClientHello (some secondShares))
  -- CH2 is the original ClientHello with only the RFC-permitted retry
  -- differences. A changed random must be rejected before key derivation.
  let changedSecond ← unwrap "decode changed second ClientHello"
    (Handshake.decode (secondMessage.encoded.set! 6 0x43))
  let changedSecondWire ← unwrapRecord "frame changed second ClientHello"
    (Record.encodePlaintext .handshake changedSecond.encoded)
  expectInvalidRetry "server accepted changed CH2 random"
    (Server.feed retryFlight.state changedSecondWire)
  let secondWire ← unwrapRecord "frame second ClientHello record"
    (Record.encodePlaintext .handshake secondMessage.encoded)
  let partialSecondWire ← unwrapRecord "frame second ClientHello prefix"
    (Record.encodePlaintext .handshake
      (secondMessage.encoded.extract 0 11))
  let partialSecond ← unwrapServer "buffer second ClientHello prefix"
    (Server.feed retryFlight.state partialSecondWire)
  match Server.feed partialSecond.state prematureCcs with
  | .error .interleavedHandshake => pure ()
  | .error error =>
      throw (IO.userError s!"server accepted CCS inside fragmented CH2: {error}")
  | .ok _ =>
      throw (IO.userError "server accepted CCS inside fragmented CH2")
  let retryCompleted ← unwrapServer "server accepts requested retry share"
    (Server.feed retryFlight.state secondWire)
  check "server did not complete its flight after CH2"
    (retryCompleted.state.phase == .waitingClientFinished)
  check "server changed the group selected by HRR"
    (retryCompleted.state.groupSelected == some .x25519)

  -- Syntax admission precedes ticket selection even without a ticket provider.
  -- Only the Go profile can fall back when PSK modes are absent.
  let pskModes :=
    ext Handshake.pskKeyExchangeModesExtension
      (v8 (ByteArray.empty.push 1))
  let pskBase :=
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version)) ++
    ext Handshake.supportedGroupsExtension (v16 (u16 Handshake.x25519Group)) ++
    ext Handshake.keyShareExtension (v16 ByteArray.empty) ++
    ext Handshake.signatureAlgorithmsExtension (v16 (u16 Handshake.ed25519))
  let pskWithoutModes ← unwrap "frame PSK without modes"
    (makeClientHello (some (pskBase ++ pskExtension "ticket-a" 7 0x11)))
  let parsedWithoutModes ← unwrap "parse PSK without modes"
    (Handshake.parseClientHello pskWithoutModes)
  let offerWithoutModes ← unwrap "retain PSK offer without modes"
    (SessionTicket.parseOffer parsedWithoutModes)
  check "PSK without modes lost its identity, age, or binder"
    (offerWithoutModes.identities ==
      #[{label := "ticket-a".toUTF8, obfuscatedAge := 7}] &&
      offerWithoutModes.binders == #[repeated 32 0x11] &&
      offerWithoutModes.modes.isEmpty && !offerWithoutModes.dhe)
  let pskWithoutModesWire ← unwrapRecord "frame PSK without modes record"
    (Record.encodePlaintext .handshake pskWithoutModes.encoded)
  expectMissingExtension "missing PSK modes" Handshake.pskKeyExchangeModesExtension
    (Server.feed (Server.start richServerConfig) pskWithoutModesWire)
  let pskWithoutModesRetry ← unwrapServer "Go retry PSK without modes"
    (Server.feed (Server.start {richServerConfig with compatProfile := .go124}) pskWithoutModesWire)
  checkRetryFlight "PSK without modes" pskWithoutModes pskWithoutModesRetry
  let pskNotFinal ← unwrap "frame non-final PSK"
    (makeClientHello (some
      (pskBase ++ pskModes ++ pskExtension "ticket-a" 7 0x11 ++
        ext Handshake.paddingExtension ByteArray.empty)))
  expectError "pre_shared_key was not final"
    (Handshake.parseClientHello pskNotFinal)

  let pskFirst ← unwrap "frame PSK retry ClientHello"
    (makeClientHello (some
      (pskBase ++ pskModes ++ pskExtension "ticket-a" 7 0x11)))
  let pskFirstWire ← unwrapRecord "frame PSK retry ClientHello record"
    (Record.encodePlaintext .handshake pskFirst.encoded)
  let pskRetry ← unwrapServer "server emits HRR for PSK ClientHello"
    (Server.feed (Server.start richServerConfig) pskFirstWire)
  let pskSecondExtensions :=
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version)) ++
    ext Handshake.supportedGroupsExtension (v16 (u16 Handshake.x25519Group)) ++
    ext Handshake.keyShareExtension
      (v16 (keyShare Handshake.x25519Group (repeated 32 0x61))) ++
    ext Handshake.signatureAlgorithmsExtension (v16 (u16 Handshake.ed25519)) ++
    pskModes ++ pskExtension "ticket-b" 8 0x22
  let changedPskSecond ← unwrap "frame changed PSK identity in CH2"
    (makeClientHello (some pskSecondExtensions))
  let changedPskSecondWire ← unwrapRecord "frame changed PSK CH2 record"
    (Record.encodePlaintext .handshake changedPskSecond.encoded)
  let changedPskFlight ← unwrapServer "accept changed PSK identity in CH2"
    (Server.feed pskRetry.state changedPskSecondWire)
  check "changed PSK identity did not produce certificate fallback"
    (changedPskFlight.state.phase == .waitingClientFinished &&
      !changedPskFlight.state.resumed &&
      changedPskFlight.state.selectedIdentity.isNone &&
      changedPskFlight.state.groupSelected == some .x25519 &&
      !changedPskFlight.state.connected &&
      changedPskFlight.state.readKeys?.isSome &&
      changedPskFlight.state.clientApplicationKeys?.isSome &&
      changedPskFlight.state.expectedClientFinished?.isSome)
  let (changedPskDecoder, changedPskRecords) ← unwrapRecord
    "decode changed PSK certificate flight"
    (({} : Record.Decoder).feed changedPskFlight.wireBytes)
  check "changed PSK fallback had wrong records or repeated CCS"
    (changedPskDecoder.buffered.isEmpty &&
      changedPskRecords.map (·.contentType) == #[.handshake, .applicationData])
  let changedPskServerMessage ← unwrap "decode changed PSK ServerHello"
    (Handshake.decode changedPskRecords[0]!.fragment)
  let changedPskServerHello ← unwrap "parse changed PSK ServerHello"
    (Handshake.parseServerHello changedPskServerMessage)
  check "changed PSK fallback changed negotiation or selected a PSK"
    (changedPskServerHello.selectedGroup == .x25519 &&
      changedPskServerHello.cipherSuite == Handshake.tlsChaCha20Poly1305Sha256 &&
      changedPskServerHello.legacySessionIdEcho == repeated 17 0xa5 &&
      !changedPskServerHello.extensions.any
        (fun extension => extension.extensionType == Handshake.preSharedKeyExtension))

  -- A pre-extension ClientHello remains structurally decodable but cannot
  -- negotiate TLS 1.3.
  let oldMessage ← unwrap "frame extensionless ClientHello" (makeClientHello none)
  let oldHello ← unwrap "parse extensionless ClientHello"
    (Handshake.parseClientHello oldMessage)
  check "extensionless ClientHello offered TLS 1.3" (!oldHello.offersTls13)

  -- RFC 8446 forbids duplicate extension types even when their bodies match.
  let duplicateVersion :=
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version)) ++
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version))
  let duplicateMessage ← unwrap "frame duplicate extension"
    (makeClientHello (some duplicateVersion))
  expectError "duplicate extension"
    (Handshake.parseClientHello duplicateMessage)

  -- Recognized extension bodies must be consumed exactly; this catches
  -- length-confusion while unknown extension bodies remain opaque.
  let trailingVersion :=
    ext Handshake.supportedVersionsExtension
      (v8 (u16 Handshake.tls13Version) ++ ByteArray.empty.push 0)
  let trailingMessage ← unwrap "frame trailing supported_versions"
    (makeClientHello (some trailingVersion))
  expectError "trailing supported_versions"
    (Handshake.parseClientHello trailingMessage)

  let duplicateShareEntries :=
    keyShare Handshake.x25519Group (repeated 32 0x11) ++
    keyShare Handshake.x25519Group (repeated 32 0x22)
  let duplicateShares :=
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version)) ++
    ext Handshake.supportedGroupsExtension (v16 (u16 Handshake.x25519Group)) ++
    ext Handshake.keyShareExtension (v16 duplicateShareEntries)
  let duplicateShareMessage ← unwrap "frame duplicate key share"
    (makeClientHello (some duplicateShares))
  let duplicates ← unwrap "duplicate key share accepted"
    (Handshake.parseClientHello duplicateShareMessage)
  check "duplicate shares preserve wire order"
    (duplicates.keyShares.map (·.keyExchange) == #[repeated 32 0x11, repeated 32 0x22])

  let outOfOrderShares :=
    keyShare Handshake.x25519Group (repeated 32 0x11) ++
    keyShare Handshake.secp256r1Group
      (ByteArray.empty.push 4 ++ repeated 64 0x22)
  let outOfOrder :=
    ext Handshake.supportedVersionsExtension (v8 (u16 Handshake.tls13Version)) ++
    ext Handshake.supportedGroupsExtension
      (v16 (u16 Handshake.secp256r1Group ++ u16 Handshake.x25519Group)) ++
    ext Handshake.keyShareExtension (v16 outOfOrderShares)
  let outOfOrderMessage ← unwrap "frame out-of-order key shares"
    (makeClientHello (some outOfOrder))
  let reordered ← unwrap "key shares outside supported_groups order accepted"
    (Handshake.parseClientHello outOfOrderMessage)
  check "out-of-order shares preserve wire order"
    (reordered.keyShareGroupIds == #[Handshake.x25519Group, Handshake.secp256r1Group])

  let badCompressionMessage ← unwrap "frame bad compression"
    (makeClientHello (some richExtensions) (ByteArray.mk #[0, 1]))
  expectError "multiple compression methods"
    (Handshake.parseClientHello badCompressionMessage)

  -- The shared ServerHello representation retains the chosen suite instead
  -- of imposing suite policy inside the wire codec.
  let serverHello ← unwrap "encode ServerHello"
    (Handshake.encodeServerHello (repeated 32 0x55) (repeated 32 0xa5)
      .x25519 (repeated 32 0x66) (cipherSuite := 0x1301))
  let parsedServerHello ← unwrap "parse ServerHello"
    (Handshake.parseServerHello serverHello)
  check "ServerHello cipher suite was not retained"
    (parsedServerHello.cipherSuite == 0x1301)
  check "ordinary ServerHello mistaken for HRR"
    (!Handshake.isHelloRetryRequest serverHello)

  let hrr ← unwrap "encode HelloRetryRequest"
    (Handshake.encodeHelloRetryRequest (repeated 32 0xa5) (some .secp256r1)
      (cipherSuite := Handshake.tlsChaCha20Poly1305Sha256))
  check "HRR discriminator failed" (Handshake.isHelloRetryRequest hrr)
  let parsedHrr ← unwrap "parse HelloRetryRequest"
    (Handshake.parseHelloRetryRequest hrr)
  check "HRR session ID was not retained"
    (parsedHrr.legacySessionIdEcho == repeated 32 0xa5)
  check "HRR cipher suite was not retained"
    (parsedHrr.cipherSuite == Handshake.tlsChaCha20Poly1305Sha256)
  check "HRR group was not retained" (parsedHrr.selectedGroup == some .secp256r1)
  check "message_hash handshake type is wrong" (Handshake.messageHashType == 254)
