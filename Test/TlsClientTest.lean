import Tls.Client
import Tls.Server
import HaclStar.Hex

open Tls

-- Keep comparisons generic to avoid importing private specialization IR in 4.35.
@[nospecialize] private def same [BEq α] (left right : α) : Bool := BEq.beq left right
local infix:50 (priority := high) " == " => same

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

@[nospecialize] private def result [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok out => pure out
  | .error error => throw (IO.userError (toString error))

private def config : Client.Config := {
  clientRandom := ⟨Array.replicate 32 0x11⟩
  x25519Private := ⟨Array.replicate 32 0x22⟩
}

private def header (ty : UInt8) (size : Nat) : ByteArray :=
  ⟨#[ty, (size / 65536).toUInt8, (size / 256).toUInt8, size.toUInt8]⟩

private def handshakeBudgets : IO Unit := do
  let cases : List (Client.Phase × UInt8 × Nat) := [
    (.waitingServerHello, Handshake.serverHelloType, 65536),
    (.waitingRetryServerHello, Handshake.serverHelloType, 65536),
    (.waitingEncryptedExtensions, Handshake.encryptedExtensionsType, 65536),
    (.waitingCertificate, Handshake.certificateRequestType, 65536),
    (.waitingCertificate, Handshake.certificateType, 1048576),
    (.waitingCertificateVerify, Handshake.certificateVerifyType, 65536),
    (.waitingServerFinished, Handshake.finishedType, 64),
    (.connected, Handshake.newSessionTicketType, 65536),
    (.connected, Handshake.keyUpdateType, 1)]
  for (phase, ty, limit) in cases do
    discard <| result (Client.checkHandshakeMessageBound phase (header ty limit))
    for size in [limit + 1, 0xffffff] do
      let .error (.handshakeTooLarge actual bound) :=
          Client.checkHandshakeMessageBound phase (header ty size)
        | throw (IO.userError s!"accepted oversized handshake {ty} of {size} bytes")
      check (actual == size && bound == limit) "incorrect client handshake limit"
  let started ← result (Client.start config)
  check (started.wireBytes.extract 0 3 == ByteArray.mk #[22,3,1]) "CH1 record version"
  -- Split an almost 16 MiB announcement across two plaintext records.
  let split ← result (Client.feed started.state
    (← result (Record.encodePlaintext .handshake ⟨#[2,255,255]⟩)))
  let .error failure := Client.feedWithFailure split.state
      (← result (Record.encodePlaintext .handshake ⟨#[255]⟩))
    | throw (IO.userError "retained a 24-bit ServerHello announcement")
  let .handshakeTooLarge 16777215 65536 := failure.error
    | throw (IO.userError s!"wrong ServerHello size error {failure.error}")
  check (failure.state.handshakeBuffered.size == 3) "retained rejected header"
  -- One authenticated record completes EE and starts the next message.
  let keys ← result (Record.deriveTrafficKeys ⟨Array.replicate 32 1⟩)
  let state := {started.state with phase := Client.Phase.waitingEncryptedExtensions, readKeys? := some keys}
  let ee ← result (Handshake.encodeEncryptedExtensions none)
  let (_, wire) ← result (Record.«seal» keys .handshake
    (ee.encoded ++ header Handshake.certificateType 1048577))
  let .error (.handshakeTooLarge 1048577 1048576) := Client.feed state wire
    | throw (IO.userError "coalesced Certificate bypassed the body budget")
  -- Invalid DER would give bad_certificate if it were reached before the count check.
  let chain ← result (Handshake.encodeCertificate (Array.replicate 17 (ByteArray.mk #[0xff])))
  let (_, wire) ← result (Record.«seal» keys .handshake (ee.encoded ++ chain.encoded))
  let .error (.handshakeCodec _) := Client.feed state wire
    | throw (IO.userError "17-entry chain reached DER decoding")

private def alertDescriptions : IO Unit := do
  let cases : List (Record.Error × UInt8) := [
    (.authenticationFailed, 20), (.ciphertextTooShort 16, 20),
    (.plaintextTooLong 16385, 22), (.ciphertextTooLong 16641, 22),
    (.innerPlaintextTooLong 16386, 22), (.unsupportedContentType 99, 10),
    (.missingInnerContentType, 10), (.invalidLegacyVersion 0x0301, 50),
    (.invalidTrafficSecretLength 0, 80), (.invalidKeyLength 0, 80),
    (.invalidIvLength 0, 80), (.sequenceExhausted, 80), (.aeadOutputLengthMismatch 17 0, 80)]
  for (error, description) in cases do
    let client := Client.Error.fatalAlertDescription? (.recordLayer error)
    check (client == some description) s!"wrong client alert for {error}"
    check (client == Server.Error.fatalAlertDescription? (.recordLayer error))
      s!"server and client disagree on alert for {error}"
  check (Client.Error.invalidCompatibilityChangeCipherSpec.fatalAlertDescription? == some 10 &&
    (Client.Error.invalidAlertLevel 3).fatalAlertDescription? == some 47 &&
    (Client.Error.peerAlert 2 20).fatalAlertDescription?.isNone) "incorrect client alert mapping"

private def plaintextAlert : IO Unit := do
  let started ← result (Client.start config)
  let bad ← result (Record.encodePlaintext .changeCipherSpec (ByteArray.mk #[0]))
  let .error failed := Client.feedWithFailure started.state bad
    | throw (IO.userError "invalid compatibility CCS accepted")
  check (failed.wireBytes.isEmpty && failed.error.fatalAlertDescription? == some 10)
    "first record failure emitted bytes or lost unexpected_message"
  let alert ← result (Client.sealFatalAlert
    { failed.state with exporterMasterSecret? := some "test".toUTF8 } 10)
  check (alert.wireBytes == ByteArray.mk #[21, 3, 3, 0, 2, 2, 10] &&
    alert.state.localClosed && alert.state.writeKeys?.isNone &&
    alert.state.exporterMasterSecret?.isNone) "incorrect plaintext fatal alert"
  let .error .connectionClosed := Client.sealFatalAlert alert.state 10
    | throw (IO.userError "second fatal alert permitted")
  check (!(Client.sealFatalAlert { started.state with phase := .waitingEncryptedExtensions } 10).isOk)
    "missing keys allowed a plaintext alert after ServerHello"

private def expectHelloAlert (state : Client.State) (label : String)
    (message : Except String Handshake.Message) (alert : UInt8) : IO Client.Error := do
  let wire ← result (Record.encodePlaintext .handshake (← result message).encoded)
  let .error failed := Client.feedWithFailure state wire
    | throw (IO.userError s!"accepted {label}")
  check (failed.error.fatalAlertDescription? == some alert && failed.wireBytes.isEmpty &&
    failed.state.readKeys?.isNone && failed.state.writeKeys?.isNone)
    s!"{label} expected alert {alert} before key installation, got {failed.error}"
  pure failed.error

private def expectIllegalHello (state : Client.State) (label : String)
    (message : Except String Handshake.Message) : IO Unit := do
  let error ← expectHelloAlert state label message 47
  let .illegalParameter _ := error
    | throw (IO.userError s!"{label} produced {error}")

private def retryFailures : IO Unit := do
  let cfg := {config with
    cipherSuites := #[.chacha20Poly1305Sha256, .aes128GcmSha256]
    p256Private := some ((ByteArray.mk (Array.replicate 31 0)).push 3)
    initialKeyShareGroups := some #[.x25519]}
  for bad in [#[Handshake.NamedGroup.secp384r1], #[.x25519, .x25519],
      #[.secp256r1, .x25519]] do
    check (!(Client.start {cfg with initialKeyShareGroups := some bad}).isOk)
      s!"invalid initial key_share offer {repr bad} accepted"
  let started ← result (Client.start cfg)
  let retry := @Handshake.encodeHelloRetryRequest
  let cookieBytes := "retry cookie".toUTF8
  let cookie := some cookieBytes
  let cookieExt := Handshake.clientCookieExtension cookieBytes
  expectIllegalHello started.state "already offered X25519 with a cookie"
    (retry .empty (some .x25519) 0x1303 cookie)
  expectIllegalHello started.state "unadvertised P-384"
    (retry .empty (some .secp384r1) 0x1303 none)
  expectIllegalHello {started.state with p256Private := none} "missing P-256 private key"
    (retry .empty (some .secp256r1) 0x1303 none)
  expectIllegalHello started.state "unoffered HRR cipher suite"
    (retry .empty (some .secp256r1) 0x1302 none)
  expectIllegalHello started.state "unknown HRR cipher suite"
    (retry .empty none 0xffff cookie)
  expectIllegalHello started.state "mismatched HRR session id"
    (retry (ByteArray.mk #[1]) none 0x1303 cookie)
  -- Send invalid fields that a conforming HRR encoder would refuse.
  let rawHello := fun (random version : ByteArray) (extra : List Handshake.Extension) => do
    let extensions ← Handshake.encodeVector16
      (Handshake.extensionsBytes (⟨Handshake.supportedVersionsExtension, version⟩ :: extra))
    Handshake.frame Handshake.serverHelloType (ByteArray.mk #[3, 3] ++
      random ++ ByteArray.mk #[0, 0x13, 3, 0] ++ extensions)
  let tls13 := ByteArray.mk #[3, 4]
  let rawRetry := rawHello Handshake.helloRetryRequestRandom tls13
  expectIllegalHello started.state "HRR with no change" (rawRetry [])
  expectIllegalHello started.state "unknown HRR group" (rawRetry [⟨51, ByteArray.mk #[0x7a, 0x7a]⟩])
  expectIllegalHello started.state "supported_groups in HRR"
    (rawRetry [cookieExt, ⟨Handshake.supportedGroupsExtension, .empty⟩])
  let .unsupportedExtension 0x7a7a ← expectHelloAlert started.state "unknown HRR extension"
      (rawRetry [cookieExt, ⟨0x7a7a, .empty⟩]) 110
    | throw (IO.userError "lost unsupported HRR extension type")
  discard <| expectHelloAlert started.state "zero-length HRR cookie"
    (rawRetry [⟨44, ByteArray.mk #[0, 0]⟩]) 50
  discard <| expectHelloAlert started.state "trailing HRR supported_versions bytes"
    (rawHello Handshake.helloRetryRequestRandom (tls13.push 0) [cookieExt]) 50
  let hrr ← result (retry .empty (some .secp256r1) 0x1303 none)
  discard <| expectHelloAlert started.state "HRR legacy_version 0x0301"
    (Handshake.frame Handshake.serverHelloType (hrr.body.set! 1 1)) 70
  let wire ← result (Record.encodePlaintext .handshake hrr.encoded)
  let retried ← result (Client.feed started.state wire)
  check (retried.state.phase == .waitingRetryServerHello &&
    retried.state.offeredKeyShareGroups == #[.secp256r1] &&
    retried.state.hrrCipherSuite? == some .chacha20Poly1305Sha256 &&
    retried.state.hrrSelectedGroup? == some .secp256r1 &&
    retried.wireBytes[0]? == some 22) "bad retry state or unsolicited client CCS"
  let random := ByteArray.mk (Array.replicate 32 0x77)
  let some p256 := HaclStar.P256.publicKey ((ByteArray.mk (Array.replicate 31 0)).push 4)
    | throw (IO.userError "invalid P-256 test scalar")
  expectIllegalHello retried.state "ServerHello switched to another offered SHA-256 suite"
    (Handshake.encodeServerHello random .empty .secp256r1 p256 0x1301)
  let x25519 := HaclStar.X25519.base random
  let sh ← result (Handshake.encodeServerHello random .empty .x25519 x25519 0x1303)
  discard <| expectHelloAlert started.state "ServerHello legacy_version 0x0301"
    (Handshake.frame Handshake.serverHelloType (sh.body.set! 1 1)) 70
  -- Two version bytes, random, empty session ID vector and cipher suite.
  expectIllegalHello started.state "ServerHello legacy_compression_method"
    (Handshake.frame Handshake.serverHelloType (sh.body.set! 37 1))
  expectIllegalHello retried.state "ServerHello switched back to CH1 group"
    (Handshake.encodeServerHello random .empty .x25519 x25519 0x1303)
  let cookieHrr ← result (retry .empty none 0x1303 cookie)
  let cookieWire ← result (Record.encodePlaintext .handshake cookieHrr.encoded)
  let echoed ← result (Client.feed started.state cookieWire)
  expectIllegalHello echoed.state "cookie-only retry selected an unsent group"
    (Handshake.encodeServerHello random .empty .secp256r1 p256 0x1303)
  expectIllegalHello echoed.state "cookie-only retry switched suite"
    (Handshake.encodeServerHello random .empty .x25519 x25519 0x1301)
  let key ← result (Handshake.encodeVector16 x25519)
  let share := fun group => Handshake.Extension.mk Handshake.keyShareExtension
    (Handshake.appendUInt16 .empty group ++ key)
  let xShare := share Handshake.x25519Group
  expectIllegalHello echoed.state "cookie in final ServerHello"
    (rawHello random tls13 [xShare, cookieExt])
  expectIllegalHello echoed.state "final ServerHello selected TLS 1.2"
    (rawHello random (ByteArray.mk #[3, 3]) [xShare])
  expectIllegalHello echoed.state "unknown final ServerHello group"
    (rawHello random tls13 [share 0x7a7a])
  for state in [started.state, echoed.state] do
    let .unexpectedHandshake phase kind ← expectHelloAlert state "plaintext EncryptedExtensions"
        (Handshake.encodeEncryptedExtensions none) 10
      | throw (IO.userError "wrong failure for unexpected plaintext handshake")
    check (phase == state.phase && kind == Handshake.encryptedExtensionsType)
      "wrong phase or handshake type for unexpected plaintext handshake"
  -- Use a valid final hello to install the server handshake traffic keys,
  -- then authenticate an EncryptedExtensions containing the same cookie.
  let valid ← result (rawHello random tls13 [xShare])
  let accepted ← result (Client.feed echoed.state
    (← result (Record.encodePlaintext .handshake valid.encoded)))
  let some keys := accepted.state.readKeys?
    | throw (IO.userError "missing server handshake keys after cookie retry")
  let ee ← result (Handshake.frame Handshake.encryptedExtensionsType
    (← result (Handshake.encodeVector16 (Handshake.extensionsBytes [cookieExt]))))
  let (_, protectedEE) ← result (Record.«seal» keys .handshake ee.encoded)
  let .error rejected := Client.feed accepted.state protectedEE
    | throw (IO.userError "accepted cookie in EncryptedExtensions")
  let .illegalParameter _ := rejected
    | throw (IO.userError s!"wrong failure for cookie in EncryptedExtensions: {rejected}")
  check (rejected.fatalAlertDescription? == some 47) "wrong alert for cookie in EncryptedExtensions"
  -- A new cookie is still a second retry. A read spanning both records must
  -- retain the first response so the caller can write CH2 before the alert.
  let .error failure := Client.feedWithFailure started.state (wire ++ cookieWire)
    | throw (IO.userError "accepted second HRR")
  let .unexpectedHandshake .waitingRetryServerHello kind := failure.error
    | throw (IO.userError s!"wrong second HRR failure {failure.error}")
  check (kind == Handshake.serverHelloType && failure.error.fatalAlertDescription? == some 10 &&
    failure.wireBytes == retried.wireBytes && failure.state.phase == .waitingRetryServerHello)
    "second HRR lost the committed CH2 or wrong alert"
  let alert ← result (Client.sealFatalAlert failure.state 10)
  check (alert.wireBytes == ByteArray.mk #[21, 3, 3, 0, 2, 2, 10] && alert.state.localClosed)
    "failed to seal a plaintext fatal alert after HRR"
  let .error (.peerAlert 2 10) := Client.feed retried.state alert.wireBytes
    | throw (IO.userError "ignored a plaintext fatal alert after HRR")
  -- When both arrive together, the caller must discard the pending CH2.
  let .error peer := Client.feedWithFailure started.state (wire ++ alert.wireBytes)
    | throw (IO.userError "ignored a fatal alert coalesced with HRR")
  let .peerAlert 2 10 := peer.error
    | throw (IO.userError s!"wrong coalesced HRR alert failure {peer.error}")
  check (peer.wireBytes == retried.wireBytes && peer.error.fatalAlertDescription?.isNone)
    "expected a pending CH2 and no reply to the peer alert"
  let badCcs ← result (Record.encodePlaintext .changeCipherSpec (ByteArray.mk #[0]))
  let .error .invalidCompatibilityChangeCipherSpec := Client.feed retried.state badCcs
    | throw (IO.userError "accepted an invalid compatibility CCS after HRR")

private def chunks (bytes : ByteArray) (size : Nat) : List ByteArray :=
  (List.range ((bytes.size + size - 1) / size)).map fun i =>
    bytes.extract (i * size) ((i + 1) * size)

private def fragmentedRetry : IO Unit := do
  let sessionId := ByteArray.mk #[0x01, 0x02]
  let started ← result (Client.start {config with
    initialKeyShareGroups := some #[], legacySessionId := sessionId})
  let retry ← result (Handshake.encodeHelloRetryRequest sessionId (some .x25519)
    0x1302 (some (ByteArray.mk #[0, 1, 2])))
  let ccs ← result (Record.encodePlaintext .changeCipherSpec (ByteArray.mk #[1]))
  let whole ← result (Record.encodePlaintext .handshake retry.encoded)
  let expected ← result (Client.feed started.state (whole ++ ccs))
  let (_, records) ← result (({} : Record.Decoder).feed expected.wireBytes)
  check (records.map (·.contentType) == #[.changeCipherSpec, .handshake] &&
    records[0]!.fragment == ByteArray.mk #[1]) "expected client CCS immediately before CH2"
  -- Split both the handshake into plaintext records and the transport stream
  -- into reads, crossing message and record headers at unrelated offsets.
  for (recordSize, readSize) in [(1, 7), (9, 1), (17, 13)] do
    let mut wire := ByteArray.empty
    for bytes in chunks retry.encoded recordSize do
      wire := wire ++ (← result (Record.encodePlaintext .handshake bytes))
    wire := wire ++ ccs
    let mut state := started.state
    let mut response := ByteArray.empty
    for bytes in chunks wire readSize do
      let step ← result (Client.feed state bytes)
      state := step.state
      response := response ++ step.wireBytes
    check (response == expected.wireBytes && state.transcript == expected.state.transcript &&
      state.phase == .waitingRetryServerHello && state.decoder.buffered.isEmpty &&
      state.handshakeBuffered.isEmpty) "fragmenting the retry changed its result"

private def authenticatedStart (policy : Client.PeerAuthPolicy) : IO Unit := do
  for (hostname, explicit, expected) in [
      ("localhost", none, some "localhost"), ("127.0.0.1", none, none), ("::1", none, none),
      ("example.com.", none, some "example.com"),
      ("localhost", some "Route-1.test.", some "Route-1.test"),
      ("localhost", some "xn--bcher-kva.example", some "xn--bcher-kva.example"),
      ("127.0.0.1", some "route.test", some "route.test"),
      ("localhost", some "route.test", some "route.test")] do
    let started ← result (Client.startAuthenticated
      { config with serverName := explicit, peerAuth := some { policy with hostname := "old.test" } }
      { policy with hostname })
    let some installed := started.state.peerAuth | throw (IO.userError "missing peer policy")
    check (installed.hostname == hostname && installed.now == policy.now &&
      installed.trustStore == policy.trustStore) "incorrect verification policy"
    let (_, records) ← result (({} : Record.Decoder).feed started.wireBytes)
    let some record := records[0]? | throw (IO.userError "missing ClientHello")
    let hello ← result (Handshake.parseClientHello (← result (Handshake.decode record.fragment)))
    check (hello.serverName == expected) s!"wrong SNI for {hostname}"
  let label := String.ofList (List.replicate 63 'a')
  let longest := String.intercalate "." [label, label, label, (label.dropEnd 2).toString]
  check (Client.start { config with serverName := some (longest ++ ".") }).isOk
    "valid 253-byte SNI rejected"
  for invalid in ["", ".", "127.0.0.1", "127.0.0.1.", "127.1", "::1", "[::1]",
      "bücher.example", "bad name", "a\x00b", "a..b", ".test", "test..", "a_b",
      "-bad.test", "bad-.test", "*.test", label ++ "a.test", longest ++ "a"] do
    let explicit := { config with serverName := some invalid }
    check (!(Client.start explicit).isOk && !(Client.startAuthenticated explicit policy).isOk)
      s!"invalid explicit SNI accepted: {repr invalid}"
  check (!(Client.startAuthenticated config { policy with hostname := "bücher.example" }).isOk)
    "invalid implicit SNI accepted"

private def malformedHeader : ByteArray := ⟨#[99, 3, 3, 0, 0]⟩

private def serverRecordAlerts (client : Client.State) (server : Server.State) : IO Unit := do
  let oversized := Record.maxCiphertextLength + 1
  let short := Record.aeadTagLength
  let badVersion := Record.RawRecord.mk .applicationData 0x0301 ⟨Array.replicate (short + 1) 0⟩
  let cases : List (ByteArray × Record.Error × UInt8) := [
    (Record.encodeHeader .applicationData 0x0303 oversized, .ciphertextTooLong oversized, 22),
    (Record.encodeHeader .applicationData 0x0303 short, .ciphertextTooShort short, 20),
    (malformedHeader, .unsupportedContentType 99, 10),
    (badVersion.encode, .invalidLegacyVersion 0x0301, 50)]
  for (wire, expected, description) in cases do
    let .error failed := Server.feedWithFailure server wire
      | throw (IO.userError s!"server accepted {expected}")
    let .recordLayer error := failed.error
      | throw (IO.userError s!"expected {expected}, got {failed.error}")
    check (error == expected) s!"expected {expected}, got {error}"
    let alert ← result (Server.sealFailureAlert failed.state failed.error)
    let .error (.peerAlert 2 actual) := Client.feed client alert.wireBytes
      | throw (IO.userError s!"client could not authenticate fatal alert for {error}")
    check (actual == description) s!"expected alert {description} for {error}, got {actual}"

/-- Compare a single read with a split just before the bad header. Let the
server authenticate all committed responses and then the encrypted alert. -/
private def framingFailure (label : String) (client : Client.State) (server : Server.State)
    (good : ByteArray) : IO Client.Output := do
  let split ← result (Client.feed client good)
  let .error later := Client.feedWithFailure split.state malformedHeader
    | throw (IO.userError s!"{label}: accepted separate malformed header")
  let .error together := Client.feedWithFailure client (good ++ malformedHeader)
    | throw (IO.userError s!"{label}: accepted coalesced malformed header")
  for failure in [later, together] do
    let .recordLayer (.unsupportedContentType 99) := failure.error
      | throw (IO.userError s!"{label}: wrong failure {failure.error}")
    check (failure.state.phase == split.state.phase &&
      failure.state.writeKeys? == split.state.writeKeys? &&
      failure.state.readKeys? == split.state.readKeys? &&
      failure.state.sendingKeyUpdates == split.state.sendingKeyUpdates)
      s!"{label}: lost committed state"
  check (later.wireBytes.isEmpty && together.wireBytes == split.wireBytes)
    s!"{label}: lost or duplicated response"
  let alert ← result (Client.sealFatalAlert together.state 10)
  check (alert.wireBytes[0]? == some 23) s!"{label}: plaintext fatal alert"
  let .error (.peerAlert 2 10) := Server.feed server (together.wireBytes ++ alert.wireBytes)
    | throw (IO.userError s!"{label}: server could not authenticate responses and alert")
  pure split

private def closeWithGarbage (client : Client.State) (server : Server.State) : IO Unit := do
  let close ← result (Server.closeNotify server)
  let split ← result (Client.feed client close.wireBytes)
  for garbage in [malformedHeader, malformedHeader.extract 0 4] do
    let later ← result (Client.feed split.state garbage)
    let together ← result (Client.feed client (close.wireBytes ++ garbage))
    check (later.state.peerClosed && together.state.peerClosed &&
      together.state.decoder == later.state.decoder &&
      together.state.readKeys? == later.state.readKeys? &&
      together.state.writeKeys? == later.state.writeKeys? &&
      together.plaintext.isEmpty && together.wireBytes.isEmpty)
      "close_notify failed to discard trailing bytes"

private def requiredServerAlpn (policy : Client.PeerAuthPolicy) (server : Server.Config)
    (identity : Identity) : IO Unit := do
  let required := { server with requireAlpn := true, alpnProtocols := ["h2"] }
  let client (offers : Array String) := result (Client.startAuthenticated
    { config with identity := some identity, alpnProtocols := offers } policy)
  for offers in [#[], #["http/1.1"]] do
    let hello ← client offers
    for cfg in [required, {required with alpnProtocols := []},
        {required with retryCookie := some ⟨#[1]⟩},
        {required with compatProfile := .go124}] do
      let .error failed := Server.feedWithFailure (Server.start cfg) hello.wireBytes
        | throw (IO.userError "required server ALPN allowed a missing or unmatched offer")
      check ((failed.error matches .noApplicationProtocol) &&
        failed.error.fatalAlertDescription? == some 120 && failed.wireBytes.isEmpty &&
        failed.state.writeKeys?.isNone && failed.state.transcript.isEmpty)
        "ALPN failure emitted a server flight or installed keys"
      let alert ← result (Server.sealFailureAlert failed.state failed.error)
      let .error (.peerAlert 2 120) := Client.feed hello.state alert.wireBytes
        | throw (IO.userError "missing plaintext no_application_protocol alert")
  let hello ← client #["h2"]
  let flight ← result (Server.feed (Server.start required) hello.wireBytes)
  let response ← result (Client.feed hello.state flight.wireBytes)
  let done ← result (Server.feed flight.state response.wireBytes)
  check (done.state.clientCertificateVerified && done.state.alpnSelected == some "h2")
    "matched ALPN did not complete authenticated mTLS"

private def requiredAlpn (policy : Client.PeerAuthPolicy) (server : Server.Config) : IO Unit := do
  let .error (.illegalParameter "requireAlpn requires at least one offered ALPN protocol") :=
      Client.start { config with requireAlpn := true }
    | throw (IO.userError "allowed required ALPN without an offer")
  let identity ← result (Identity.createWithKey server.certificateChain server.signingKey
    .clientAuth policy.now)
  let cfg := { config with identity := some identity, alpnProtocols := #["postgresql"] }
  let started ← result (Client.startAuthenticated { cfg with requireAlpn := true } policy)
  let server := { server with clientAuth := some {
    trustStore := policy.trustStore, now := policy.now, requireExplicitPurpose := false } }
  requiredServerAlpn policy server identity
  let server := Server.start server
  let flight ← result (Server.feed server started.wireBytes)
  let .error failure := Client.feedWithFailure started.state flight.wireBytes
    | throw (IO.userError "accepted mTLS without required ALPN")
  let .noApplicationProtocol := failure.error
    | throw (IO.userError s!"wrong missing ALPN failure {failure.error}")
  check (failure.error.fatalAlertDescription? == some 120 && failure.wireBytes.isEmpty)
    "wrong missing ALPN alert or disclosed client credentials"

  -- With ALPN optional, the same flight really does solicit a signed client certificate.
  let optional ← result (Client.startAuthenticated cfg policy)
  let response ← result (Client.feed optional.state flight.wireBytes)
  let done ← result (Server.feed flight.state response.wireBytes)
  check done.state.clientCertificateVerified "expected optional ALPN to permit mTLS"

  -- The decision must already be final with only EncryptedExtensions available.
  let some (hello, _) ← result (Record.decodeStep flight.wireBytes)
    | throw (IO.userError "missing ServerHello record")
  let accepted ← result (Client.feed started.state hello.encode)
  let some keys := accepted.state.readKeys? | throw (IO.userError "missing server handshake keys")
  let absent ← result (Handshake.encodeEncryptedExtensions none)
  let (_, wire) ← result (Record.«seal» keys .handshake absent.encoded)
  let .error .noApplicationProtocol := Client.feed accepted.state wire
    | throw (IO.userError "missing ALPN was not rejected at EncryptedExtensions")
  let selected ← result (Handshake.encodeEncryptedExtensions (some "postgresql"))
  let (_, wire) ← result (Record.«seal» keys .handshake selected.encoded)
  let matched ← result (Client.feed accepted.state wire)
  check (matched.state.alpnSelected == some "postgresql") "lost required ALPN selection"

  let alpn := Handshake.Extension.mk Handshake.alpnExtension ⟨#[0, 2, 1, 0xff]⟩
  let ee ← result (Handshake.frame Handshake.encryptedExtensionsType
    (← result (Handshake.encodeVector16 (Handshake.extensionsBytes [alpn]))))
  let parsed ← result (Handshake.parseEncryptedExtensions ee)
  check ((← result (Handshake.selectedAlpnProtocolBytes parsed)) == some (ByteArray.mk #[0xff]) &&
    !(Handshake.selectedAlpnProtocol parsed).isOk) "incorrect opaque ALPN decoding"
  let (_, wire) ← result (Record.«seal» keys .handshake ee.encoded)
  let .error rejected := Client.feed accepted.state wire
    | throw (IO.userError "accepted unoffered opaque ALPN")
  let .illegalParameter _ := rejected
    | throw (IO.userError s!"wrong opaque ALPN failure {rejected}")
  check (rejected.fatalAlertDescription? == some 47) "wrong opaque ALPN alert"

private def committedRecords (policy : Client.PeerAuthPolicy) (certificate : TLS13.X509.Certificate) :
    IO Unit := do
  let started ← result (Client.startAuthenticated config policy)
  let server : Server.Config := {
    serverRandom := ⟨Array.replicate 32 0x33⟩
    x25519Private := ⟨Array.replicate 32 0x44⟩
    certificateChain := #[certificate.encoded]
    signingKey := .ed25519 (HaclStar.Hex.decode!
      "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be")
  }
  requiredAlpn policy server
  let flight ← result (Server.feed (Server.start server) started.wireBytes)
  let (_, records) ← result (({} : Record.Decoder).feed flight.wireBytes)
  check (records.map (·.contentType) == #[.handshake, .applicationData])
    "expected ServerHello followed by a single encrypted handshake record"
  -- Split the actual Certificate across two freshly protected records. The
  -- same ClientHello and ServerHello give the same handshake traffic keys.
  let hello ← result (Client.feed started.state records[0]!.encode)
  let some keys := hello.state.readKeys? | throw (IO.userError "missing handshake keys")
  let (_, protectedFlight) ← result (Record.«open» keys records[1]!)
  let (ee, rest) ← result (Handshake.decodeOne protectedFlight.fragment)
  let (cert, _) ← result (Handshake.decodeOne rest)
  check (cert.msgType == Handshake.certificateType) "expected Certificate after EncryptedExtensions"
  let cut := cert.encoded.size / 2
  let (keys, first) ← result (Record.«seal» keys .handshake (ee.encoded ++ rest.extract 0 cut))
  let (_, last) ← result (Record.«seal» keys .handshake (rest.extract cut rest.size))
  let reject (badPolicy : Client.PeerAuthPolicy) (split : Bool) : IO Client.Error := do
    let wrong ← result (Client.startAuthenticated { config with serverName := some policy.hostname }
      badPolicy)
    let (before, wire) ← if split then do
      let partialFlight ← result (Client.feed wrong.state (records[0]!.encode ++ first))
      check (partialFlight.state.phase == .waitingCertificate &&
        partialFlight.state.handshakeBuffer.size == cut && partialFlight.wireBytes.isEmpty)
        "partial Certificate was not retained"
      pure (partialFlight.state, last)
    else pure (wrong.state, flight.wireBytes)
    let .error failure := Client.feedWithFailure before wire
      | throw (IO.userError "wrong server identity accepted")
    check (failure.error.fatalAlertDescription? == some 42 && failure.wireBytes.isEmpty &&
      failure.state.peerCertificates.isEmpty) "incorrect certificate verification failure"
    pure failure.error
  for split in [false, true] do
    let .peerHostnameVerification .dnsSubjectAltNameMismatch ←
        reject { policy with hostname := "other.test" } split
      | throw (IO.userError "lost DNS SAN mismatch")
    let .peerChainVerification (.unknownIssuer serial) ←
        reject { policy with trustStore := { anchors := #[] } } split
      | throw (IO.userError "lost unknown issuer failure")
    check (serial == certificate.tbsCertificate.serialNumber) "wrong unknown issuer serial number"

  -- One transport read commits Finished and a reciprocal KeyUpdate, then
  -- fails authentication. The server must open both responses and the final
  -- alert in order, across the handshake and two application write epochs.
  let some keys := flight.state.writeKeys? | throw (IO.userError "missing server write keys")
  let update ← result (Handshake.encodeKeyUpdate .updateRequested)
  let (_, request) ← result (Record.«seal» keys .handshake update.encoded)
  let accepted ← framingFailure "ServerHello" started.state flight.state records[0]!.encode
  check (accepted.state.phase == .waitingEncryptedExtensions && accepted.state.writeKeys?.isSome &&
    accepted.wireBytes.isEmpty) "ServerHello did not install handshake keys"
  let finished ← framingFailure "Finished" started.state flight.state flight.wireBytes
  check (finished.state.connected && !finished.wireBytes.isEmpty) "missing client Finished"
  let connected ← result (Server.feed flight.state finished.wireBytes)
  serverRecordAlerts finished.state connected.state
  let updated ← framingFailure "KeyUpdate" finished.state connected.state request
  check (updated.state.sendingKeyUpdates == 1 && !updated.wireBytes.isEmpty)
    "missing reciprocal KeyUpdate"
  let both ← framingFailure "Finished and KeyUpdate" started.state flight.state
    (flight.wireBytes ++ request)
  check (both.wireBytes == finished.wireBytes ++ updated.wireBytes)
    "committed responses out of order"
  closeWithGarbage finished.state connected.state

  let corrupt ← result (Record.encodePlaintext .applicationData ⟨Array.replicate 17 0⟩)
  let .error failed := Client.feedWithFailure started.state
      (flight.wireBytes ++ request ++ corrupt ++ malformedHeader)
    | throw (IO.userError "corrupt record accepted")
  let .recordLayer .authenticationFailed := failed.error
    | throw (IO.userError s!"unexpected client failure {failed.error}")
  check (failed.state.connected && failed.state.sendingKeyUpdates == 1 &&
    !failed.wireBytes.isEmpty) "lost committed responses"
  let alert ← result (Client.sealFatalAlert failed.state 20)
  let .error (.peerAlert 2 20) := Server.feed flight.state (failed.wireBytes ++ alert.wireBytes)
    | throw (IO.userError "server could not authenticate committed responses followed by the alert")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected server certificate fixture")
  let store ← result (TLS13.X509.Chain.TrustStore.decodePEM (← IO.FS.readFile path))
  let some cert := store.anchors[0]? | throw (IO.userError "missing certificate")
  let policy : Client.PeerAuthPolicy := {
    hostname := "localhost", trustStore := store
    now := cert.tbsCertificate.validity.notBefore.unixSeconds + 1
  }
  handshakeBudgets
  alertDescriptions
  plaintextAlert
  retryFailures
  fragmentedRetry
  authenticatedStart policy
  committedRecords policy cert
