import Tls.Client
import Tls.Server

/-!
Pure end-to-end regression for the TLS 1.3 client and server machines. This
drives a complete authenticated handshake with no sockets, checks the
compatibility-CCS/server-flight shape, and exchanges protected application
data in both directions.
-/

open Tls

private def resolveFixture (path : String) : IO String := do
  if ← System.FilePath.pathExists path then pure path
  else pure ("../tls13-lean+/" ++ path)

private def expect (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError s!"{label}: assertion failed")

@[nospecialize] private def expectEq [BEq α] (label : String) (actual expected : α) : IO Unit :=
  expect label (actual == expected)

private def clientResult (result : Except Client.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"unexpected client TLS error: {error}")

private def serverResult (result : Except Server.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"unexpected server TLS error: {error}")

private def expectInterleaved (label : String) (result : Except Server.Error α) :
    IO Unit :=
  match result with
  | .error .interleavedHandshake => pure ()
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectClientInterleaved (label : String)
    (result : Except Client.Error α) : IO Unit :=
  match result with
  | .error .interleavedHandshake => pure ()
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectClientIllegalParameter (label : String)
    (result : Except Client.Error α) : IO Unit :=
  match result with
  | .error (.illegalParameter _) => pure ()
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectServerIllegalParameter (label : String)
    (result : Except Server.Error α) : IO Unit :=
  match result with
  | .error (.illegalParameter _) => pure ()
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectUnexpectedRecord (label : String)
    (result : Except Server.Error α) : IO Unit :=
  match result with
  | .error (.unexpectedRecord _ _) => pure ()
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectClientUnexpectedRecord (label : String)
    (result : Except Client.Error α) : IO Unit :=
  match result with
  | .error (.unexpectedRecord _ _) => pure ()
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectClientConnectionClosed (label : String)
    (result : Except Client.Error α) : IO Unit :=
  match result with
  | .error .connectionClosed => pure ()
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectServerConnectionClosed (label : String)
    (result : Except Server.Error α) : IO Unit :=
  match result with
  | .error .connectionClosed => pure ()
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectServerInvalidConfig (label expected : String)
    (result : Except Server.Error α) : IO Unit :=
  match result with
  | .error (.invalidConfig actual) => expectEq label actual expected
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectClientInvalidAlertLength (label : String) (length : Nat)
    (description : UInt8) (result : Except Client.Error α) : IO Unit :=
  match result with
  | .error (.invalidAlertLength actual) => do
      expectEq (label ++ " length") actual length
      expectEq (label ++ " fatal alert")
        (Client.Error.fatalAlertDescription? (.invalidAlertLength actual))
        (some description)
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def expectServerInvalidAlertLength (label : String) (length : Nat)
    (description : UInt8) (result : Except Server.Error α) : IO Unit :=
  match result with
  | .error (.invalidAlertLength actual) => do
      expectEq (label ++ " length") actual length
      expectEq (label ++ " fatal alert")
        (Server.Error.fatalAlertDescription? (.invalidAlertLength actual))
        (some description)
  | .error error => throw (IO.userError s!"{label}: wrong error: {error}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def recordResult (result : Except Record.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"unexpected TLS record error: {error}")

private def handshakeResult (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"unexpected TLS handshake error: {error}")

/-- Seal a KeyUpdate under the current sending epoch, then move the synthetic
peer to the next epoch exactly as a conforming sender does. -/
private def sealKeyUpdate (keys : Record.TrafficKeys)
    (request : Handshake.KeyUpdateRequest) :
    IO (Record.TrafficKeys × ByteArray) := do
  let message ← handshakeResult (Handshake.encodeKeyUpdate request)
  let (advanced, wire) ← recordResult
    (Record.«seal» keys .handshake message.encoded)
  let updated ← recordResult advanced.update
  pure (updated, wire)

private def x509Result (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"unexpected X.509 fixture error: {error}")

private def fill (count : Nat) (octet : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count octet)

private def hexNibble? (char : Char) : Option UInt8 :=
  if '0' ≤ char ∧ char ≤ '9' then
    some (UInt8.ofNat (char.toNat - '0'.toNat))
  else if 'a' ≤ char ∧ char ≤ 'f' then
    some (UInt8.ofNat (char.toNat - 'a'.toNat + 10))
  else if 'A' ≤ char ∧ char ≤ 'F' then
    some (UInt8.ofNat (char.toNat - 'A'.toNat + 10))
  else
    none

private def decodeHex : List Char → ByteArray → Option ByteArray
  | [], output => some output
  | [_], _ => none
  | high :: low :: rest, output =>
      match hexNibble? high, hexNibble? low with
      | some high, some low =>
          decodeHex rest (output.push (high * 16 + low))
      | _, _ => none

private def hex (encoded : String) : ByteArray :=
  match decodeHex encoded.toList ByteArray.empty with
  | some bytes => bytes
  | none => panic! "invalid embedded test hex"

private def retryMessage (label : String) (wire : ByteArray)
    (ccsBefore ccsAfter : Bool) : IO Handshake.Message := do
  let (decoder, records) ← recordResult (({} : Record.Decoder).feed wire)
  let fragments := records.filter (·.contentType == .handshake)
  expect s!"{label} framing" (decoder.buffered.isEmpty && !fragments.isEmpty)
  let ccs : Array Record.ContentType := #[.changeCipherSpec]
  expectEq s!"{label} record order" (records.map (·.contentType))
    ((if ccsBefore then ccs else #[]) ++ Array.replicate fragments.size .handshake ++
      (if ccsAfter then ccs else #[]))
  for record in records do
    if record.contentType == .changeCipherSpec then
      expectEq s!"{label} CCS" record.fragment (ByteArray.mk #[1])
  handshakeResult (Handshake.decode (fragments.foldl (fun acc r => acc ++ r.fragment) .empty))

private def retryAgreement (label : String) (client : Client.State)
    (flight : Server.State) (server : Server.State) : IO Unit := do
  -- Derive the server exporter independently from its deferred ticket master
  -- and exact transcript through Finished.
  let some ticket := flight.pendingRequestedTicket
    | throw (IO.userError s!"{label} missing server master secret")
  let hash := server.suite.hash
  let secret := TLS13.KeySchedule.deriveSecretFor hash ticket.master "exp master"
    (hash.digest flight.transcript)
  let context := ByteArray.mk #[0x7f, 0x00, 0xff]
  let expected ← IO.ofExcept (TLS13.KeySchedule.exporterFor hash secret "EXPORTER-hrr"
    (hash.digest .empty) (hash.digest context) 48)
  let actual ← clientResult (Client.exportKeyingMaterial client "EXPORTER-hrr" 48 context)
  expectEq s!"{label} exporter" actual expected
  let sent ← clientResult (Client.sealApplication client "retry request".toUTF8)
  let received ← serverResult (Server.feed server sent.wireBytes)
  expectEq s!"{label} request" received.plaintext "retry request".toUTF8
  let reply ← serverResult (Server.sealApplication received.state "retry reply".toUTF8)
  let opened ← clientResult (Client.feed sent.state reply.wireBytes)
  expectEq s!"{label} response" opened.plaintext "retry reply".toUTF8

private def retryHandshake (clientConfig : Client.Config) (serverConfig : Server.Config)
    (suite : CipherSuite) (request : Option Handshake.NamedGroup)
    (cookie : Option ByteArray) : IO Unit := do
  let label := s!"{repr suite} retry {repr request}, cookie size {(cookie.getD .empty).size}"
  let selected := request.getD .x25519
  let eager : Array Handshake.NamedGroup :=
    match request with
    | none => #[.x25519, .secp256r1]
    | some .x25519 => #[]
    | _ => #[.x25519]
  let first ← clientResult (Client.start {clientConfig with initialKeyShareGroups := some eager, requestTickets := false})
  let firstMsg ← retryMessage label first.wireBytes false false
  let ch1 ← handshakeResult (Handshake.parseClientHello firstMsg)
  expectEq s!"{label} CH1 shares" (ch1.keyShares.map (·.group)) eager
  expect s!"{label} CH1 offer" (ch1.cookie.isNone && ch1.supportedGroups.contains selected)
  let server := Server.start {serverConfig with
    cipherSuites := [suite], retryCookie := cookie
    requestClientCertificate := true, ticketConfig := some default}
  let retry ← match selected with
    | .secp256r1 | .secp384r1 | .secp521r1 => do
      -- The default classical policy prefers X25519. Exercise a peer that
      -- requests a NIST group via the same production HRR sender.
      let (state, wireBytes) ← serverResult
        (Server.sendHelloRetryRequest {server with suite} firstMsg ch1 selected)
      pure ({state, wireBytes} : Server.Output)
    | _ => serverResult (Server.feed server first.wireBytes)
  let hrrMsg ← retryMessage label retry.wireBytes false (!ch1.legacySessionId.isEmpty)
  let hrr ← handshakeResult (Handshake.parseHelloRetryRequest hrrMsg)
  expectEq s!"{label} requested group" hrr.selectedGroup request
  expectEq s!"{label} cookie" hrr.cookie cookie
  expectEq s!"{label} HRR cipher" hrr.cipherSuite suite.code
  let second ← clientResult (Client.feed first.state retry.wireBytes)
  let secondMsg ← retryMessage label second.wireBytes (!ch1.legacySessionId.isEmpty) false
  let ch2 ← handshakeResult (Handshake.parseClientHello secondMsg)
  let synthetic := ByteArray.mk #[254, 0, 0, suite.hash.length.toUInt8] ++
    suite.hash.digest ch1.encoded ++ hrr.encoded
  expectEq s!"{label} server transcript" retry.state.transcript synthetic
  expectEq s!"{label} client transcript" second.state.transcript (synthetic ++ ch2.encoded)
  expect s!"{label} retry state" (second.state.phase == .waitingRetryServerHello &&
    second.state.readKeys?.isNone && second.state.writeKeys?.isNone &&
    retry.state.phase == .waitingSecondClientHello && retry.state.readKeys?.isNone &&
    retry.state.writeKeys?.isNone)
  expectEq s!"{label} cookie echo" ch2.cookie cookie
  expectEq s!"{label} offered shares" second.state.offeredKeyShareGroups (ch2.keyShares.map (·.group))
  match request with
  | some group => expectEq s!"{label} CH2 sole share" ch2.keyShareGroupIds #[group.toUInt16]
  | none => expectEq s!"{label} preserved shares" ch2.keyShares ch1.keyShares
  let stable := fun (hello : Handshake.ClientHello) =>
    hello.extensions.filter fun e => e.extensionType != Handshake.cookieExtension &&
      (request.isNone || e.extensionType != Handshake.keyShareExtension)
  expectEq s!"{label} unchanged extensions" (stable ch2) (stable ch1)
  expectEq s!"{label} unchanged cipher offer" ch2.cipherSuites ch1.cipherSuites
  expect s!"{label} unchanged legacy fields"
    (ch2.legacyVersion == ch1.legacyVersion && ch2.random == ch1.random &&
      ch2.legacySessionId == ch1.legacySessionId)

  let flight ← serverResult (Server.feed retry.state second.wireBytes)
  expectEq s!"{label} negotiated group" flight.state.groupSelected (some selected)
  expectEq s!"{label} preserved SNI" flight.state.peerServerName (some "localhost")
  expect s!"{label} cleared server retry state" (flight.state.expectedCookie?.isNone &&
    flight.state.retryGroup?.isNone && flight.state.retryHello?.isNone)
  let finished ← clientResult (Client.feed second.state flight.wireBytes)
  for wire in [flight.wireBytes, finished.wireBytes] do
    let (_, records) ← recordResult (({} : Record.Decoder).feed wire)
    expect s!"{label} repeated compatibility CCS"
      (!(records.any (·.contentType == .changeCipherSpec)))
  let connected ← serverResult (Server.feed flight.state finished.wireBytes)
  let client := finished.state
  expect s!"{label} handshake" (client.connected && connected.state.connected &&
    client.suite == suite && connected.state.suite == suite)
  expectEq s!"{label} preserved ALPN" client.alpnSelected (some "h2")
  expect s!"{label} cleared client ephemerals" (client.x25519Private.isEmpty &&
    client.p256Private.isNone && client.p384Private.isNone && client.p521Private.isNone &&
    client.mlkemKeys.isNone)
  retryAgreement label client flight.state connected.state

/-- Exercise both sides of cookie admission using the actual fragmented CH2.
An impossible echo must fail before the server writes any retry bytes. -/
private def retryCookieBoundary (client : Client.Config) (server : Server.Config)
    (requested : Option Handshake.NamedGroup) (maximum : Nat) : IO Unit := do
  let label := s!"cookie limit {maximum}, requested {repr requested}"
  let first ← clientResult (Client.start client)
  let start := fun size => Server.start {server with retryCookie := some (fill size 0x73)}
  for size in [maximum + 1, 65420] do
    let .error failure := Server.feedWithFailure (start size) first.wireBytes
      | throw (IO.userError s!"{label} emitted HRR for {size} bytes")
    let .invalidConfig _ := failure.error
      | throw (IO.userError s!"{label} wrong failure for {size} bytes: {failure.error}")
    expect s!"{label} oversized cookie emitted bytes or advanced state"
      (failure.wireBytes.isEmpty && failure.state.phase == .waitingClientHello)
  let retry ← serverResult (Server.feed (start maximum) first.wireBytes)
  expectEq s!"{label} HRR group" retry.state.retryGroup? requested
  let second ← clientResult (Client.feed first.state retry.wireBytes)
  let ch2 ← retryMessage label second.wireBytes (!client.legacySessionId.isEmpty) false
  expectEq s!"{label} CH2 body length" ch2.body.size 65536
  let flight ← serverResult (Server.feed retry.state second.wireBytes)
  expectEq s!"{label} CH2 accepted" flight.state.phase Server.Phase.waitingClientFinished

private def retryMatrix (pem : String) (client : Client.Config) (server : Server.Config) :
    IO Unit := do
  -- A minimal X25519 offer has a 142-byte body (including PSK modes) before the six-byte cookie
  -- framing. Deferring the share leaves exactly the same room in CH2.
  let minimal : Client.Config := {
    clientRandom := client.clientRandom, x25519Private := client.x25519Private }
  let deferred := {minimal with initialKeyShareGroups := some #[]}
  retryCookieBoundary minimal server none 65388
  retryCookieBoundary deferred server (some .x25519) 65388
  -- An extra advertised group costs two bytes. Replace an existing P-256
  -- share with X25519, then exercise the largest (1216-byte) client share.
  retryCookieBoundary {minimal with
    p256Private := some ((fill 31 0).push 1)
    initialKeyShareGroups := some #[.secp256r1]} server (some .x25519) 65386
  retryCookieBoundary {deferred with mlkemSeed := some (fill 64 0x31)}
    {server with mlkemEntropy := some (fill 32 0x41)} (some .x25519mlkem768) 64202
  let trustStore ← x509Result (TLS13.X509.Chain.TrustStore.decodePEM pem)
  let some cert := trustStore.anchors[0]? | throw (IO.userError "missing HRR trust anchor")
  let scalar := fun width octet => (fill (width - 1) 0).push octet
  let client := {client with
    peerAuth := some {
      trustStore, hostname := "localhost"
      now := cert.tbsCertificate.validity.notBefore.unixSeconds + 1}
    p256Private := some (scalar 32 1), p384Private := some (scalar 48 2)
    p521Private := some (scalar 66 3), mlkemSeed := some (fill 64 0x31)}
  let server := {server with
    p256Private := some (scalar 32 4), p384Private := some (scalar 48 5)
    p521Private := some (scalar 66 6)}
  for suite in CipherSuite.all do
    for group in [Handshake.NamedGroup.x25519, .secp256r1, .secp384r1, .secp521r1,
        .x25519mlkem768] do
      let entropy := if group == .x25519mlkem768 then some (fill 32 0x41) else none
      retryHandshake client {server with mlkemEntropy := entropy} suite (some group) none
    -- An existing classical share suffices for a cookie-only challenge even
    -- if both peers support a deferred hybrid group.
    retryHandshake client {server with mlkemEntropy := some (fill 32 0x41)}
      suite none (some (ByteArray.mk #[0, 1, 2, 0xff]))
    -- Both HRR and CH2 must span several records with this cookie.
    retryHandshake {client with legacySessionId := .empty} server suite (some .x25519)
      (some (fill 20000 0x73))

private def peekTests (client : Client.Config) (server : Server.Config)
    (wire : ByteArray) : IO Unit := do
  let (_, records) ← recordResult (({} : Record.Decoder).feed wire)
  expectEq "peek input record count" records.size 1
  let encoded := records[0]!.fragment
  let frame := fun bytes => recordResult (Record.encodePlaintext .handshake bytes)
  let first ← frame (encoded.extract 0 1)
  let second ← frame (encoded.extract 1 3)
  let body ← frame (encoded.extract 3 (encoded.size - 1))
  let last ← frame (encoded.extract (encoded.size - 1) encoded.size)
  let fragmented := first ++ second ++ body ++ last
  for n in [:fragmented.size] do
    expect "incomplete ClientHello routed"
      (← serverResult (Server.peekClientHello (fragmented.extract 0 n))).isNone
  let ccs ← recordResult (Record.encodePlaintext .changeCipherSpec (ByteArray.mk #[1]))
  let buffered := fragmented ++ ccs
  let some hello ← serverResult (Server.peekClientHello buffered)
    | throw (IO.userError "complete fragmented ClientHello needed more input")
  expectEq "peeked SNI" hello.serverName client.serverName
  expectEq "peeked ALPN" hello.alpnProtocols client.alpnProtocols
  let flight ← serverResult (Server.feed (Server.start server) buffered)
  expectEq "routed SNI" flight.state.peerServerName hello.serverName
  expectEq "replayed ClientHello" flight.state.phase .waitingClientFinished

  expectUnexpectedRecord "peek accepted early CCS" (Server.peekClientHello (first ++ ccs))
  expectUnexpectedRecord "peek accepted empty Handshake" (Server.peekClientHello (← frame .empty))
  expectInterleaved "peek accepted extra ClientHello bytes"
    (Server.peekClientHello (← frame (encoded.push 0)))
  let fatal ← recordResult (Record.encodePlaintext .alert (ByteArray.mk #[2, 40]))
  let .error (.peerAlert 2 40) := Server.peekClientHello (first ++ fatal)
    | throw (IO.userError "peek masked a fatal alert after a ClientHello fragment")
  let warning ← recordResult (Record.encodePlaintext .alert (ByteArray.mk #[1, 90]))
  expectInterleaved "peek accepted interleaved warning" (Server.peekClientHello (first ++ warning))
  let .error (.peerAlert 2 40) := Server.peekClientHello fatal
    | throw (IO.userError "peek did not propagate the peer alert")
  let short ← recordResult (Record.encodePlaintext .alert (ByteArray.mk #[2]))
  expectServerInvalidAlertLength "peek accepted short alert" 1 50 (Server.peekClientHello short)
  let large ← frame (ByteArray.mk #[Handshake.clientHelloType, 1, 0, 1])
  let .error (.handshakeTooLarge 65537 65536) := Server.peekClientHello large
    | throw (IO.userError "peek accepted oversized ClientHello header")
  let malformed ← frame (ByteArray.mk #[Handshake.clientHelloType, 0, 0, 0])
  let .error (.handshakeCodec _) := Server.peekClientHello malformed
    | throw (IO.userError "peek failed to validate malformed ClientHello")

/-- Only an authenticated peer KeyUpdate permits another update_requested.
A local update_not_requested is still allowed while waiting. -/
private def pendingKeyUpdates (client : Client.State) (server : Server.State) : IO Unit := do
  let clientRequest ← clientResult (Client.requestKeyUpdate client true)
  expectClientIllegalParameter "client repeated a pending peer KeyUpdate request"
    (Client.requestKeyUpdate clientRequest.state true)
  let clientLocal ← clientResult (Client.requestKeyUpdate clientRequest.state false)
  expectClientIllegalParameter "client local update cleared a pending request"
    (Client.requestKeyUpdate clientLocal.state true)
  let serverReply ← serverResult (Server.feed server clientRequest.wireBytes)
  let clientReady ← clientResult (Client.feed clientRequest.state serverReply.wireBytes)
  let _ ← clientResult (Client.requestKeyUpdate clientReady.state true)

  let serverRequest ← serverResult (Server.requestKeyUpdate server true)
  expectServerIllegalParameter "server repeated a pending peer KeyUpdate request"
    (Server.requestKeyUpdate serverRequest.state true)
  let serverLocal ← serverResult (Server.requestKeyUpdate serverRequest.state false)
  expectServerIllegalParameter "server local update cleared a pending request"
    (Server.requestKeyUpdate serverLocal.state true)
  let clientReply ← clientResult (Client.feed client serverRequest.wireBytes)
  let serverReady ← serverResult (Server.feed serverRequest.state clientReply.wireBytes)
  let _ ← serverResult (Server.requestKeyUpdate serverReady.state true)

  -- Crossing requests also count as valid peer updates for both endpoints.
  let clientCrossed ← clientResult (Client.feed clientRequest.state serverRequest.wireBytes)
  let serverCrossed ← serverResult (Server.feed serverRequest.state clientRequest.wireBytes)
  let _ ← clientResult (Client.requestKeyUpdate clientCrossed.state true)
  let _ ← serverResult (Server.requestKeyUpdate serverCrossed.state true)

/-- A bad header cannot erase an earlier alert, close, or committed response. -/
private def serverFraming (client : Client.State) (server : Server.State) : IO Unit := do
  let bad : ByteArray := ⟨#[99, 3, 3, 0, 0]⟩
  let fatal ← clientResult (Client.sealFatalAlert client 40)
  let .error (.peerAlert 2 40) := Server.feed server (fatal.wireBytes ++ bad)
    | throw (IO.userError "server lost an earlier peer alert to a malformed header")
  let close ← clientResult (Client.closeNotify client)
  let closed ← serverResult (Server.feed server (close.wireBytes ++ bad))
  expect "server lost a coalesced close_notify" closed.state.peerClosed

  let request ← clientResult (Client.requestKeyUpdate client true)
  let split ← serverResult (Server.feed server request.wireBytes)
  let .error failure := Server.feedWithFailure server (request.wireBytes ++ bad)
    | throw (IO.userError "server accepted a malformed header after KeyUpdate")
  let .recordLayer (.unsupportedContentType 99) := failure.error
    | throw (IO.userError s!"wrong trailing framing failure: {failure.error}")
  expect "server lost the committed KeyUpdate response or its keys"
    (!failure.wireBytes.isEmpty && failure.wireBytes == split.wireBytes &&
     failure.state.writeKeys? == split.state.writeKeys? &&
     failure.state.readKeys? == split.state.readKeys?)
  let alert ← serverResult (Server.sealFailureAlert failure.state failure.error)
  let .error (.peerAlert 2 10) := Client.feed request.state (failure.wireBytes ++ alert.wireBytes)
    | throw (IO.userError "client could not authenticate committed response and fatal alert")

open TLS13.X509 in
/-- Make a self-signed fixture large enough to fragment one CertificateEntry
across two records. The extra noncritical extension is an opaque OCTET STRING. -/
private def largeCertificate (der seed : ByteArray) : IO ByteArray := do
  let tlv := fun tag (bytes : ByteArray) => DER.encodeHeader tag bytes.size ++ bytes
  let seq := tlv DER.Tag.sequence
  let top ← x509Result (DER.decode der)
  let (tbs, cursor) ← x509Result top.reader.readTLV
  let (algorithm, _) ← x509Result cursor.readTLV
  let fields ← x509Result (DER.decodeAll tbs.contents)
  let some explicit := fields.back? | throw (IO.userError "missing certificate extensions")
  let extensions ← x509Result (DER.decode explicit.contents)
  let extra := seq (ByteArray.mk #[6, 3, 0x2a, 3, 4] ++
    tlv DER.Tag.octetString (tlv DER.Tag.octetString (fill 16384 0xa5)))
  let updated := tlv explicit.tag (seq (extensions.contents ++ extra))
  let body := seq (tbs.contents.extract 0 (tbs.contents.size - explicit.encoded.size) ++ updated)
  let signature := HaclStar.Signature.ed25519Sign seed body
  pure (seq (body ++ algorithm.encoded ++ tlv DER.Tag.bitString (ByteArray.mk #[0] ++ signature)))

def main : IO Unit := do
  let pem ← IO.FS.readFile (← resolveFixture "Test/Fixtures/Tls/server_cert.pem")
  let certificates ← x509Result (TLS13.X509.PEM.decodeCertificates pem)
  let certificateDer ← match certificates[0]? with
    | some der => pure der
    | none => throw (IO.userError "TLS fixture PEM contained no certificate")
  let signingKey :=
    hex "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be"
  expectEq "Ed25519 signing-key size" signingKey.size 32

  let clientConfig : Client.Config := {
    clientRandom := fill 32 0x11
    x25519Private := fill 32 0x22
    legacySessionId := fill 32 0x55
    serverName := some "localhost"
    alpnProtocols := #["h2", "http/1.1"]
  }
  let serverConfig : Server.Config := {
    serverRandom := fill 32 0x33
    x25519Private := fill 32 0x44
    certificateChain := #[certificateDer]
    signingKey := .ed25519 signingKey
    alpnProtocols := ["h2"]
  }
  retryMatrix pem clientConfig serverConfig

  -- The client validates the selection against what this connection offered,
  -- rather than assuming the server picked its first/local default group.
  let p256ClientPrivate :=
    hex "c88f01f510d9ac3f70a292daa2316de544e9aab8afe84049c62a9c57862d1433"
  let p256ServerPrivate :=
    hex "c6ef9c5d78ae012a011164acb397ce2088685d8f06bf9be0b283ab46476bee53"
  let p256SessionId := fill 32 0x56
  let some p256ServerPublic := HaclStar.P256.publicKey p256ServerPrivate
    | throw (IO.userError "P-256 interop fixture private key was rejected")
  let p256Start ← clientResult (Client.start {
    clientConfig with
    clientRandom := fill 32 0x12
    x25519Private := fill 32 0x23
    legacySessionId := p256SessionId
    p256Private := some p256ClientPrivate
  })
  let p256ServerHello ← handshakeResult
    (Handshake.encodeServerHello (fill 32 0x34) p256SessionId
      .secp256r1 p256ServerPublic)
  let p256ServerHelloWire ← recordResult
    (Record.encodePlaintext .handshake p256ServerHello.encoded)
  let p256Accepted ← clientResult
    (Client.feed p256Start.state p256ServerHelloWire)
  expectEq "client accepts server-selected offered P-256 group"
    p256Accepted.state.phase .waitingEncryptedExtensions

  let clientHello ← clientResult (Client.start clientConfig)
  peekTests clientConfig serverConfig clientHello.wireBytes
  -- A configured leaf whose present KeyUsage omits digitalSignature cannot
  -- justify the Ed25519 CertificateVerify operation, even if the private-key
  -- fixture itself has the right shape.
  let noDigitalSignaturePem ←
    IO.FS.readFile (← resolveFixture "Test/Fixtures/Chain/valid-root.pem")
  let noDigitalSignatureCertificates ← x509Result
    (TLS13.X509.PEM.decodeCertificates noDigitalSignaturePem)
  let noDigitalSignatureDer ← match noDigitalSignatureCertificates[0]? with
    | some der => pure der
    | none => throw (IO.userError
        "KeyUsage fixture PEM contained no certificate")
  let noDigitalSignatureServerConfig : Server.Config := {
    serverConfig with
    serverRandom := fill 32 0x36
    x25519Private := fill 32 0x46
    certificateChain := #[noDigitalSignatureDer]
  }
  expectServerInvalidConfig
    "server accepted a leaf whose KeyUsage omits digitalSignature"
    "leaf certificate KeyUsage does not permit TLS digital signatures"
    (Server.feed (Server.start noDigitalSignatureServerConfig)
      clientHello.wireBytes)
  let rsaLeafPem ← IO.FS.readFile (← resolveFixture "Test/Fixtures/Chain/valid-leaf.pem")
  let rsaLeafCertificates ← x509Result
    (TLS13.X509.PEM.decodeCertificates rsaLeafPem)
  let rsaLeafDer ← match rsaLeafCertificates[0]? with
    | some der => pure der
    | none => throw (IO.userError "RSA leaf fixture PEM contained no certificate")
  let incompatibleLeafServerConfig : Server.Config := {
    serverConfig with
    serverRandom := fill 32 0x37
    x25519Private := fill 32 0x47
    certificateChain := #[rsaLeafDer]
  }
  expectServerInvalidConfig
    "server accepted an RSA leaf for Ed25519 CertificateVerify"
    "leaf certificate public key is not compatible with Ed25519 CertificateVerify"
    (Server.feed (Server.start incompatibleLeafServerConfig)
      clientHello.wireBytes)
  expectServerInvalidConfig
    "disabling local purpose policy bypassed certificate/key algorithm check"
    "leaf certificate public key is not compatible with Ed25519 CertificateVerify"
    (Server.feed (Server.start { noDigitalSignatureServerConfig with
      enforceLeafPurpose := false }) clientHello.wireBytes)
  let emptyPlaintextHandshake ← recordResult
    (Record.encodePlaintext .handshake ByteArray.empty)
  expectClientUnexpectedRecord
    "client accepted an empty plaintext Handshake record"
    (Client.feed clientHello.state emptyPlaintextHandshake)
  let serverFlight ← serverResult
    (Server.feed (Server.start serverConfig) clientHello.wireBytes)
  expectEq "server phase after its flight" serverFlight.state.phase
    .waitingClientFinished
  expectEq "selected cipher suite" serverFlight.state.cipherSuiteSelected
    (some Handshake.tlsChaCha20Poly1305Sha256)
  expectEq "selected key-exchange group" serverFlight.state.groupSelected
    (some .x25519)
  expectEq "server-side SNI" serverFlight.state.peerServerName
    (some "localhost")
  expectEq "server-side ALPN" serverFlight.state.alpnSelected (some "h2")

  -- A nonempty legacy_session_id requests TLS 1.3 middlebox compatibility:
  -- plaintext ServerHello, one dummy CCS, then protected server handshake.
  let (_, serverRecords) ← recordResult
    (({} : Record.Decoder).feed serverFlight.wireBytes)
  expectEq "server-flight record count" serverRecords.size 3
  expectEq "first server record" serverRecords[0]!.contentType .handshake
  expectEq "middle compatibility record" serverRecords[1]!.contentType
    .changeCipherSpec
  expectEq "dummy CCS payload" serverRecords[1]!.fragment (ByteArray.empty.push 1)
  expectEq "protected server flight record" serverRecords[2]!.contentType
    .applicationData
  let serverHelloMessage ← handshakeResult
    (Handshake.decode serverRecords[0]!.fragment)
  let serverHello ← handshakeResult
    (Handshake.parseServerHello serverHelloMessage)
  expectEq "ServerHello session-id echo" serverHello.legacySessionIdEcho
    clientConfig.legacySessionId
  expectEq "ServerHello cipher" serverHello.cipherSuite
    Handshake.tlsChaCha20Poly1305Sha256
  expectEq "ServerHello group" serverHello.selectedGroup .x25519

  let clientFinished ← clientResult
    (Client.feed clientHello.state serverFlight.wireBytes)
  expect "client connected after server flight" clientFinished.state.connected
  expectEq "client-side ALPN" clientFinished.state.alpnSelected (some "h2")

  -- Finished changes the read-key epoch and therefore must end its record.
  let some clientHandshakeKeys := serverFlight.state.readKeys?
    | throw (IO.userError "server retained no client handshake keys")
  let some expectedClientFinished := serverFlight.state.expectedClientFinished?
    | throw (IO.userError "server retained no expected client Finished")
  let forgedFinished ← handshakeResult
    (Handshake.encodeFinished expectedClientFinished)
  let trailingKeyUpdate ← handshakeResult
    (Handshake.encodeKeyUpdate .updateNotRequested)
  let (fragmentedFinishedKeys, firstFinishedFragment) ← recordResult
    (Record.«seal» clientHandshakeKeys .handshake
      (forgedFinished.encoded.extract 0 9))
  let bufferedFinished ← serverResult
    (Server.feed serverFlight.state firstFinishedFragment)
  let compatibilityCcs ← recordResult
    (Record.encodePlaintext .changeCipherSpec (ByteArray.empty.push 1))
  expectInterleaved "server accepted CCS inside fragmented client Finished"
    (Server.feed bufferedFinished.state compatibilityCcs)
  let (_, emptyProtectedHandshake) ← recordResult
    (Record.«seal» fragmentedFinishedKeys .handshake ByteArray.empty)
  expectUnexpectedRecord "server accepted an empty protected Handshake record"
    (Server.feed bufferedFinished.state emptyProtectedHandshake)
  let (_, badFinishedWire) ← recordResult
    (Record.«seal» clientHandshakeKeys .handshake
      (forgedFinished.encoded ++ trailingKeyUpdate.encoded))
  expectInterleaved "server accepted bytes after client Finished in one record"
    (Server.feed serverFlight.state badFinishedWire)

  let serverDone ← serverResult
    (Server.feed serverFlight.state clientFinished.wireBytes)
  expect "server connected after client Finished" serverDone.state.connected
  pendingKeyUpdates clientFinished.state serverDone.state
  serverFraming clientFinished.state serverDone.state

  let request := "mainstream interop request".toUTF8
  let sealedRequest ← clientResult
    (Client.sealApplication clientFinished.state request)
  let receivedRequest ← serverResult
    (Server.feed serverDone.state sealedRequest.wireBytes)
  expectEq "client-to-server application data" receivedRequest.plaintext request

  let response := "mainstream interop response".toUTF8
  let sealedResponse ← serverResult
    (Server.sealApplication receivedRequest.state response)
  let receivedResponse ← clientResult
    (Client.feed sealedRequest.state sealedResponse.wireBytes)
  expectEq "server-to-client application data" receivedResponse.plaintext response

  -- KeyUpdate is encrypted under the old epoch and changes keys only at the
  -- record boundary. Two successive records protected under successive keys
  -- are accepted; two KeyUpdates coalesced into one old-key record are not.
  let keyUpdateNotRequested ← handshakeResult
    (Handshake.encodeKeyUpdate .updateNotRequested)
  let some clientUpdateKeys := sealedRequest.state.writeKeys?
    | throw (IO.userError "client retained no application write keys")
  let (clientUpdateKeys1, clientUpdateWire1) ←
    sealKeyUpdate clientUpdateKeys .updateNotRequested
  let (_, clientUpdateWire2) ←
    sealKeyUpdate clientUpdateKeys1 .updateNotRequested
  let serverAfterTwoUpdates ← serverResult
    (Server.feed receivedRequest.state (clientUpdateWire1 ++ clientUpdateWire2))
  expect "unrequested client KeyUpdates generated a server response"
    serverAfterTwoUpdates.wireBytes.isEmpty
  let (_, coalescedClientUpdates) ← recordResult
    (Record.«seal» clientUpdateKeys .handshake
      (keyUpdateNotRequested.encoded ++ keyUpdateNotRequested.encoded))
  expectInterleaved "server accepted two KeyUpdates in one old-epoch record"
    (Server.feed receivedRequest.state coalescedClientUpdates)

  let some serverUpdateKeys := sealedResponse.state.writeKeys?
    | throw (IO.userError "server retained no application write keys")
  let (_, emptyServerHandshakeWire) ← recordResult
    (Record.«seal» serverUpdateKeys .handshake ByteArray.empty)
  expectClientUnexpectedRecord
    "client accepted an empty protected Handshake record"
    (Client.feed receivedResponse.state emptyServerHandshakeWire)
  let (serverUpdateKeys1, serverUpdateWire1) ←
    sealKeyUpdate serverUpdateKeys .updateNotRequested
  let (_, serverUpdateWire2) ←
    sealKeyUpdate serverUpdateKeys1 .updateNotRequested
  let clientAfterTwoUpdates ← clientResult
    (Client.feed receivedResponse.state (serverUpdateWire1 ++ serverUpdateWire2))
  expect "unrequested server KeyUpdates generated a client response"
    clientAfterTwoUpdates.wireBytes.isEmpty
  let (_, coalescedServerUpdates) ← recordResult
    (Record.«seal» serverUpdateKeys .handshake
      (keyUpdateNotRequested.encoded ++ keyUpdateNotRequested.encoded))
  expectClientInterleaved
    "client accepted two KeyUpdates in one old-epoch record"
    (Client.feed receivedResponse.state coalescedServerUpdates)

  -- The request enum is semantic: a one-byte value other than 0 or 1 is an
  -- illegal_parameter, not a framing/decode error.
  let invalidKeyUpdate ← handshakeResult
    (Handshake.frame Handshake.keyUpdateType (ByteArray.empty.push 2))
  let (_, invalidClientUpdateWire) ← recordResult
    (Record.«seal» clientUpdateKeys .handshake invalidKeyUpdate.encoded)
  expectServerIllegalParameter "server misclassified invalid KeyUpdate enum"
    (Server.feed receivedRequest.state invalidClientUpdateWire)
  expectEq "server invalid-KeyUpdate fatal alert mapping"
    (Server.Error.fatalAlertDescription? (.illegalParameter "invalid KeyUpdate"))
    (some 47)
  let (_, invalidServerUpdateWire) ← recordResult
    (Record.«seal» serverUpdateKeys .handshake invalidKeyUpdate.encoded)
  expectClientIllegalParameter "client misclassified invalid KeyUpdate enum"
    (Client.feed receivedResponse.state invalidServerUpdateWire)
  expectEq "client invalid-KeyUpdate fatal alert mapping"
    (Client.Error.fatalAlertDescription? (.illegalParameter "invalid KeyUpdate"))
    (some 47)

  -- Alert syntax errors use unexpected_message for an empty alert and
  -- decode_error for every other non-two-byte payload. Exercise both roles
  -- through protected records, not only through the error mapper.
  let (_, emptyClientAlertWire) ← recordResult
    (Record.«seal» clientUpdateKeys .alert ByteArray.empty)
  expectServerInvalidAlertLength "server empty-alert classification" 0 10
    (Server.feed receivedRequest.state emptyClientAlertWire)
  let (_, shortClientAlertWire) ← recordResult
    (Record.«seal» clientUpdateKeys .alert (ByteArray.empty.push 1))
  expectServerInvalidAlertLength "server short-alert classification" 1 50
    (Server.feed receivedRequest.state shortClientAlertWire)
  let (_, emptyServerAlertWire) ← recordResult
    (Record.«seal» serverUpdateKeys .alert ByteArray.empty)
  expectClientInvalidAlertLength "client empty-alert classification" 0 10
    (Client.feed receivedResponse.state emptyServerAlertWire)
  let (_, shortServerAlertWire) ← recordResult
    (Record.«seal» serverUpdateKeys .alert (ByteArray.empty.push 1))
  expectClientInvalidAlertLength "client short-alert classification" 1 50
    (Client.feed receivedResponse.state shortServerAlertWire)
  expectEq "client trailing-Finished fatal alert mapping"
    (Client.Error.fatalAlertDescription? .trailingHandshakeAfterFinished)
    (some 10)

  -- RFC 9846 caps the sending epoch at 2^48-1. At max-1, a requested
  -- response is emitted and reaches max; at max, the response is suppressed
  -- while the peer's read epoch still advances.
  let (_, clientRequestedUpdateWire) ←
    sealKeyUpdate clientUpdateKeys .updateRequested
  let serverBelowCap := {
    receivedRequest.state with
    sendingKeyUpdates := Server.maxSendingKeyUpdates - 1
  }
  let serverReachedCap ← serverResult
    (Server.feed serverBelowCap clientRequestedUpdateWire)
  expect "server suppressed a permitted final KeyUpdate response"
    (!serverReachedCap.wireBytes.isEmpty)
  expectEq "server did not reach the sending-KeyUpdate cap"
    serverReachedCap.state.sendingKeyUpdates Server.maxSendingKeyUpdates
  let serverAtCap := {
    receivedRequest.state with
    sendingKeyUpdates := Server.maxSendingKeyUpdates
  }
  let some serverReadBeforeCap := serverAtCap.readKeys?
    | throw (IO.userError "server retained no application read keys")
  let expectedServerReadAfterCap ← recordResult serverReadBeforeCap.update
  let serverSuppressed ← serverResult
    (Server.feed serverAtCap clientRequestedUpdateWire)
  expect "server exceeded the sending-KeyUpdate cap"
    serverSuppressed.wireBytes.isEmpty
  expectEq "server changed its write keys at the sending cap"
    serverSuppressed.state.writeKeys? serverAtCap.writeKeys?
  expectEq "server changed its sending count at the cap"
    serverSuppressed.state.sendingKeyUpdates Server.maxSendingKeyUpdates
  expectEq "server failed to advance read keys at its sending cap"
    serverSuppressed.state.readKeys? (some expectedServerReadAfterCap)

  let (_, serverRequestedUpdateWire) ←
    sealKeyUpdate serverUpdateKeys .updateRequested
  let clientBelowCap := {
    receivedResponse.state with
    sendingKeyUpdates := Client.maxSendingKeyUpdates - 1
  }
  let clientReachedCap ← clientResult
    (Client.feed clientBelowCap serverRequestedUpdateWire)
  expect "client suppressed a permitted final KeyUpdate response"
    (!clientReachedCap.wireBytes.isEmpty)
  expectEq "client did not reach the sending-KeyUpdate cap"
    clientReachedCap.state.sendingKeyUpdates Client.maxSendingKeyUpdates
  let clientAtCap := {
    receivedResponse.state with
    sendingKeyUpdates := Client.maxSendingKeyUpdates
  }
  let some clientReadBeforeCap := clientAtCap.readKeys?
    | throw (IO.userError "client retained no application read keys")
  let expectedClientReadAfterCap ← recordResult clientReadBeforeCap.update
  let clientSuppressed ← clientResult
    (Client.feed clientAtCap serverRequestedUpdateWire)
  expect "client exceeded the sending-KeyUpdate cap"
    clientSuppressed.wireBytes.isEmpty
  expectEq "client changed its write keys at the sending cap"
    clientSuppressed.state.writeKeys? clientAtCap.writeKeys?
  expectEq "client changed its sending count at the cap"
    clientSuppressed.state.sendingKeyUpdates Client.maxSendingKeyUpdates
  expectEq "client failed to advance read keys at its sending cap"
    clientSuppressed.state.readKeys? (some expectedClientReadAfterCap)

  -- A crossing update_requested is still consumed in the read direction
  -- after local close_notify, but the closed write direction cannot emit the
  -- reciprocal KeyUpdate or move its write epoch/counter. Fatal alerts are
  -- likewise forbidden once that local direction has closed.
  let serverClosedForUpdate ← serverResult
    (Server.closeNotify receivedRequest.state)
  expectServerConnectionClosed "server emitted a fatal alert after local close"
    (Server.sealFatalAlert serverClosedForUpdate.state 80)
  let some serverClosedReadBefore := serverClosedForUpdate.state.readKeys?
    | throw (IO.userError "closed server retained no application read keys")
  let expectedServerClosedRead ← recordResult serverClosedReadBefore.update
  let serverCrossingUpdate ← serverResult
    (Server.feed serverClosedForUpdate.state clientRequestedUpdateWire)
  expect "closed server emitted a crossing KeyUpdate response"
    serverCrossingUpdate.wireBytes.isEmpty
  expectEq "closed server failed to advance crossing-update read keys"
    serverCrossingUpdate.state.readKeys? (some expectedServerClosedRead)
  expectEq "closed server changed crossing-update write keys"
    serverCrossingUpdate.state.writeKeys? serverClosedForUpdate.state.writeKeys?
  expectEq "closed server changed crossing-update send count"
    serverCrossingUpdate.state.sendingKeyUpdates
    serverClosedForUpdate.state.sendingKeyUpdates
  expect "crossing update reopened the server write direction"
    serverCrossingUpdate.state.localClosed

  let clientClosedForUpdate ← clientResult
    (Client.closeNotify receivedResponse.state)
  expectClientConnectionClosed "client emitted a fatal alert after local close"
    (Client.sealFatalAlert clientClosedForUpdate.state 80)
  let some clientClosedReadBefore := clientClosedForUpdate.state.readKeys?
    | throw (IO.userError "closed client retained no application read keys")
  let expectedClientClosedRead ← recordResult clientClosedReadBefore.update
  let clientCrossingUpdate ← clientResult
    (Client.feed clientClosedForUpdate.state serverRequestedUpdateWire)
  expect "closed client emitted a crossing KeyUpdate response"
    clientCrossingUpdate.wireBytes.isEmpty
  expectEq "closed client failed to advance crossing-update read keys"
    clientCrossingUpdate.state.readKeys? (some expectedClientClosedRead)
  expectEq "closed client changed crossing-update write keys"
    clientCrossingUpdate.state.writeKeys? clientClosedForUpdate.state.writeKeys?
  expectEq "closed client changed crossing-update send count"
    clientCrossingUpdate.state.sendingKeyUpdates
    clientClosedForUpdate.state.sendingKeyUpdates
  expect "crossing update reopened the client write direction"
    clientCrossingUpdate.state.localClosed

  -- Malformed tickets are rejected without publishing a PSK.
  let malformedTicket ← handshakeResult
    (Handshake.frame Handshake.newSessionTicketType ByteArray.empty)
  let some serverTicketKeys := sealedResponse.state.writeKeys?
    | throw (IO.userError "server retained no application write keys")
  let (_, malformedTicketWire) ← recordResult
    (Record.«seal» serverTicketKeys .handshake malformedTicket.encoded)
  match Client.feed receivedResponse.state malformedTicketWire with
  | .error (.handshakeCodec _) => pure ()
  | _ => throw (IO.userError "malformed ticket did not fail decoding")
  let ticket ← handshakeResult (Handshake.encodeNewSessionTicket 300 47 (ByteArray.mk #[1]) "ticket".toUTF8)
  let (serverAfterTicketKeys, ticketWire) ← recordResult
    (Record.«seal» serverTicketKeys .handshake ticket.encoded)
  let serverAfterTicket := { sealedResponse.state with writeKeys? := some serverAfterTicketKeys }
  let clientAfterTicket ← clientResult (Client.feed receivedResponse.state ticketWire)
  expectEq "NewSessionTicket retention" clientAfterTicket.state.receivedTickets.size 1

  -- AlertLevel is a legacy field in TLS 1.3. Classification comes from the
  -- description, so even a nonstandard level must not turn close_notify into
  -- a fatal parsing error.
  let legacyLevelClose := (ByteArray.empty.push 0xff).push 0
  let some serverLegacyAlertKeys := serverAfterTicket.writeKeys?
    | throw (IO.userError "server retained no keys for alert-level test")
  let (_, serverLegacyCloseWire) ← recordResult
    (Record.«seal» serverLegacyAlertKeys .alert legacyLevelClose)
  let clientLegacyClose ← clientResult
    (Client.feed clientAfterTicket.state serverLegacyCloseWire)
  expect "client interpreted close_notify using the legacy alert level"
    clientLegacyClose.state.peerClosed
  let userCanceled := (ByteArray.empty.push 1).push 90
  let closeNotify := (ByteArray.empty.push 1).push 0
  let (serverAfterCanceledKeys, userCanceledWire) ← recordResult
    (Record.«seal» serverLegacyAlertKeys .alert userCanceled)
  let (_, closeAfterCanceledWire) ← recordResult
    (Record.«seal» serverAfterCanceledKeys .alert closeNotify)
  let clientAfterCanceled ← clientResult
    (Client.feed clientAfterTicket.state
      (userCanceledWire ++ closeAfterCanceledWire))
  expect "client did not continue through user_canceled to close_notify"
    clientAfterCanceled.state.peerClosed
  expect "client responded to user_canceled or close_notify"
    clientAfterCanceled.wireBytes.isEmpty
  let some clientLegacyAlertKeys := sealedRequest.state.writeKeys?
    | throw (IO.userError "client retained no keys for alert-level test")
  let (_, clientLegacyCloseWire) ← recordResult
    (Record.«seal» clientLegacyAlertKeys .alert legacyLevelClose)
  let serverLegacyClose ← serverResult
    (Server.feed receivedRequest.state clientLegacyCloseWire)
  expect "server interpreted close_notify using the legacy alert level"
    serverLegacyClose.state.peerClosed

  -- close_notify is a directional half-close. Receiving it emits no automatic
  -- response and does not prevent the still-open local write direction from
  -- sending its final application data.
  let serverClose ← serverResult (Server.closeNotify serverAfterTicket)
  let some serverPostCloseKeys := serverClose.state.writeKeys?
    | throw (IO.userError "server retained no post-close traffic state")
  let (_, forbiddenServerTail) ← recordResult
    (Record.«seal» serverPostCloseKeys .applicationData
      "must be ignored after close".toUTF8)
  let clientIgnoredSameChunk ← clientResult
    (Client.feed clientAfterTicket.state
      (serverClose.wireBytes ++ forbiddenServerTail))
  expect "client lost close_notify before a same-chunk trailing record"
    clientIgnoredSameChunk.state.peerClosed
  expect "client delivered same-chunk data after close_notify"
    clientIgnoredSameChunk.plaintext.isEmpty
  expect "client responded to same-chunk data after close_notify"
    clientIgnoredSameChunk.wireBytes.isEmpty
  let clientSawClose ← clientResult
    (Client.feed clientAfterTicket.state serverClose.wireBytes)
  expect "client did not retain peer half-close" clientSawClose.state.peerClosed
  expect "client replied to close_notify automatically" clientSawClose.wireBytes.isEmpty
  expect "peer close incorrectly closed client write side" (!clientSawClose.state.localClosed)

  let finalRequest := "final request after peer half-close".toUTF8
  let finalSealed ← clientResult
    (Client.sealApplication clientSawClose.state finalRequest)
  let finalReceived ← serverResult
    (Server.feed serverClose.state finalSealed.wireBytes)
  expectEq "application data after peer half-close" finalReceived.plaintext finalRequest

  let clientClose ← clientResult (Client.closeNotify finalSealed.state)
  let some clientPostCloseKeys := clientClose.state.writeKeys?
    | throw (IO.userError "client retained no post-close traffic state")
  let (_, forbiddenClientTail) ← recordResult
    (Record.«seal» clientPostCloseKeys .applicationData
      "must also be ignored after close".toUTF8)
  let serverIgnoredSameChunk ← serverResult
    (Server.feed finalReceived.state
      (clientClose.wireBytes ++ forbiddenClientTail))
  expect "server lost close_notify before a same-chunk trailing record"
    serverIgnoredSameChunk.state.peerClosed
  expect "server delivered same-chunk data after close_notify"
    serverIgnoredSameChunk.plaintext.isEmpty
  expect "server responded to same-chunk data after close_notify"
    serverIgnoredSameChunk.wireBytes.isEmpty
  let serverSawClose ← serverResult
    (Server.feed finalReceived.state clientClose.wireBytes)
  expect "server did not retain peer half-close" serverSawClose.state.peerClosed
  expect "server replied to close_notify automatically" serverSawClose.wireBytes.isEmpty

  -- Once the peer direction is closed, subsequent transport bytes are ignored
  -- rather than being surfaced as application data or a resumable error.
  let ignored ← clientResult (Client.feed clientClose.state (fill 17 0xff))
  expect "post-close transport produced plaintext" ignored.plaintext.isEmpty
  expect "post-close transport produced outbound bytes" ignored.wireBytes.isEmpty

  -- A certificate flight larger than 2^14 must be split across protected
  -- records while remaining one continuous handshake byte stream.
  let largeChainConfig : Server.Config := {
    serverConfig with
    serverRandom := fill 32 0x35
    x25519Private := fill 32 0x45
    certificateChain := #[← largeCertificate certificateDer signingKey]
  }
  let largeClientStart ← clientResult (Client.start {
    clientConfig with
    clientRandom := fill 32 0x13
    x25519Private := fill 32 0x24
    legacySessionId := fill 32 0x57
  })
  let largeServerFlight ← serverResult
    (Server.feed (Server.start largeChainConfig) largeClientStart.wireBytes)
  let (_, largeFlightRecords) ← recordResult
    (({} : Record.Decoder).feed largeServerFlight.wireBytes)
  let protectedRecords :=
    largeFlightRecords.filter (fun record => record.contentType == .applicationData)
  expect "large certificate flight was not split across protected records"
    (protectedRecords.size > 1)
  let largeClientDone ← clientResult
    (Client.feed largeClientStart.state largeServerFlight.wireBytes)
  expect "client did not reassemble the fragmented certificate flight"
    largeClientDone.state.connected
  expectEq "client did not retain every certificate entry"
    largeClientDone.state.peerCertificates.size 1
  let largeServerDone ← serverResult
    (Server.feed largeServerFlight.state largeClientDone.wireBytes)
  expect "server did not finish after a fragmented certificate flight"
    largeServerDone.state.connected

  IO.println "TLS client/server interop regression passed"
