import Tls.Client
import Tls.Server

open Tls TLS13.X509

/-! Exercise both endpoints through actual encrypted records. Every scenario
branches from a fresh snapshot of a disposable in-memory test handshake. -/

private def check (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

@[nospecialize] private def get [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok x => pure x
  | .error e => throw (IO.userError (toString e))

private def bytes (n : Nat) (value : UInt8) : ByteArray := ⟨Array.replicate n value⟩

private def rejected (client : Client.State) (server : Server.State)
    (toClient toServer : ByteArray) (label : String) : IO Unit := do
  let .error c := Client.feedWithFailure client toClient
    | throw (IO.userError s!"client accepted excess {label}")
  let .error s := Server.feedWithFailure server toServer
    | throw (IO.userError s!"server accepted excess {label}")
  check (c.error.fatalAlertDescription? == some 10 && s.error.fatalAlertDescription? == some 10 &&
    c.wireBytes.isEmpty && s.wireBytes.isEmpty) s!"wrong rejection for {label}: {c.error}, {s.error}"

private def handshakeLimits (hello : Client.Output) (initial : Server.State) (flight : Server.Output) :
    IO Unit := do
  let ccs ← get (Record.encodePlaintext .changeCipherSpec ⟨#[1]⟩)
  let three := ccs ++ ccs ++ ccs
  let c ← get (Client.feed hello.state three)
  let s ← get (Server.feed flight.state three)
  check (c.wireBytes.isEmpty && s.wireBytes.isEmpty && c.plaintext.isEmpty && s.plaintext.isEmpty &&
    c.state.transcript == hello.state.transcript && s.state.transcript == flight.state.transcript &&
    c.state.compatibilityCCS == 3 && s.state.compatibilityCCS == 3)
    "in-window CCS had a handshake effect"
  let bad ← get (Record.encodePlaintext .changeCipherSpec ⟨#[1, 1]⟩)
  rejected c.state s.state bad bad "malformed CCS"
  let .error .controlRecordLimit := Server.feed {flight.state with compatProfile := .go124} three
    | throw (IO.userError "Go compatibility CCS limit changed")
  let .error (.unexpectedRecord .waitingClientHello .changeCipherSpec) := Server.feed initial ccs
    | throw (IO.userError "CCS before CH1 accepted")
  let warning ← get (Record.encodePlaintext .alert ⟨#[1, 90]⟩)
  -- A warning and 63 compatibility records exhaust the same budget, even
  -- across separate reads and a transition to handshake keys.
  let many := (List.replicate 63 ccs).foldl (· ++ ·) ByteArray.empty
  let c ← get (Client.feed hello.state (warning ++ many))
  let s ← get (Server.feed initial (warning ++ hello.wireBytes ++ many))
  rejected c.state s.state ccs ccs "handshake control records"
  let response ← get (Client.feed c.state flight.wireBytes)
  let done ← get (Server.feed s.state response.wireBytes)
  check (response.state.connected && done.state.clientCertificateVerified)
    "discarded controls disturbed mTLS"
  let four := warning ++ warning ++ warning ++ warning
  let c ← get (Client.feed hello.state four)
  let s ← get (Server.feed initial four)
  rejected c.state s.state warning warning "plaintext user_canceled"
  check (← get (Server.peekClientHello (four ++ hello.wireBytes))).isSome
    "routing rejected four warnings"
  let .error .controlRecordLimit := Server.peekClientHello (four ++ warning ++ hello.wireBytes)
    | throw (IO.userError "routing failed to bound warnings")

/-- Emit exactly the allowed number of controls, one more, and the alternative
of a non-empty application record instead of that final control. -/
private def controls (keys : Record.TrafficKeys) (kind : Record.ContentType)
    (fragment : ByteArray) (count : Nat) : IO (ByteArray × ByteArray × ByteArray) := do
  let mut keys := keys
  let mut wire := ByteArray.empty
  for _ in [:count] do
    let (next, record) ← get (Record.seal keys kind fragment)
    keys ← if kind == .handshake then get next.update else pure next
    wire := wire ++ record
  let (_, extra) ← get (Record.seal keys kind fragment)
  let (_, progress) ← get (Record.seal keys .applicationData ⟨#[1]⟩)
  return (wire, extra, progress)

private def resetCounters (client : Client.State) (server : Server.State) : Bool :=
  client.consecutiveKeyUpdates == 0 && client.consecutiveEmptyRecords == 0 &&
  server.consecutiveKeyUpdates == 0 && server.consecutiveEmptyRecords == 0

private def protectedLimits (client : Client.State) (server : Server.State) : IO Unit := do
  let update ← get (Handshake.encodeKeyUpdate .updateNotRequested)
  let cases : List (Record.ContentType × ByteArray × Nat × String) := [
    (.handshake, update.encoded, 16, "KeyUpdate"),
    (.applicationData, .empty, 32, "empty application data"),
    (.alert, ⟨#[1, 90]⟩, 4, "user_canceled")]
  for (kind, fragment, count, label) in cases do
    let (cWire, cExtra, cData) ← controls client.readKeys?.get! kind fragment count
    let (sWire, sExtra, sData) ← controls server.readKeys?.get! kind fragment count
    let c ← get (Client.feed client cWire)
    let s ← get (Server.feed server sWire)
    check (c.plaintext.isEmpty && s.plaintext.isEmpty) s!"{label} delivered plaintext"
    rejected c.state s.state cExtra sExtra label
    rejected client server (cWire ++ cExtra) (sWire ++ sExtra) s!"coalesced {label}"
    if kind != .alert then
      let cEmpty ← get (Client.sealApplication c.state .empty)
      let sEmpty ← get (Server.sealApplication s.state .empty)
      rejected cEmpty.state sEmpty.state cExtra sExtra s!"{label} after empty send"
      let cSent ← get (Client.sealApplication c.state ⟨#[2]⟩)
      let sSent ← get (Server.sealApplication s.state ⟨#[2]⟩)
      check (resetCounters cSent.state sSent.state) s!"sending data failed to reset {label}"
      discard <| get (Client.feed cSent.state cExtra)
      discard <| get (Server.feed sSent.state sExtra)
      let cRead ← get (Client.feed c.state cData)
      let sRead ← get (Server.feed s.state sData)
      check (resetCounters cRead.state sRead.state && cRead.plaintext == ByteArray.mk #[1] &&
        sRead.plaintext == ByteArray.mk #[1]) s!"receiving data failed to reset {label}"

private def truncation (client : Client.State) (server : Server.State) : IO Unit := do
  let .error .unexpectedEOF := Client.receiveEOF client
    | throw (IO.userError "client missed truncation")
  let .error .unexpectedEOF := Server.receiveEOF server
    | throw (IO.userError "server missed truncation")

private def terminal (client : Client.State) (server : Server.State) : IO Unit := do
  check (client.closed && client.fatalClosed && client.handshakeBuffer.isEmpty && client.writeKeys?.isNone &&
    client.readKeys?.isNone && client.exporterMasterSecret?.isNone &&
    client.resumptionMasterSecret?.isNone) "client retained secrets after fatal alert"
  check (server.closed && server.fatalClosed && server.handshakeBuffer.isEmpty && server.writeKeys?.isNone &&
    server.readKeys?.isNone && server.exporterMasterSecret?.isNone &&
    server.pendingRequestedTicket.isNone && server.clientApplicationKeys?.isNone &&
    server.clientHandshakeSecret?.isNone) "server retained secrets after fatal alert"
  for op in [Client.Op.feed .empty, .send ⟨#[1]⟩, .close, .requestKeyUpdate false, .fatalAlert 20] do
    check (!(Client.step client op).isOk) "client accepted operation after fatal alert"
  for op in [Server.Op.feed .empty, .send ⟨#[1]⟩, .close, .requestKeyUpdate false, .fatalAlert 20] do
    check (!(Server.step server op).isOk) "server accepted operation after fatal alert"
  check (!(Client.exportKeyingMaterial client "test" 32).isOk &&
    !(Server.exportKeyingMaterial server "test" 32).isOk) "exporter survived fatal alert"
  truncation client server

private def fatalAlerts (client : Client.State) (server : Server.State) : IO Unit := do
  let c ← get (Client.sealFatalAlert client 20)
  let s ← get (Server.sealFatalAlert server 20)
  terminal c.state s.state
  let .error fromServer := Client.feedWithFailure client s.wireBytes
    | throw (IO.userError "client ignored fatal alert")
  let .error fromClient := Server.feedWithFailure server c.wireBytes
    | throw (IO.userError "server ignored fatal alert")
  check ((fromServer.error matches .peerAlert 2 20) && (fromClient.error matches .peerAlert 2 20))
    "fatal alert did not authenticate under the previous epoch"
  terminal fromServer.state fromClient.state

private def interrupted (keys : Option Record.TrafficKeys) (ty : UInt8)
    (alert : ByteArray) : IO ByteArray := do
  let first := ByteArray.mk #[ty]
  match keys with
  | none => return (← get (Record.encodePlaintext .handshake first)) ++
      (← get (Record.encodePlaintext .alert alert))
  | some keys =>
    let (next, fragment) ← get (Record.seal keys .handshake first)
    let (_, wire) ← get (Record.seal next .alert alert)
    return fragment ++ wire

private def interruptedAlerts (client : Client.State) (server : Server.State) : IO Unit := do
  let clientType := match client.phase with
    | .connected => Handshake.keyUpdateType
    | .waitingEncryptedExtensions => Handshake.encryptedExtensionsType
    | _ => Handshake.serverHelloType
  let serverType := match server.phase with
    | .connected => Handshake.keyUpdateType
    | .waitingClientFinished => Handshake.certificateType
    | _ => Handshake.clientHelloType
  let toClient := interrupted client.readKeys? clientType
  let toServer := interrupted server.readKeys? serverType
  for (level, description) in [(2, 40), (1, 40), (2, 0), (2, 90)] do
    let alert := ByteArray.mk #[level, description]
    let .error c := Client.feedWithFailure client (← toClient alert)
      | throw (IO.userError "client missed fatal alert after fragment")
    let .error s := Server.feedWithFailure server (← toServer alert)
      | throw (IO.userError "server missed fatal alert after fragment")
    let .peerAlert cl cd := c.error | throw (IO.userError s!"client masked peer alert: {c.error}")
    let .peerAlert sl sd := s.error | throw (IO.userError s!"server masked peer alert: {s.error}")
    check (cl == level && cd == description && sl == level && sd == description &&
      c.error.fatalAlertDescription?.isNone && s.error.fatalAlertDescription?.isNone &&
      c.wireBytes.isEmpty && s.wireBytes.isEmpty) "peer alert changed or triggered a reply"
    terminal c.state s.state
  for alert in [ByteArray.mk #[1, 0], ⟨#[1, 90]⟩, ⟨#[2]⟩, ⟨#[2, 40, 0]⟩] do
    let .error .interleavedHandshake := Client.feed client (← toClient alert)
      | throw (IO.userError "client allowed an interleaved warning or malformed alert")
    let .error .interleavedHandshake := Server.feed server (← toServer alert)
      | throw (IO.userError "server allowed an interleaved warning or malformed alert")

private def cleanClose (client : Client.State) (server : Server.State) : IO Unit := do
  truncation client server
  let c ← get (Client.closeNotify client)
  let s ← get (Server.closeNotify server)
  truncation c.state s.state
  for (client, server) in [(client, server), (c.state, s.state)] do
    let cRead ← get (Client.feed client s.wireBytes)
    let sRead ← get (Server.feed server c.wireBytes)
    get (Client.receiveEOF cRead.state)
    get (Server.receiveEOF sRead.state)

private def tlv (tag : DER.Tag) (body : ByteArray) : ByteArray :=
  DER.encodeHeader tag body.size ++ body

/-- Reissue the fixture's Ed25519 client leaf with a large noncritical private
extension. All chain and possession checks remain active at the byte limit. -/
private def largeLeaf (leaf signer : ByteArray) (bodySize : Nat := 1048576) : IO ByteArray := do
  let fields ← get (DER.decodeAll (← get (DER.decode leaf)).contents)
  let tbs ← get (DER.decodeAll fields[0]!.contents)
  let extensions ← get (DER.decode tbs.back!.contents)
  let head := tbs.pop.foldl (fun out field => out ++ field.encoded) ByteArray.empty
  let issue := fun n =>
    let padding := tlv .octetString (Record.zeroBytes n)
    let ext := tlv .sequence (tlv .objectIdentifier ⟨#[42, 3, 4, 5]⟩ ++ tlv .octetString padding)
    let amended := tlv tbs.back!.tag (tlv .sequence (extensions.contents ++ ext))
    let signed := tlv .sequence (head ++ amended)
    let signature := HaclStar.Signature.ed25519Sign signer signed
    tlv .sequence (signed ++ fields[1]!.encoded ++ tlv .bitString (ByteArray.mk #[0] ++ signature))
  -- Match the DER length widths at the requested size.
  let overhead := (issue bodySize).size - bodySize
  let leaf := issue (bodySize - 9 - overhead)
  check ((← get (Handshake.encodeCertificate #[leaf])).body.size == bodySize)
    "fixture missed target Certificate body size"
  pure leaf

/-- A single Ed25519 leaf with a SHA-256 PSK costs 62 extra bytes in the
ticket plaintext (20 header, 33 PSK, 1 flag, 8 lengths/counts). Check the
exact provider bound and one byte over it in complete request-only handshakes. -/
private def requestedTicketLimit (config : Server.Config) (policy : Server.ClientAuthPolicy)
    (clientLeaf signer clientSeed : ByteArray) : IO Unit := do
  let ring : SessionTicket.KeyRing := {keys := #[⟨bytes 4 5, bytes 32 6⟩]}
  for extra in [0, 1] do
    -- The Certificate body adds nine bytes of framing around the DER.
    let leaf ← largeLeaf clientLeaf signer (HaclStar.AesGcm.maxPlaintextBytes - 62 + 9 + extra)
    let identity ← get (Identity.create #[leaf] clientSeed .clientAuth policy.now true)
    let tickets := SessionTicket.authenticatedConfig ring (bytes 12 extra.toUInt8) (bytes 4 7)
      (policy.now * 1_000_000_000)
    let server := Server.start {config with
      clientAuth := none, requestClientCertificate := true, ticketConfig := some tickets}
    let hello ← get (Client.start {
      clientRandom := bytes 32 1, x25519Private := bytes 32 2, identity := some identity
      cipherSuites := #[.aes128GcmSha256]
      peerAuth := some {trustStore := policy.trustStore, now := policy.now, hostname := "localhost"} })
    let flight ← get (Server.feed server hello.wireBytes)
    let response ← get (Client.feed hello.state flight.wireBytes)
    let done ← get (Server.feed flight.state response.wireBytes)
    check (done.state.connected && done.state.peerIdentity == some {certificates := #[leaf]} &&
      done.state.pendingRequestedTicket.isNone && done.state.pendingPeerIdentity.isNone)
      "ticket size changed the accepted request-only identity or retained pending state"
    if extra == 1 then
      check (done.wireBytes.isEmpty && done.state.writeKeys? == flight.state.writeKeys?)
        "oversized identity emitted a ticket or consumed an application nonce"
    let data ← get (Server.sealApplication done.state "after Finished".toUTF8)
    let received ← get (Client.feed response.state (done.wireBytes ++ data.wireBytes))
    check (received.plaintext == "after Finished".toUTF8 && received.state.receivedTickets.size == 1 - extra)
      "ticket size boundary broke application traffic or ticket emission"
    if extra == 0 then
      let ticket := received.state.receivedTickets[0]!.ticket
      check (ticket.size == HaclStar.AesGcm.maxPlaintextBytes + 32 &&
        (tickets.open ticket).any (·.peerCertificates == #[leaf]))
        "maximum-size session ticket did not preserve the peer certificate"

/-- The wire format permits an empty signature. A malformed length still
fails parsing, whereas an empty Ed25519 signature reaches verification. -/
private def certificateVerifyAlerts (client : Client.State) (server : Server.State)
    (serverChain : Array ByteArray) (clientLeaf : ByteArray) : IO Unit := do
  let extensions ← get Handshake.encodeEncryptedExtensions
  let serverCert ← get (Handshake.encodeCertificate serverChain)
  let clientCert ← get (Handshake.encodeClientCertificate #[clientLeaf])
  for (body, code) in [(ByteArray.mk #[8,7,0,0], 51), (ByteArray.mk #[8,7,0,1], 50)] do
    let verify ← get (Handshake.frame Handshake.certificateVerifyType body)
    let (_, toClient) ← get (Record.seal client.readKeys?.get! .handshake
      (extensions.encoded ++ serverCert.encoded ++ verify.encoded))
    let (_, toServer) ← get (Record.seal server.readKeys?.get! .handshake
      (clientCert.encoded ++ verify.encoded))
    let .error c := Client.feedWithFailure client toClient
      | throw (IO.userError "client accepted invalid CertificateVerify")
    let .error s := Server.feedWithFailure server toServer
      | throw (IO.userError "server accepted invalid CertificateVerify")
    check (c.error.fatalAlertDescription? == some code && s.error.fatalAlertDescription? == some code)
      s!"wrong CertificateVerify alert, expected {code}, got {c.error} and {s.error}"
    if code == 51 then
      check ((c.error matches .certificateVerifyFailed) && (s.error matches .clientCertificateVerifyFailed))
        "empty signature bypassed verification"
    let clientAlert ← get (Client.sealFatalAlert c.state c.error.fatalAlertDescription?.get!)
    let serverAlert ← get (Server.sealFailureAlert s.state s.error)
    for (wire, keys) in [(clientAlert.wireBytes, server.readKeys?), (serverAlert.wireBytes, server.writeKeys?)] do
      let (_, records) ← get (({} : Record.Decoder).feed wire)
      let (_, plain) ← get (Record.open keys.get! records[0]!)
      check (records.size == 1 && plain.contentType == .alert && plain.fragment == ByteArray.mk #[2,code])
        "wrong protected CertificateVerify alert"

/-- Reuse the same test read epoch for both parsers. Inspect the representation
at each byte so copying the growing prefix would fail deterministically. -/
private def tinyFragments (client : Client.State) (server : Server.State) (leaf : ByteArray) :
    IO Unit := do
  let msg ← get (Handshake.encodeCertificate #[leaf])
  let mut keys := server.readKeys?.get!
  let mut c := {client with phase := Client.Phase.waitingCertificate, readKeys? := some keys}
  let mut s := server
  for i in [:msg.encoded.size] do
    let (next, wire) ← get (Record.seal keys .handshake ⟨#[msg.encoded[i]!]⟩)
    keys := next
    c := (← get (Client.feed c wire)).state
    s := (← get (Server.feed s wire)).state
    if i + 1 < msg.encoded.size then
      check (c.handshakeBuffer.front.size ≤ 4 && s.handshakeBuffer.front.size ≤ 4 &&
        c.handshakeBuffer.size == i + 1 && s.handshakeBuffer.size == i + 1)
        "incomplete Certificate flattened or lost a fragment"
  check (c.handshakeBuffer.isEmpty && s.handshakeBuffer.isEmpty &&
    c.phase == .waitingCertificateVerify && s.clientCertificateReceived &&
    c.peerCertificates[0]!.encoded == leaf && s.pendingClientCertificates[0]!.encoded == leaf &&
    c.transcript == client.transcript ++ msg.encoded && s.transcript == server.transcript ++ msg.encoded)
    "fragmented Certificate did not complete in wire order"

private def certificateCount (state : Server.State) (policy : Server.ClientAuthPolicy) : IO Unit := do
  -- A malformed second entry must never be decoded once the first exhausts
  -- the count budget. With room for two, its truncation must be diagnosed.
  let msg ← get (Handshake.frame Handshake.certificateType ⟨#[0, 0, 0, 7, 0, 0, 1, 1, 0, 0, 255]⟩)
  let (_, wire) ← get (Record.seal state.readKeys?.get! .handshake msg.encoded)
  let limited := {state with clientAuth := some {policy with maximumCertificates := 1}}
  let .error .badClientCertificate := Server.feed limited wire
    | throw (IO.userError "server read beyond certificate entry budget")
  let .error (.handshakeCodec _) := Server.feed state wire
    | throw (IO.userError "server did not detect truncated second entry within budget")

private def announcedLimit (state : Server.State) (limit : Nat) : IO Unit := do
  let header := ByteArray.mk #[Handshake.certificateType] ++ (← get (Handshake.encodeLength24 (limit + 1)))
  let (_, wire) ← get (Record.seal state.readKeys?.get! .handshake header)
  let .error (.handshakeTooLarge announced maximum) := Server.feed state wire
    | throw (IO.userError "server buffered oversized certificate body")
  check (announced == limit + 1 && maximum == limit) "wrong server certificate budget"

private def key (path : String) : IO ByteArray := do
  let .ed25519 seed ← get (PrivateKey.decodePEM (← IO.FS.readFile path))
    | throw (IO.userError "expected Ed25519 test key")
  pure seed

private def certificate (path : String) : IO ByteArray := do
  let chain ← get (PEM.decodeCertificates (← IO.FS.readFile path))
  pure chain[0]!

/-- A complete Certificate may precede a bad record header in the same read.
Retain the outgoing flight and its write epoch, but no unverified identity. -/
private def trailingFraming (server : Server.State) (hello : Client.Output)
    (flight : Server.Output) (leaf : ByteArray) : IO Unit := do
  let message ← get (Handshake.encodeCertificate #[leaf])
  let (_, wire) ← get (Record.seal flight.state.readKeys?.get! .handshake message.encoded)
  let before ← get (Server.feed flight.state wire)
  let pending := before.state
  check (pending.pendingRequestedTicket.isSome && pending.pendingPeerIdentity.isSome &&
    pending.pendingPeerLeaf.isSome && pending.expectedClientFinished?.isSome &&
    pending.clientApplicationKeys?.isSome && pending.clientHandshakeSecret?.isSome)
    "missing pending client authentication state before framing error"
  let bad := ByteArray.mk #[99, 3, 3, 0, 0]
  let .error failed := Server.feedWithFailure server (hello.wireBytes ++ wire ++ bad)
    | throw (IO.userError "server ignored malformed header after Certificate")
  check ((failed.error matches .recordLayer (.unsupportedContentType 99)) &&
    failed.wireBytes == flight.wireBytes && !failed.wireBytes.isEmpty &&
    failed.state.writeKeys? == pending.writeKeys? && failed.state.writeKeys?.isSome)
    "framing error lost committed flight or active write keys"
  check (failed.state.pendingRequestedTicket.isNone && failed.state.pendingPeerIdentity.isNone &&
    failed.state.pendingPeerLeaf.isNone && failed.state.expectedClientFinished?.isNone &&
    failed.state.clientApplicationKeys?.isNone && failed.state.clientHandshakeSecret?.isNone)
    "framing error retained pending client authentication state"

private def retryAndSigningFailure (hello : Client.Output) (initial : Server.State)
    (serverHello : Handshake.Message) (reader : Client.State) : IO Unit := do
  let message ← get (Handshake.decode hello.state.transcript)
  let parsed ← get (Handshake.parseClientHello message)
  let server := {initial with retryCookie := some ⟨#[1]⟩}
  let (_, retryWire) ← get (Server.sendHelloRetryRequest server message parsed .x25519)
  let (_, retryRecords) ← get (({} : Record.Decoder).feed retryWire)
  let retry ← get (Handshake.decode retryRecords[0]!.fragment)
  discard <| get (Client.acceptHelloRetryRequest hello.state retry)
  check hello.state.terminate.initialHello?.isNone "client retained original offer on fatal closure"
  let .error .connectionClosed := Client.acceptHelloRetryRequest hello.state.terminate retry
    | throw (IO.userError "fatal client retried a ClientHello")
  let .error .connectionClosed := Server.sendHelloRetryRequest server.terminate message parsed .x25519
    | throw (IO.userError "fatal server sent HelloRetryRequest")

  -- An invalid signing key fails after ServerHello. The peer must still
  -- authenticate the alert immediately following the protected prefix.
  let extensions ← get Handshake.encodeEncryptedExtensions
  let .error (.signingFlightFailed prefixFlight) := Server.signClientFlight initial parsed
      (.ed25519 .empty) .ed25519 .empty reader.readKeys?.get! serverHello extensions.encoded
    | throw (IO.userError "expected failed signing flight")
  let failed := Server.failureFromError initial (.signingFlightFailed prefixFlight) .empty
  check (failed.state.fatalClosed && !failed.state.peerClosed && failed.state.signingKey.isNone &&
    !failed.wireBytes.isEmpty) "signing failure fabricated peer closure or retained signing key"
  let .error .unexpectedEOF := Server.receiveEOF failed.state
    | throw (IO.userError "signing failure masked truncation")
  let .error .connectionClosed := Server.feed failed.state .empty
    | throw (IO.userError "server continued after signing failure")
  let alert ← get (Server.sealFailureAlert failed.state failed.error)
  check (alert.state.writeKeys?.isNone && !(Server.sealFailureAlert alert.state failed.error).isOk)
    "signing failure allowed a second fatal alert"
  let .error (.peerAlert 2 80) := Client.feed hello.state (failed.wireBytes ++ alert.wireBytes)
    | throw (IO.userError "client could not authenticate signing failure alert")

def main (args : List String) : IO Unit := do
  let [rootPath, rootKey, clientPath, clientKey, serverPath, serverKey] := args
    | throw (IO.userError "expected identity fixtures")
  let root ← get (Certificate.decode (← certificate rootPath))
  let now := root.tbsCertificate.validity.notBefore.unixSeconds + 3600
  let trust : Chain.TrustStore := { anchors := #[root] }
  let clientLeaf ← certificate clientPath
  let signer ← key rootKey
  let clientSeed ← key clientKey
  let leaf ← largeLeaf clientLeaf signer
  let identity ← get (Identity.create #[leaf] clientSeed .clientAuth now true)
  let policy : Server.ClientAuthPolicy := { trustStore := trust, now }
  let config : Server.Config := {
    serverRandom := bytes 32 3, x25519Private := bytes 32 4
    certificateChain := #[← certificate serverPath], signingKey := .ed25519 (← key serverKey)
    clientAuth := some policy }
  let initial := Server.start config
  let hello ← get (Client.start {
    clientRandom := bytes 32 1, x25519Private := bytes 32 2, identity := some identity
    peerAuth := some {trustStore := trust, now, hostname := "localhost"} })
  let flight ← get (Server.feed initial hello.wireBytes)
  handshakeLimits hello initial flight
  requestedTicketLimit config policy clientLeaf signer clientSeed
  tinyFragments hello.state flight.state (← largeLeaf clientLeaf signer 70000)
  certificateCount flight.state policy
  interruptedAlerts hello.state initial
  let (_, records) ← get (({} : Record.Decoder).feed flight.wireBytes)
  let reader ← get (Client.feed hello.state records[0]!.encode)
  certificateVerifyAlerts reader.state flight.state config.certificateChain clientLeaf
  interruptedAlerts reader.state flight.state
  retryAndSigningFailure hello initial (← get (Handshake.decode records[0]!.fragment)) reader.state
  fatalAlerts hello.state initial
  announcedLimit flight.state 1048576
  announcedLimit { flight.state with clientAuth := some {policy with maximumCertificateBytes := 300000} } 300000
  announcedLimit { flight.state with clientAuth := some {policy with maximumCertificateBytes := 2000000} } 1048576
  let requesting := Server.start {config with
    clientAuth := none, requestClientCertificate := true, ticketConfig := some default}
  let request ← get (Server.feed requesting hello.wireBytes)
  trailingFraming requesting hello request clientLeaf
  announcedLimit request.state 262144
  let response ← get (Client.feed hello.state flight.wireBytes)
  let finished ← get (Server.feed flight.state response.wireBytes)
  check (response.state.connected && finished.state.connected && finished.state.clientCertificateVerified &&
    finished.state.peerCertificates[0]!.encoded == leaf) "1 MiB authenticated client certificate failed"
  -- Exclude budget exhaustion as a reason to reject this out-of-window CCS.
  check (!Record.handshakeControlLimitReached response.state.compatibilityCCS response.state.userCanceledAlerts &&
    !Record.handshakeControlLimitReached finished.state.compatibilityCCS finished.state.userCanceledAlerts)
    "post-Finished CCS test requires unspent control budgets"
  let ccs ← get (Record.encodePlaintext .changeCipherSpec ⟨#[1]⟩)
  rejected response.state finished.state ccs ccs "CCS after Finished"
  protectedLimits response.state finished.state
  interruptedAlerts response.state finished.state
  fatalAlerts response.state finished.state
  cleanClose response.state finished.state
