module

import Std.Sync.Channel
import HaclStar.TCP
import all Tls.Runtime

open Tls

private def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def fails (part : String) (action : IO α) : IO Unit := do
  match ← action.toBaseIO with
  | .error error => check (error.toString.contains part) s!"expected {part}, got {error}"
  | .ok _ => throw (IO.userError s!"expected {part}")

private def join (task : Task (Except IO.Error α)) : IO α := do
  match task.get with
  | .error error => throw error
  | .ok value => return value

/-- Bound the negative cases so a locking regression points to the blocked
operation instead of hanging the entire test process. -/
private def awaitTask (task : Task α) (message : String) : IO Unit := do
  for _ in [:500] do
    if ← IO.hasFinished task then return
    IO.sleep 5
  throw (IO.userError message)

private def fixture (path : String) : IO ByteArray := do
  let path := "Test/Fixtures/" ++ path
  IO.FS.readBinFile (if ← System.FilePath.pathExists path then path else "../tls13-lean+/" ++ path)

private def certificate (path : String) : IO TLS13.X509.Certificate := do
  let some pem := String.fromUTF8? (← fixture path) | throw (IO.userError "PEM")
  let #[der] ← IO.ofExcept (TLS13.X509.PEM.decodeCertificates pem)
    | throw (IO.userError "expected one certificate")
  IO.ofExcept (TLS13.X509.Certificate.decode der)

private structure Hosts where
  a : Identity
  b : Identity
  trustStore : TLS13.X509.Chain.TrustStore
  now : Int

/-- The two DNS leaves were issued by Fixtures/Identity/root.pem for these
public test keys. Host A uses the P-384 scalar from Fixtures/ECDSA. -/
private def hosts : IO Hosts := do
  let a ← certificate "Runtime/a.pem"
  let b ← certificate "Runtime/b.pem"
  let now := b.tbsCertificate.validity.notBefore.unixSeconds + 3600
  let scalar := (ByteArray.mk (Array.replicate 47 0)).push 1
  let key := (← fixture "Identity/server-key.der").extract 16 48
  return {
    a := ← IO.ofExcept (Identity.createWithKey #[a.encoded] (.p384 scalar) .serverAuth now true)
    b := ← IO.ofExcept (Identity.create #[b.encoded] key .serverAuth now true)
    trustStore := {anchors := #[← certificate "Identity/root.pem"]}
    now }

private def Hosts.policy (h : Hosts) (hostname : String) : Client.PeerAuthPolicy :=
  {trustStore := h.trustStore, now := h.now, hostname, requireExplicitPurpose := true}

private def Hosts.resolve (h : Hosts) (hello : Handshake.ClientHello) : IO Identity := do
  match hello.serverName with
  | some "a.example" => return h.a
  | some "b.example" => return h.b
  | _ => throw (IO.userError "unknown SNI")

private abbrev Pipe := Std.Channel.Sync (Option ByteArray)

private inductive Fault where
  | normal
  | hold
  | flipTag
  | shortWrite
  | blockSend (started release : IO.Promise Unit)
  | stall (started interrupted : IO.Promise Unit)

private structure Endpoint where
  transport : Tls.IO.Transport
  count : IO.Ref Nat
  cleanups : IO.Ref Nat
  fault : IO.Ref Fault
  receiving : IO.Ref (Option (IO.Promise Unit))

/-- Two unbounded pipes. Fragment every TLS header, allow coalescing adjacent
records, and model a failure after the transport has consumed a prefix. -/
private def endpoint (input output : Pipe) : IO Endpoint := do
  let count ← IO.mkRef 0
  let cleanups ← IO.mkRef 0
  let fault ← IO.mkRef Fault.normal
  let closed ← IO.Promise.new
  let held ← IO.mkRef ByteArray.empty
  let receiving ← IO.mkRef (none : Option (IO.Promise Unit))
  let transport : Tls.IO.Transport := {
    recv := fun size => do
      if let some started ← receiving.swap none then started.resolve ()
      let data ← input.recv
      check (data.all (·.size ≤ size.toNat)) "test transport overflow"
      return data
    send := fun bytes => do
      count.modify (· + 1)
      let data := (← held.swap .empty) ++ bytes
      let data ← match ← fault.swap .normal with
        | .normal => pure data
        | .blockSend started release => do
          started.resolve ()
          discard <| IO.wait release.result?
          pure data
        | .stall started interrupted => do
          started.resolve ()
          discard <| IO.wait closed.result?
          interrupted.resolve ()
          throw (IO.userError "transport closed while sending")
        | .hold => held.set data *> pure ByteArray.empty
        | .flipTag =>
          let last := data.size - 1
          pure (data.set! last (data[last]! ^^^ 1))
        | .shortWrite => do
          output.send (some (data.extract 0 7))
          throw (IO.userError "injected short write")
      unless data.isEmpty do
        output.send (some (data.extract 0 2))
        for offset in [2:data.size:16384] do
          output.send (some (data.extract offset (offset + 16384)))
    shutdownWrite := output.send none
    close := do
      cleanups.modify (· + 1)
      closed.resolve ()
      input.send none
      output.send none }
  return {transport, count, cleanups, fault, receiving}

private def endpoints : IO (Endpoint × Endpoint) := do
  let a ← Std.Channel.Sync.new
  let b ← Std.Channel.Sync.new
  return (← endpoint a b, ← endpoint b a)

private structure Pair where
  client : Tls.IO.ClientConnection
  server : Tls.IO.ServerConnection
  c : Endpoint
  s : Endpoint

private def key (id : UInt8) : SessionTicket.TicketKey :=
  {keyId := ⟨#[0, 0, 0, id]⟩, secret := ⟨Array.replicate 32 id⟩}

private def pair (h : Hosts) (hostname : String := "b.example")
    (ticket : Option Client.ResumptionTicket := none)
    (ring : Option SessionTicket.KeyRing := none)
    (retry : Bool := false) (threshold : Option Nat := none) : IO Pair := do
  let (c, s) ← endpoints
  let task ← IO.asTask (prio := .dedicated) do
    Tls.IO.accept s.transport fun hello => do
      check (hello.alpnProtocols == #["http/1.1", "h2"]) "ALPN unavailable during routing"
      return {
        identity := ← h.resolve hello
        alpnProtocols := ["h2", "http/1.1"]
        ticketKeys? := ring
        rekeyThreshold := threshold }
  let client ← Tls.IO.connect c.transport (h.policy hostname) {
    alpnProtocols := #["http/1.1", "h2"]
    cipherSuites := #[.aes256GcmSha384]
    initialKeyShareGroups := if retry then some #[] else none
    resumptionTicket := ticket
    rekeyThreshold := threshold }
  let server ← join task
  let some path ← client.verifiedPeerChain? | throw (IO.userError "missing server verification")
  let expected := if hostname == "a.example" then h.a else h.b
  check (path.leaf.encoded == expected.certificateChain[0]!) "wrong SNI certificate"
  check (← server.verifiedPeerChain?).isNone "unexpected client authentication"
  check ((← client.alpnSelected) == some "h2" && (← server.alpnSelected) == some "h2") "ALPN"
  return {client, server, c, s}

private def Pair.exporter (pair : Pair) : IO ByteArray := do
  let context := some (ByteArray.mk #[0, 255, 0])
  let client ← pair.client.exportKeyingMaterial "EXPORTER-runtime-test" 48 context
  let server ← pair.server.exportKeyingMaterial "EXPORTER-runtime-test" 48 context
  check (client.size == 48 && client == server) "TLS exporter mismatch"
  return client

private def Pair.finish (pair : Pair) : IO Unit := do
  pair.client.close
  pair.client.close
  fails "closed" (pair.client.write "late".toUTF8)
  check (← pair.server.read).isNone "server missing close_notify"
  pair.server.write "last".toUTF8
  pair.server.close
  check ((← pair.client.read 2) == some "la".toUTF8) "local close lost read side"
  check ((← pair.client.read) == some "st".toUTF8) "lost buffered tail"
  check (← pair.client.read).isNone "client missing close_notify"
  check (← pair.client.read).isNone "clean EOF must be stable"
  fails "closed" (pair.server.exportKeyingMaterial "EXPORTER-closed" 16)

/-- Inject a zero-byte completion before every fragment, including the
ClientHello, handshake flights and application records in both directions. -/
private def noProgress (t : Tls.IO.Transport) : IO Tls.IO.Transport := do
  let empty ← IO.mkRef true
  return {t with recv := fun n => do
    if ← empty.modifyGet (fun b => (b, !b)) then return some .empty
    t.recv n}

private def checkNoProgressAndCleanup (h : Hosts) : IO Unit := do
  let (c, s) ← endpoints
  let accept ← IO.asTask (prio := .dedicated) do
    Tls.IO.accept (← noProgress s.transport) fun _ => pure {identity := h.b}
  let client ← Tls.IO.connect (← noProgress c.transport) (h.policy "b.example")
  let server ← join accept
  client.write "hello".toUTF8
  check ((← server.read) == some "hello".toUTF8) "empty read lost application data"
  client.close
  check (← server.read).isNone "server did not observe close_notify"
  check ((← c.cleanups.get) == 0 && (← s.cleanups.get) == 0) "half-close released transport"
  -- Deliver application data and close_notify in the same feed. Cleanup
  -- must run as soon as both halves close, even with unread plaintext.
  s.fault.set .hold
  server.write "tail".toUTF8
  server.close
  check ((← s.cleanups.get) == 1) "closing the write half last did not release transport"
  check ((← client.read 1) == some "t".toUTF8) "coalesced record lost its prefix"
  check ((← c.cleanups.get) == 1) "closing the read half last did not release transport"
  check ((← client.read) == some "ail".toUTF8) "cleanup discarded buffered plaintext"
  for _ in [:2] do
    client.close
    server.close
    check ((← client.read).isNone && (← server.read).isNone) "unstable EOF after cleanup"
  check ((← c.cleanups.get) == 1 && (← s.cleanups.get) == 1) "repeated cleanup"

  let p ← pair h
  let started ← IO.Promise.new
  let release ← IO.Promise.new
  p.c.fault.set (.blockSend started release)
  let closing ← IO.asTask (prio := .dedicated) p.client.close
  try
    awaitTask started.result? "close_notify send never started"
    p.server.close
    check (← p.client.read).isNone "missing simultaneous close_notify"
    check ((← p.c.cleanups.get) == 0) "cleanup interrupted an in-flight close_notify"
  finally release.resolve ()
  join closing
  check (← p.server.read).isNone "close_notify was not delivered after unblocking"
  check ((← p.c.cleanups.get) == 1 && (← p.s.cleanups.get) == 1) "simultaneous close cleanup"

private def checkAuthentication (h : Hosts) : IO Unit := do
  let (c, s) ← endpoints
  let task ← IO.asTask (prio := .dedicated) do
    Tls.IO.accept s.transport fun hello => do return {identity := ← h.resolve hello}
  fails "hostname" (Tls.IO.connect c.transport (h.policy "b.example") {
    serverName := some "a.example" })
  fails "alert" (join task)
  check ((← c.count.get) == 2) "hostname failure must send a fatal alert"
  let leaf ← certificate "Identity/client.pem"
  let seed := (← fixture "Identity/client-key.der").extract 16 48
  let clientOnly ← IO.ofExcept (Identity.create #[leaf.encoded] seed .clientAuth h.now true)
  let (c, s) ← endpoints
  let task ← IO.asTask (prio := .dedicated) do
    Tls.IO.accept s.transport fun _ => pure {identity := clientOnly}
  fails "alert" (Tls.IO.connect c.transport (h.policy "b.example"))
  fails "wrong certificate purpose" (join task)

  -- The routed listener must reject a missing client offer or an empty server list.
  for (protocols, offers) in [(["h2"], #[]), ([], #["h2"])] do
    let (c, s) ← endpoints
    let task ← IO.asTask (prio := .dedicated) do
      Tls.IO.accept s.transport fun _ => pure {
        identity := h.a, alpnProtocols := protocols, requireAlpn := true
        clientAuth := some {trustStore := h.trustStore, now := h.now} }
    fails "description 120" (Tls.IO.connect c.transport (h.policy "a.example") {
      identity := some clientOnly, alpnProtocols := offers })
    fails "no supported application protocol" (join task)
    check ((← c.count.get) == 1 && (← s.count.get) == 1)
      "expected only ClientHello and the ALPN rejection alert"

  -- Strict mTLS checks the client certificate on every connection, even
  -- when the listener has ticket keys for other authentication policies.
  let (c, s) ← endpoints
  let task ← IO.asTask (prio := .dedicated) do
    Tls.IO.accept s.transport fun _ => pure {
      identity := h.a, clientAuth := some {trustStore := h.trustStore, now := h.now}
      ticketKeys? := some {keys := #[key 1]} }
  let client ← Tls.IO.connect c.transport (h.policy "a.example") {identity := some clientOnly}
  let server ← join task
  let some verified ← server.verifiedPeerChain? | throw (IO.userError "missing verified client")
  check (verified.leaf.encoded == leaf.encoded) "wrong client certificate"
  let pair : Pair := {client, server, c, s}
  discard pair.exporter
  server.write "ready".toUTF8
  check ((← client.read) == some "ready".toUTF8) "mTLS data"
  check (← client.exportResumptionTickets).isEmpty "issued a strict mTLS ticket"
  pair.finish

private def checkRoutingFailures : IO Unit := do
  let reject := fun (_ : Handshake.ClientHello) => throw (IO.userError "unexpected routing")
  for (fragmented, description) in [(false, 40), (false, 90), (true, 40), (true, 90)] do
    let (c, s) ← endpoints
    if fragmented then
      c.transport.send (← IO.ofExcept (Record.encodePlaintext .handshake ⟨#[Handshake.clientHelloType]⟩))
    c.transport.send (← IO.ofExcept (Record.encodePlaintext .alert ⟨#[2, description]⟩))
    c.transport.shutdownWrite
    fails "peer alert" (Tls.IO.accept s.transport reject)
    check ((← s.count.get) == 0) "answered a peer alert during routing"
  let nonfinal := Handshake.clientHelloBody ⟨Array.replicate 32 0⟩ .empty [0x1301]
    [⟨Handshake.preSharedKeyExtension, .empty⟩, ⟨Handshake.paddingExtension, .empty⟩]
  for (body, description) in [(nonfinal, 47), (ByteArray.empty, 50)] do
    let (c, s) ← endpoints
    let message ← IO.ofExcept (Handshake.frame Handshake.clientHelloType body)
    c.transport.send (← IO.ofExcept (Record.encodePlaintext .handshake message.encoded))
    c.transport.shutdownWrite
    fails "TLS server" (Tls.IO.accept s.transport reject)
    let some head ← c.transport.recv 2 | throw (IO.userError "missing routing alert")
    let some tail ← c.transport.recv 5 | throw (IO.userError "truncated routing alert")
    check ((← s.count.get) == 1 && head ++ tail == ByteArray.mk #[21,3,3,0,2,2,description])
      "pre-routing alert description or legacy_record_version"
  let (c, s) ← endpoints
  c.transport.send (← IO.ofExcept (Record.encodePlaintext .handshake ⟨#[1, 1, 0, 1]⟩))
  fails "exceeds maximum" (Tls.IO.accept s.transport reject)
  check ((← s.count.get) == 1) "missing alert for oversized ClientHello"

private def checkUpdates (h : Hosts) : IO Unit := do
  let p ← pair h "a.example" (threshold := some 1)
  let before ← p.exporter
  fails "invalid" (p.client.exportKeyingMaterial "" 16)
  let data := ByteArray.mk (Array.replicate 32769 0x6a)
  let sent ← p.c.count.get
  p.client.write data
  check ((← p.c.count.get) == sent + 5) "expected 3 data records and 2 proactive updates"
  let mut got := ByteArray.empty
  while got.size < data.size do
    let some bytes ← p.server.read 1023 | throw (IO.userError "early close")
    check (0 < bytes.size && bytes.size ≤ 1023) "read size bound"
    got := got ++ bytes
  check (got == data) "application data changed across proactive updates"
  let sent ← p.s.count.get
  p.client.requestKeyUpdate true
  fails "already pending" (p.client.requestKeyUpdate true)
  p.client.write "ping".toUTF8
  check ((← p.server.read) == some "ping".toUTF8) "manual update"
  check ((← p.s.count.get) == sent + 1) "missing reciprocal update"
  p.server.requestKeyUpdate
  p.server.write "pong".toUTF8
  check ((← p.client.read) == some "pong".toUTF8) "server update"
  check ((← p.exporter) == before) "key update changed exporter"
  p.finish

private def checkBlockedSend (h : Hosts) : IO Unit := do
  let p ← pair h
  let started ← IO.Promise.new
  let release ← IO.Promise.new
  let sent ← p.c.count.get
  p.c.fault.set (.blockSend started release)
  let writer ← IO.asTask (prio := .dedicated) (p.client.write "first".toUTF8)
  try
    awaitTask started.result? "send did not start"
    let reader ← IO.asTask (prio := .dedicated) p.client.read
    p.server.requestKeyUpdate true
    p.server.write "inbound".toUTF8
    awaitTask reader "read stalled behind a blocked send"
    check ((← join reader) == some "inbound".toUTF8) "blocked send lost inbound data"
    check (!(← IO.hasFinished writer)) "send unexpectedly completed"
  finally
    release.resolve ()
  join writer
  check ((← p.c.count.get) == sent + 2) "writer stranded the queued KeyUpdate"
  -- The reply was sealed after the blocked record and must precede the
  -- next application record, which already uses the new write keys.
  p.client.write "second".toUTF8
  check ((← p.server.read) == some "first".toUTF8) "reply overtook in-flight ciphertext"
  check ((← p.server.read) == some "second".toUTF8) "queued KeyUpdate lost or reordered"
  p.finish

private def checkAbortWakesReader (h : Hosts) : IO Unit := do
  let p ← pair h
  let started ← IO.Promise.new
  p.c.receiving.set (some started)
  let reader ← IO.asTask (prio := .dedicated) p.client.read
  awaitTask started.result? "receive did not start"
  p.c.fault.set .shortWrite
  fails "short write" (p.client.write "broken".toUTF8)
  awaitTask reader "failed write did not wake the blocked receive"
  fails "invalidated" (join reader)
  fails "invalidated" p.client.read
  fails "invalidated" p.client.resumed

private def checkConcurrent (h : Hosts) : IO Unit := do
  let p ← pair h (threshold := some 3)
  let started ← IO.Promise.new
  p.s.receiving.set (some started)
  let blocked ← IO.asTask (prio := .dedicated) p.server.read
  discard <| IO.wait started.result?
  p.server.write "opposite direction".toUTF8
  check ((← p.client.read) == some "opposite direction".toUTF8) "read blocked independent write"
  let tasks ← (List.range 24).mapM fun i => IO.asTask <| p.client.write ⟨#[i.toUInt8]⟩
  for task in tasks do join task
  let mut seen := #[]
  for i in [:24] do
    let some bytes ← (if i == 0 then join blocked else p.server.read)
      | throw (IO.userError "concurrent close")
    check (bytes.size == 1 && !seen.contains bytes[0]! && bytes[0]! < 24) "lost or repeated write"
    seen := seen.push bytes[0]!
  p.finish

private def checkTickets (h : Hosts) : IO Unit := do
  let p ← pair h "a.example" (ring := some {keys := #[key 1]})
  check (!(← p.client.resumed) && !(← p.server.resumed)) "unexpected initial resumption"
  let initial ← p.exporter
  p.server.write "ready".toUTF8
  check ((← p.client.read) == some "ready".toUTF8) "post-ticket application data"
  let #[ticket] ← p.client.exportResumptionTickets | throw (IO.userError "missing ticket")
  check (ticket.psk.size == 48 && !ticket.ticket.isEmpty) "invalid SHA-384 ticket"
  p.finish
  let rotated := some ({keys := #[key 2, key 1]} : SessionTicket.KeyRing)
  let (c, s) ← endpoints
  let task ← IO.asTask (prio := .dedicated) do
    Tls.IO.accept s.transport fun hello => do
      return {identity := ← h.resolve hello, ticketKeys? := rotated}
  let rejected := {h.policy "a.example" with trustStore := {anchors := #[]}}
  fails "trust" (Tls.IO.connect c.transport rejected {
    cipherSuites := #[.aes256GcmSha384], resumptionTicket := some ticket })
  fails "alert" (join task)
  let q ← pair h "a.example" (some ticket) rotated true
  check ((← q.client.resumed) && (← q.server.resumed)) "rotated ticket + HRR did not resume"
  check ((← q.exporter) != initial) "resumption reused exporter"
  q.client.write "resumed".toUTF8
  check ((← q.server.read) == some "resumed".toUTF8) "resumed application data"
  q.finish
  let expired := {ticket with receivedAtNanos := ticket.receivedAtNanos - 604801000000000}
  let r ← pair h "a.example" (some expired) rotated
  check (!(← r.client.resumed) && !(← r.server.resumed)) "expired PSK should fall back"
  r.finish

/-- Block the locally generated alert, or the committed reply immediately
before it. Only closing the transport releases this write. -/
private def checkStalledAlert (h : Hosts) : IO Unit := do
  for pending in [false, true] do
    let p ← pair h
    let started ← IO.Promise.new
    let interrupted ← IO.Promise.new
    let sent ← p.s.count.get
    p.s.fault.set (.stall started interrupted)
    if pending then
      p.c.fault.set .hold
      p.client.requestKeyUpdate true
    p.c.fault.set .flipTag
    p.client.write "corrupt".toUTF8
    let read ← IO.asTask p.server.read
    awaitTask started.result? "local fatal flush was never attempted"
    awaitTask read "backpressure prevented local fatal abort"
    fails "authentication" (join read)
    awaitTask interrupted.result? "fatal abort left the send blocked"
    fails "invalidated" p.server.read
    check ((← p.s.cleanups.get) == 1 && (← p.s.count.get) == sent + 1)
      "fatal timeout leaked the transport or retried a write"

private def checkFailures (h : Hosts) : IO Unit := do
  let p ← pair h
  p.s.transport.close
  fails "unexpectedEOF" p.client.read
  fails "invalidated" p.client.read
  fails "invalidated" (p.client.write ⟨#[1]⟩)
  fails "invalidated" p.client.verifiedPeerChain?

  let p ← pair h
  p.c.fault.set .shortWrite
  fails "short write" (p.client.write "abc".toUTF8)
  let sent ← p.c.count.get
  fails "invalidated" (p.client.write "retry".toUTF8)
  fails "invalidated" p.client.requestKeyUpdate
  fails "invalidated" p.client.close
  check ((← p.c.count.get) == sent) "retried failed ciphertext"
  fails "unexpectedEOF" p.server.read

  -- A reciprocal KeyUpdate commits first. The subsequent bad tag must cause
  -- an alert under the advanced keys, after those pending response bytes.
  let p ← pair h
  let replies ← p.s.count.get
  p.c.fault.set .hold
  p.client.requestKeyUpdate true
  p.c.fault.set .flipTag
  p.client.write "broken".toUTF8
  fails "authentication" p.server.read
  check ((← p.s.count.get) == replies + 2) "lost committed response or alert"
  fails "invalidated" (p.server.write "late".toUTF8)
  let sent ← p.c.count.get
  fails "alert" p.client.read
  check ((← p.c.count.get) == sent) "answered a peer alert"
  fails "invalidated" (p.client.exportKeyingMaterial "EXPORTER-failed" 16)

  -- A peer alert coalesced with a KeyUpdate must also discard the pending
  -- reciprocal response that the first record would otherwise trigger.
  let p ← pair h
  p.c.fault.set .hold
  p.client.requestKeyUpdate true
  p.s.fault.set .flipTag
  p.server.write "corrupt".toUTF8
  fails "authentication" p.client.read
  let sent ← p.s.count.get
  fails "alert" p.server.read
  check ((← p.s.count.get) == sent) "peer alert did not discard pending response"

private def tcpPair : IO (Std.Async.TCP.Socket.Client × Std.Async.TCP.Socket.Client) := do
  let listener ← Std.Async.TCP.Socket.Server.mk
  listener.bind (.v4 {addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := 0})
  listener.listen 1
  let client ← Std.Async.TCP.Socket.Client.mk
  (client.connect (← listener.getSockName)).block
  return (client, ← listener.accept.block)

private def checkTCPLifecycle : IO Unit := do
  let unconnected ← Std.Async.TCP.Socket.Client.mk
  if (← (Tls.IO.Transport.ofTCP unconnected).toBaseIO).isOk then
    throw (IO.userError "accepted an unconnected TCP socket")

  let (client, peer) ← tcpPair
  discard <| HaclStar.TCP.abortAction client.native
  for (sender, receiver) in [(client, peer), (peer, client)] do
    (sender.send ⟨#[42]⟩).block
    check ((← (receiver.recv? 1).block) == some ⟨#[42]⟩) "dropping TCP abort broke the connection"

  let tcp ← Tls.IO.Transport.ofTCP client
  let start ← IO.Promise.new
  let closers ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) do
    discard <| IO.wait start.result?
    tcp.close
  start.resolve ()
  for closer in closers do
    awaitTask closer "concurrent TCP close stalled"
    join closer
  let after ← IO.asTask (prio := .dedicated) do
    tcp.close
    fails "TLS transport closed" (tcp.recv 1)
    fails "TLS transport closed" (tcp.send ⟨#[1]⟩)
    fails "TLS transport closed" tcp.shutdownWrite
    check (← (peer.recv? 1).block).isNone "missing EOF after concurrent TCP close"
  awaitTask after "I/O blocked after TCP close"
  join after

private def loopback : IO (Tls.IO.Transport × Tls.IO.Transport) := do
  let (client, peer) ← tcpPair
  -- Upgrade immediately after a short pre-TLS read. The promise can wake
  -- this thread before libuv finishes updating the stream's flags.
  (peer.send ⟨#[1]⟩).block
  let some (.ok (some preface)) ← IO.wait (← client.native.recv? 16384).result?
    | throw (IO.userError "TCP preface read failed")
  check (preface == ByteArray.mk #[1]) "unexpected TCP preface"
  return (← Tls.IO.Transport.ofTCP client, ← Tls.IO.Transport.ofTCP peer)

/-- With one worker, blocking it on the read lock would prevent the first
reader's TCP completion from running, even after the peer sends data. -/
private def checkConcurrentTCP (h : Hosts) : IO Unit := do
  let (tcp, peer) ← loopback
  let receiving ← IO.mkRef (none : Option (IO.Promise Unit))
  let accept ← IO.asTask (prio := .dedicated) do
    Tls.IO.accept peer fun _ => pure {identity := h.b}
  let client ← Tls.IO.connect {tcp with recv := fun n => do
    if let some ready ← receiving.swap none then ready.resolve ()
    tcp.recv n} (h.policy "b.example") {groups := #[.x25519]}
  let server ← join accept
  let first ← IO.Promise.new
  receiving.set (some first)
  let reader ← IO.asTask (prio := .dedicated) (client.read 1)
  awaitTask first.result? "dedicated TCP reader never acquired the read lock"
  let second ← IO.Promise.new
  let queued ← IO.asTask do
    second.resolve ()
    client.read 1
  awaitTask second.result? "pooled TCP reader never started"
  -- Both writes need a pool worker while the two reads are outstanding.
  let writer ← IO.asTask (server.write ⟨#[1]⟩)
  let other ← IO.asTask (server.write ⟨#[2]⟩)
  for task in [writer, other] do
    awaitTask task "concurrent TCP write stalled"
    join task
  awaitTask reader "dedicated TCP read stalled"
  awaitTask queued "pooled TCP read stalled"
  let some a ← join reader | throw (IO.userError "early TCP EOF")
  let some b ← join queued | throw (IO.userError "early TCP EOF")
  check (a ++ b == ByteArray.mk #[1, 2] || a ++ b == ByteArray.mk #[2, 1])
    "concurrent TCP reads lost or repeated data"
  client.close
  check (← server.read).isNone "TCP server missing close_notify"
  server.close
  check (← client.read).isNone "TCP client missing close_notify"

/-- Drive a real peer only through Finished. It can then send an authenticated
fatal alert without reading a single byte of application data. -/
private def tcpPeer (peer : Tls.IO.Transport) (identity : Identity) : IO Server.State := do
  let mut state := Server.start {
    serverRandom := ← IO.getRandomBytes 32, x25519Private := ← IO.getRandomBytes 32
    certificateChain := identity.certificateChain, signingKey := identity.signingKey }
  while !state.connected do
    let some chunk ← peer.recv 16384 | throw (IO.userError "early TCP handshake EOF")
    let out ← IO.ofExcept (Server.feed state chunk)
    unless out.wireBytes.isEmpty do peer.send out.wireBytes
    state := out.state
  return state

/-- Start the producer only after several empty completions. Neither task
gets a dedicated thread, so a blocking backoff starves the producer. -/
private def checkPooledNoProgress : IO Unit := do
  for result in [some "ready".toUTF8, none] do
    let repeated ← IO.Promise.new
    let attempts ← IO.mkRef 0
    let input : Pipe ← Std.Channel.Sync.new
    let transport : Tls.IO.Transport := {
      recv := fun _ => do
        if let some chunk ← input.tryRecv then return chunk
        if (← attempts.modifyGet fun n => (n+1, n+1)) == 4 then repeated.resolve ()
        return some .empty
      send := fun _ => pure ()
      close := input.send none }
    let reader ← IO.asTask transport.receive
    try
      awaitTask repeated.result? "pooled reader did not retry repeated empty completions"
      let producer ← IO.asTask (input.send result)
      awaitTask producer "empty reads starved the pooled producer"
      join producer
      awaitTask reader "pooled reader failed to resume"
      check ((← join reader) == result) "repeated empty reads changed data or EOF"
    finally transport.close

private def waitForQueue (gate : Tls.IO.Gate) (count : Nat) : IO Unit := do
  for _ in [:500] do
    if ← gate.atomically do return (← get).waiters.toArray.size == count then return
    IO.sleep 1
  throw (IO.userError s!"expected {count} queued gate waiters")

/-- Inspect the actual queues before releasing either gate, without
exposing connection internals in the public API. -/
private def checkGateCancellation (h : Hosts) : IO Unit := do
  let (c, s) ← endpoints
  let accept ← IO.asTask (tcpPeer s.transport h.b)
  let client ← Tls.IO.connect c.transport (h.policy "b.example") {groups := #[.x25519]}
  -- A waiting writer can send the KeyUpdate reply and its own record
  -- together. Count records on the wire independently of send boundaries.
  let wire ← IO.mkRef ByteArray.empty
  let observed := {s.transport with send := fun bytes => do
    wire.modify (· ++ bytes)
    s.transport.send bytes}
  let owner ← Tls.IO.Owner.new observed {session := .server (← join accept)} none
  let server := owner.handle
  let receiving ← IO.Promise.new
  let sending ← IO.Promise.new
  let resume ← IO.Promise.new
  s.receiving.set (some receiving)
  s.fault.set (.blockSend sending resume)
  let sent ← s.count.get
  let firstRead ← IO.asTask (server.read 1)
  let firstWrite ← IO.asTask (server.write "first".toUTF8)
  try
    awaitTask receiving.result? "first read did not block"
    awaitTask sending.result? "first write did not block"
    let reader ← IO.asTask (server.read 1)
    let writer ← IO.asTask (server.write "cancelled".toUTF8)
    waitForQueue owner.readGate 1
    waitForQueue owner.writeGate 1
    IO.cancel reader
    IO.cancel writer
    awaitTask reader "queued read did not cancel while first read was blocked"
    awaitTask writer "queued write did not cancel while first send was blocked"
    fails "cancelled" (join reader)
    fails "cancelled" (join writer)
    waitForQueue owner.readGate 0
    waitForQueue owner.writeGate 0
    check (!(← IO.hasFinished firstRead) && !(← IO.hasFinished firstWrite))
      "cancellation disturbed an active operation"
    let nextRead ← IO.asTask (server.read 1)
    let nextWrite ← IO.asTask (server.write "second".toUTF8)
    waitForQueue owner.readGate 1
    waitForQueue owner.writeGate 1
    client.requestKeyUpdate true
    client.write "xy".toUTF8
    awaitTask nextRead "lost read permit after cancellation"
    check ((← join firstRead) == some "x".toUTF8 && (← join nextRead) == some "y".toUTF8)
      "cancelled reader consumed plaintext"
    check ((← s.count.get) == sent + 1) "cancelled writer started I/O"
    resume.resolve ()
    awaitTask nextWrite "lost write permit after cancellation"
    join firstWrite
    join nextWrite
    let (decoder, records) ← IO.ofExcept (({} : Record.Decoder).feed (← wire.get))
    check (decoder.buffered.isEmpty && records.size == 3) "expected two live writes and one KeyUpdate reply"
    check ((← client.read) == some "first".toUTF8 && (← client.read) == some "second".toUTF8)
      "cancelled writer sent ciphertext"
    waitForQueue owner.readGate 0
    waitForQueue owner.writeGate 0
    Pair.finish {client, server, c, s}
  finally resume.resolve ()

/-- Cancel after notification but before the awakened waiter can claim
the gate. The next live waiter must receive the permit. -/
private def checkCancelledHandoff : IO Unit := do
  let gate : Tls.IO.Gate ← Std.Mutex.new {held := true}
  let cancelled ← IO.asTask gate.acquire
  waitForQueue gate 1
  let live ← IO.asTask gate.acquire
  waitForQueue gate 2
  gate.atomically do
    modify fun state => {state with held := false}
    Tls.IO.Gate.notifyHead (← get)
    IO.cancel cancelled
  awaitTask cancelled "cancelled gate handoff stalled"
  fails "cancelled" (join cancelled)
  awaitTask live "permit was lost during cancelled handoff"
  join live
  waitForQueue gate 0
  check (!(← gate.tryAcquire)) "handoff duplicated the permit"
  gate.release
  check (← gate.tryAcquire) "handoff lost the permit"
  gate.release

/-- Track the outcome of each individual TCP send. Wait for one to stay
pending under backpressure instead of assuming a particular OS buffer size. -/
private def stalledSend (latest : IO.Ref (Task (Option Bool))) : IO (Task (Option Bool)) := do
  for _ in [:15] do
    let send ← latest.get
    IO.sleep 200
    if !(← IO.hasFinished send) then return send
  throw (IO.userError "TCP send buffer never filled")

private def trackSends (tcp : Tls.IO.Transport) :
    IO (Tls.IO.Transport × IO.Ref (Task (Option Bool))) := do
  let latest ← IO.mkRef (Task.pure (some true))
  let observed : Tls.IO.Transport := {tcp with
    send := fun bytes => do
      let sent ← IO.Promise.new
      latest.set sent.result?
      try
        tcp.send bytes
        sent.resolve true
      catch error =>
        sent.resolve false
        throw error}
  return (observed, latest)

/-- Keep the peer open and unread. Graceful shutdown must be queued behind
the pending write when abort interrupts both operations. -/
private def checkAbortDuringTCPShutdown : IO Unit := do
  let (tcp, peer) ← loopback
  let (tcp, latest) ← trackSends tcp
  let block := ByteArray.mk (Array.replicate 65536 0x61)
  let writer ← IO.asTask (prio := .dedicated) do
    for _ in [:1024] do tcp.send block
  try
    let pending ← stalledSend latest
    let started ← IO.Promise.new
    let shutdown ← IO.asTask (prio := .dedicated) do
      started.resolve ()
      tcp.shutdownWrite
    awaitTask started.result? "TCP shutdown never started"
    IO.sleep 50
    check (!(← IO.hasFinished pending) && !(← IO.hasFinished shutdown))
      "TCP shutdown did not queue behind the stalled write"
    let abort ← IO.asTask tcp.close
    awaitTask abort "TCP abort stalled behind shutdown"
    join abort
    awaitTask writer "TCP abort did not wake the stalled writer"
    check (← IO.hasFinished pending) "TCP writer returned without completing the send"
    check (!writer.get.isOk && pending.get == some false)
      s!"pending TCP write did not fail: writerOk={writer.get.isOk} pending={repr pending.get}"
    -- The queued half-close can finish or be cancelled by the runtime.
    awaitTask shutdown "TCP abort left shutdownWrite pending"
  finally
    tcp.close
    peer.close

private def checkAbortWakesTCPWriter (h : Hosts) : IO Unit := do
  let (tcp, peer) ← loopback
  let (tcp, latest) ← trackSends tcp
  let released ← IO.Promise.new
  let pendingAtClose ← IO.mkRef (none : Option (Task (Option Bool)))
  let observed := {tcp with close := do
    let current ← latest.get
    if !(← IO.hasFinished current) then pendingAtClose.set (some current)
    tcp.close
    released.resolve ()}
  let accept ← IO.asTask (prio := .dedicated) (tcpPeer peer h.b)
  let client ← Tls.IO.connect observed (h.policy "b.example") {groups := #[.x25519]}
  let server ← join accept
  let ping ← IO.ofExcept (Server.sealApplication server "x".toUTF8)
  let alert ← IO.ofExcept (Server.sealFatalAlert ping.state 80)
  let block := ByteArray.mk (Array.replicate Record.maxPlaintextLength 0x61)
  let writer ← IO.asTask (prio := .dedicated) do
    for _ in [:4096] do client.write block
  try
    -- Flush any peer delayed ACK / buffer growth while backpressured before
    -- sending the fatal alert, then wait for the send buffer to stall again.
    discard <| stalledSend latest
    let probe ← IO.asTask do
      peer.send ping.wireBytes
      check ((← client.read 1) == some "x".toUTF8) "peer probe failed while writer stalled"
    awaitTask probe "peer probe stalled behind the blocked writer"
    join probe
    let pending ← stalledSend latest
    let started ← IO.Promise.new
    let queued ← IO.asTask do
      started.resolve ()
      client.write block
    awaitTask started.result? "queued TCP writer never started"
    check (!(← IO.hasFinished pending)) "TCP send completed before the fatal alert"
    let abort ← IO.asTask do
      peer.send alert.wireBytes
      fails "description 80" client.read
    awaitTask abort "fatal TCP alert stalled behind the blocked writer"
    join abort
    check (← released.isResolved) "fatal TCP alert did not release the transport"
    awaitTask writer "fatal TCP alert did not interrupt the blocked send"
    fails "invalidated" (join writer)
    check (← IO.hasFinished pending) "TCP writer returned without completing the send"
    if let some stalled ← pendingAtClose.get then
      check (stalled.get == some false)
        s!"TCP send still pending at close did not fail: {repr stalled.get}"
    awaitTask queued "fatal TCP alert did not release the write lock"
    fails "invalidated" (join queued)
  finally
    -- Keep the peer open and unread until both writers have returned.
    peer.close

public def main : IO Unit := do
  checkPooledNoProgress
  checkCancelledHandoff
  let h ← hosts
  checkAuthentication h
  checkNoProgressAndCleanup h
  checkRoutingFailures
  checkUpdates h
  checkConcurrent h
  checkBlockedSend h
  checkGateCancellation h
  checkStalledAlert h
  checkAbortWakesReader h
  checkTCPLifecycle
  checkConcurrentTCP h
  checkAbortWakesTCPWriter h
  checkAbortDuringTCPShutdown
  checkTickets h
  checkFailures h
  IO.println "TLS runtime checks passed"
