import Std.Sync.Channel
import Tls.Runtime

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

private structure Endpoint where
  transport : Tls.IO.Transport
  count : IO.Ref Nat
  fault : IO.Ref Fault
  receiving : IO.Ref (Option (IO.Promise Unit))

/-- Two unbounded pipes. Fragment every TLS header, allow coalescing adjacent
records, and model a failure after the transport has consumed a prefix. -/
private def endpoint (input output : Pipe) : IO Endpoint := do
  let count ← IO.mkRef 0
  let fault ← IO.mkRef Fault.normal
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
    close := input.send none *> output.send none }
  return {transport, count, fault, receiving}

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

def main : IO Unit := do
  let h ← hosts
  checkAuthentication h
  checkRoutingFailures
  checkUpdates h
  checkConcurrent h
  checkBlockedSend h
  checkAbortWakesReader h
  checkTickets h
  checkFailures h
  IO.println "TLS runtime checks passed"
