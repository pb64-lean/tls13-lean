module

public import Std.Async.TCP
public import Std.Sync.Mutex
public import Tls.Client
public import Tls.Server
import HaclStar.Random

public section

namespace Tls.IO

/-!
A connection exclusively owns its transport and its TLS state. The reader and
writer can block independently. Both commit pure transitions under a short
state lock. Only the writer drains ciphertext, in the order it was sealed.
-/

/-- A byte stream. `send` must write the entire buffer or throw. `recv` returns
up to the requested number of bytes, or `none` at EOF. `shutdownWrite` preserves
the read direction after close_notify. `close` aborts both directions and must
wake a blocked recv and prevent future receives from blocking. After giving a
transport to TLS, use only the returned handle. -/
structure Transport where
  recv : UInt64 → IO (Option ByteArray)
  send : ByteArray → IO Unit
  shutdownWrite : IO Unit := pure ()
  close : IO Unit

/-- Register I/O before releasing the socket lock, then wait outside it. This
closes the race between starting a receive and cancelling it. Lean's TCP
shutdown is directional. On abort also cancel the libuv read via the TCP
selector's cancellation hook and release the transport's socket reference. -/
def Transport.ofTCP (sock : Std.Async.TCP.Socket.Client) : IO Transport := do
  let socket ← Std.Mutex.new (some sock)
  let start {α : Type} (op : Std.Async.TCP.Socket.Client → Std.Async.Async α) : IO α := do
    let task ← socket.atomically do
      let some s ← get | throw (IO.userError "TLS transport closed")
      (op s).toIO
    task.block
  return {
    recv := fun n => start (·.recv? n)
    send := fun bytes => start (·.send bytes)
    shutdownWrite := start (·.shutdown)
    close := do
      let some s ← socket.atomically (modifyGet fun s => (s, none)) | return
      (s.recvSelector 1).unregisterFn.block
      discard s.shutdown.toIO }

/-- The authenticated hostname supplies SNI by default. A resumption ticket
is a secret credential. Use only tickets obtained over a verified connection
to the same service, from a trusted local cache. -/
structure ClientOptions where
  serverName : Option String := none
  alpnProtocols : Array String := #[]
  requireAlpn : Bool := false
  cipherSuites : Array CipherSuite := CipherSuite.all.toArray
  groups : Array Handshake.NamedGroup := #[.x25519mlkem768, .x25519, .secp256r1]
  initialKeyShareGroups : Option (Array Handshake.NamedGroup) := none
  identity : Option Identity := none
  requestTickets : Bool := true
  resumptionTicket : Option Client.ResumptionTicket := none
  /-- Optionally rotate application keys earlier than the suite default. -/
  rekeyThreshold : Option Nat := none

/-- The listener returns one immutable identity and policy snapshot per
ClientHello. Keep ticket keys separate for unrelated virtual hosts. The runtime
samples each ticket nonce and age mask itself. -/
structure ServerAcceptConfig where
  identity : Identity
  compatProfile : CompatProfile := .strict
  alpnProtocols : List String := []
  /-- Require a matching offer. An empty server list causes alert 120. -/
  requireAlpn : Bool := false
  cipherSuites : List CipherSuite := CipherSuite.all
  hasAesGcmHardware : Bool := false
  enableP256 : Bool := true
  enableP384 : Bool := false
  enableP521 : Bool := false
  enableMLKEM : Bool := true
  clientAuth : Option Server.ClientAuthPolicy := none
  retryCookie : Option ByteArray := none
  ticketKeys? : Option SessionTicket.KeyRing := none
  rekeyThreshold : Option Nat := none

inductive Role where
  | client
  | server

private inductive Session : Role → Type where
  | client (state : Client.State) (tickets : Array Client.ResumptionTicket) : Session .client
  | server (state : Server.State) : Session .server

private def Session.project (session : Session r)
    (client : Client.State → α) (server : Server.State → α) : α :=
  match session with
  | .client state _ => client state
  | .server state => server state

private def Session.localClosed (session : Session r) : Bool :=
  session.project (·.localClosed) (·.localClosed)

private structure Buffered (r : Role) where
  session : Session r
  wireBytes : ByteArray := .empty
  plaintext : ByteArray := .empty
  cursor : Nat := 0

/-- A handle exposes only actions that serialize access to a single owner.
Even destructuring the handle cannot expose the mutex or save and restore
traffic keys. Copying any action shares the original connection. -/
structure Connection (r : Role) where
  private mk ::
  /-- Return up to the requested number of authenticated bytes. Only peer
  close_notify produces `none`. A transport EOF before that alert is fatal. -/
  read (maxBytes : UInt64 := 16384) : IO (Option ByteArray)
  /-- Serialize the entire application write, rotating keys as needed. -/
  write (data : ByteArray) : IO Unit
  requestKeyUpdate (requestPeerUpdate : Bool := false) : IO Unit
  exportKeyingMaterial (label : String) (length : Nat)
    (context : Option ByteArray := none) : IO ByteArray
  verifiedPeerChain? : IO (Option TLS13.X509.Chain.VerifiedChain)
  alpnSelected : IO (Option String)
  resumed : IO Bool
  /-- Send close_notify once and shut down writing. Reads can continue until
  the peer also sends close_notify. -/
  close : IO Unit
  private ticketSnapshot : IO (Array Client.ResumptionTicket)

abbrev ClientConnection := Connection .client
abbrev ServerConnection := Connection .server

/-- Up to eight recent tickets, timestamped when processed by connect or read.
The PSKs are secret. Store them only in a protected cache. -/
def Connection.exportResumptionTickets (conn : ClientConnection) :
    IO (Array Client.ResumptionTicket) := conn.ticketSnapshot

private structure Owner (r : Role) where
  transport : Transport
  rekeyThreshold : Option Nat
  readLock : Std.Mutex Unit
  writeLock : Std.Mutex Unit
  /-- A fatal error replaces the entire session, including all traffic keys. -/
  stateLock : Std.Mutex (Except IO.Error (Buffered r))

private def nowNanos : IO Int := do
  return (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.toInt

private def Transport.receive (transport : Transport) : IO ByteArray := do
  let limit := Record.headerLength + Record.maxCiphertextLength
  let chunk := (← transport.recv limit.toUInt64).getD .empty
  if chunk.size > limit then throw (IO.userError "TLS transport exceeded receive bound")
  return chunk

private def Transport.flush (transport : Transport) (wire : ByteArray) : IO Unit := do
  unless wire.isEmpty do transport.send wire

private def Transport.abort (transport : Transport) : IO Unit := do
  try transport.close catch _ => pure ()

private def Buffered.flush (pending : Buffered r) (transport : Transport) : IO (Buffered r) := do
  transport.flush pending.wireBytes
  return {pending with wireBytes := .empty}

/-- A local API rejection leaves the connection usable. A fatal transition
discards the session and carries only the bytes safe to send before aborting. -/
private inductive Failure where
  | rejected (error : IO.Error)
  | fatal (error : IO.Error) (committed alert : ByteArray := .empty)

private def failClient (failure : Client.Failure) (queued : ByteArray := .empty) : Failure :=
  let cause := IO.userError s!"TLS client: {failure.error}"
  match failure.error with
  | .peerAlert _ _ | .peerClosedDuringHandshake => .fatal cause
  | error =>
    let code := error.fatalAlertDescription?.getD 80
    let alert := (Client.sealFatalAlert failure.state code).toOption.map (·.wireBytes)
    .fatal cause (queued ++ failure.wireBytes) (alert.getD .empty)

private def failServer (failure : Server.Failure) (queued : ByteArray := .empty) : Failure :=
  let cause := IO.userError s!"TLS server: {failure.error}"
  match failure.error with
  | .peerAlert _ _ | .peerClosedDuringHandshake =>
    .fatal cause
  | error =>
    let result := if error.fatalAlertDescription?.isSome then
      Server.sealFailureAlert failure.state error else Server.sealFatalAlert failure.state 80
    .fatal cause (queued ++ failure.wireBytes) ((result.toOption.map (·.wireBytes)).getD .empty)

private def Failure.report (failure : Failure) (transport : Transport) : IO α := do
  match failure with
  | .rejected error => throw error
  | .fatal error committed alert =>
    transport.flush committed
    transport.flush alert
    throw error

/-- Called only once earlier plaintext has been drained. Timestamp tickets
at receipt. On retry the authenticated provider must also capture the new
time in its open and seal callbacks. -/
private def Session.feed (session : Session r) (chunk : ByteArray) (now : Int)
    (refresh : Option (Int → SessionTicket.Config) := none)
    (queued : ByteArray := .empty) : Except Failure (Buffered r) :=
  match session with
  | .client state tickets => do
    if chunk.isEmpty then
      Client.receiveEOF state |>.mapError fun error => .fatal (IO.userError s!"TLS client: {error}")
      return {session := .client state tickets, wireBytes := queued}
    let state := if state.phase == .waitingServerHello then state.withTicketTime now else state
    let out ← (Client.feedWithFailure state chunk).mapError (failClient · queued)
    if out.state.connected && out.state.verifiedPeerChain?.isNone then
      throw (failClient {state := out.state, error := .badCertificate "missing verified chain"} queued)
    let retained := if out.state.receivedTickets.isEmpty then tickets else
      let all := tickets ++ Client.exportResumptionTickets out.state now
      all.extract (all.size - 8) all.size
    return {
      session := .client {out.state with receivedTickets := #[]} retained
      wireBytes := queued ++ out.wireBytes, plaintext := out.plaintext }
  | .server state => do
    if chunk.isEmpty then
      Server.receiveEOF state |>.mapError fun _ => .fatal (IO.userError "TLS server: unexpectedEOF before close_notify")
      return {session := .server state, wireBytes := queued}
    let state := match state.phase, state.ticketConfig, refresh with
      | .waitingSecondClientHello, some config, some make =>
        {state with ticketConfig := some {make now with allowWeakRSA := config.allowWeakRSA}}
      | _, _, _ => state
    let out ← (Server.feedWithFailure state chunk).mapError (failServer · queued)
    return {session := .server out.state, wireBytes := queued ++ out.wireBytes, plaintext := out.plaintext}

namespace Owner

private def terminal (error : IO.Error) : IO.Error :=
  IO.userError s!"TLS connection permanently invalidated: {error}"

/-- A failed send may have consumed any prefix. Never restore keys or retry
the batch. A reader woken by close observes the original invalidation. -/
private def fail (conn : Owner r) (cause : IO.Error) : IO α := do
  conn.stateLock.atomically do
    discard <| IO.ofExcept (← get)
    set (Except.error (α := Buffered r) (terminal cause))
  conn.transport.abort
  throw cause

/-- Commit a pure transition before releasing the state lock. The reader
never waits for a busy writer to deliver a fatal alert. If a write is stuck,
abort the transport instead of trying to send past that batch. -/
private def transition (conn : Owner r) (ownsWriteLock : Bool)
    (step : Buffered r → Except Failure (Buffered r × α)) : IO α := do
  let result ← conn.stateLock.atomically do
    let current ← IO.ofExcept (← get)
    match step current with
    | .ok (next, value) =>
      set (Except.ok (ε := IO.Error) next)
      return Except.ok value
    | .error (.rejected error) => throw error
    | .error failure@(.fatal error _ _) =>
      set (Except.error (α := Buffered r) (terminal error))
      return Except.error (failure, error)
  match result with
  | .ok value => return value
  | .error (failure, error) =>
    try
      if ownsWriteLock then return ← failure.report conn.transport
      discard <| conn.writeLock.tryAtomically (failure.report (α := Unit) conn.transport)
      throw error
    finally
      conn.transport.abort

/-- Read-only errors (for instance a bad exporter label) never consume keys. -/
private def inspect (conn : Owner r) (f : Session r → IO α) : IO α := do
  let session ← conn.stateLock.atomically do
    let current ← IO.ofExcept (← get)
    return current.session
  f session

/-- Called with writeLock. Take one committed batch, release stateLock and
send it once. The queue may grow again during the send. -/
private def drain (conn : Owner r) : IO Unit := do
  let bytes ← conn.stateLock.atomically do
    let current ← IO.ofExcept (← get)
    set (Except.ok (ε := IO.Error) {current with wireBytes := .empty})
    return current.wireBytes
  try conn.transport.flush bytes catch error => conn.fail error

/-- A reader never waits behind a blocked send. Every writer checks for
queued replies *after* unlocking, including a reader acting as writer.
Thus if tryAtomically finds a busy writer, that writer will see the reply
or another writer will already have taken it. -/
private def flushReplies (conn : Owner r) : IO Unit := do
  repeat
    let pending ← conn.stateLock.atomically do
      return (← get).toOption.any (!·.wireBytes.isEmpty)
    if !pending then return
    if (← conn.writeLock.tryAtomically conn.drain).isNone then return

private def withWriter (conn : Owner r) (action : IO Unit) : IO Unit := do
  try conn.writeLock.atomically action
  finally conn.flushReplies

private def read (conn : Owner r) (maxBytes : UInt64) : IO (Option ByteArray) :=
  conn.readLock.atomically do
    if maxBytes == 0 then throw (IO.userError "TLS read size must be positive")
    repeat
      let ready ← conn.transition false fun current => do
        if current.cursor < current.plaintext.size then
          let stop := min current.plaintext.size (current.cursor + maxBytes.toNat)
          let bytes := current.plaintext.extract current.cursor stop
          let next := if stop == current.plaintext.size then
            {current with plaintext := .empty, cursor := 0} else {current with cursor := stop}
          return (next, some (some bytes))
        if current.session.project (·.peerClosed) (·.peerClosed) then
          return (current, some none)
        return (current, none)
      if let some result := ready then return result
      let bytes ← try conn.transport.receive catch error => conn.fail error
      let now ← nowNanos
      let flush ← conn.transition false fun current => do
        let next ← current.session.feed bytes now (queued := current.wireBytes)
        return (next, !next.wireBytes.isEmpty)
      if flush then conn.flushReplies

private inductive Send where
  | application (bytes : ByteArray)
  | update (peer : Bool)
  | close

private def emit (current : Buffered r) (op : Send) : Except Failure (Buffered r) :=
  match r, current with
  | .client, ⟨.client state tickets, queued, plaintext, cursor⟩ =>
    let result := match op with
      | .application bytes => Client.sealApplication state bytes
      | .update peer => Client.requestKeyUpdate state peer
      | .close => Client.closeNotify state
    match result with
    | .error error@(.illegalParameter _) => .error (.rejected (IO.userError s!"TLS client: {error}"))
    | .error error => .error (failClient {state, error} queued)
    | .ok out => .ok ⟨.client out.state tickets, queued ++ out.wireBytes, plaintext, cursor⟩
  | .server, ⟨.server state, queued, plaintext, cursor⟩ =>
    let result := match op with
      | .application bytes => Server.sealApplication state bytes
      | .update peer => Server.requestKeyUpdate state peer
      | .close => Server.closeNotify state
    match result with
    | .error error@(.illegalParameter _) => .error (.rejected (IO.userError s!"TLS server: {error}"))
    | .error error => .error (failServer {state, error} queued)
    | .ok out => .ok ⟨.server out.state, queued ++ out.wireBytes, plaintext, cursor⟩

/-- Called with writeLock. Commit the nonce and append behind any response
sealed by the reader, then release stateLock before the first send. -/
private def send (conn : Owner r) (op : Send) : IO Unit := do
  let shutdown ← conn.transition true fun current => do
    if current.session.localClosed then
      if op matches .close then return (current, false)
      throw (.rejected (IO.userError "TLS write direction is closed"))
    let next ← emit current op
    return (next, next.session.localClosed)
  conn.drain
  if shutdown then
    try conn.transport.shutdownWrite catch error => conn.fail error

/-- A single call owns the write direction across all its records. Check the
soft limit before each record, including inside large application writes. -/
private def write (conn : Owner r) (data : ByteArray) : IO Unit :=
  conn.withWriter do
    if data.isEmpty then return ← conn.send (.application .empty)
    for offset in [0:data.size:Record.maxPlaintextLength] do
      let rekey ← conn.inspect fun session =>
        pure ((session.project (·.writeKeys?) (·.writeKeys?)).any (·.shouldRekey conn.rekeyThreshold))
      if rekey then conn.send (.update false)
      conn.send (.application (data.extract offset (offset + Record.maxPlaintextLength)))

private def handle (conn : Owner r) : Connection r where
  read maxBytes := conn.read maxBytes
  write data := conn.write data
  requestKeyUpdate peer := conn.withWriter (conn.send (.update peer))
  exportKeyingMaterial label length context := conn.inspect fun session =>
    session.project
      (fun state => IO.ofExcept (Client.exportKeyingMaterial state label length (context.getD .empty)))
      (fun state => IO.ofExcept (Server.exportKeyingMaterial state label length context))
  verifiedPeerChain? := conn.inspect fun session =>
    pure (session.project (·.verifiedPeerChain?) (·.verifiedPeerChain?))
  alpnSelected := conn.inspect fun session =>
    pure (session.project (·.alpnSelected) (·.alpnSelected))
  resumed := conn.inspect fun session =>
    pure (session.project (·.resumed) (·.resumed))
  close := conn.withWriter (conn.send .close)
  ticketSnapshot := conn.inspect fun session => pure (match session with
    | .client _ tickets => tickets
    | .server _ => #[])

end Owner

private def establish (transport : Transport) (first : Buffered r)
    (threshold : Option Nat) (refresh : Option (Int → SessionTicket.Config) := none) :
    IO (Connection r) := do
  let mut current ← first.flush transport
  while !current.session.project (·.connected) (·.connected) do
    let chunk ← transport.receive
    match current.session.feed chunk (← nowNanos) refresh with
    | .error failure => return ← failure.report transport
    | .ok pending => current ← pending.flush transport
  let owner : Owner r := {
    transport, rekeyThreshold := threshold
    readLock := ← Std.Mutex.new ()
    writeLock := ← Std.Mutex.new ()
    stateLock := ← Std.Mutex.new (.ok current) }
  return owner.handle

private def signingEntropy (key : Signing.Key) : IO Signing.Entropy := do
  match key with
  | .rsa material =>
    return {
      nonce := some (← HaclStar.Random.bytes 64)
      blind := some (← HaclStar.Random.sampleRSABlinding material.n) }
  | _ => return {}

private def scalar (curve : HaclStar.ECDSA.Curve) (enabled : Bool) : IO (Option ByteArray) := do
  if enabled then return some (← HaclStar.Random.sampleScalar curve)
  return none

/-- Establish a TLS client with mandatory certificate and hostname checks. -/
def connect (transport : Transport) (peerAuth : Client.PeerAuthPolicy)
    (options : ClientOptions := {}) : IO ClientConnection := do
  try
    let entropy ← match options.identity with
      | some identity => signingEntropy identity.signingKey
      | none => pure {}
    let config : Client.Config := {
      clientRandom := ← HaclStar.Random.bytes 32
      legacySessionId := ← HaclStar.Random.bytes 32
      x25519Private := ← HaclStar.Random.sampleX25519Private
      offerX25519 := options.groups.contains .x25519
      p256Private := ← scalar .p256 (options.groups.contains .secp256r1)
      p384Private := ← scalar .p384 (options.groups.contains .secp384r1)
      p521Private := ← scalar .p521 (options.groups.contains .secp521r1)
      mlkemSeed := ← if options.groups.contains .x25519mlkem768 then
        some <$> HaclStar.Random.sampleMLKEMSeed else pure none
      identity := options.identity
      clientSigningEntropy := entropy
      serverName := options.serverName
      alpnProtocols := options.alpnProtocols
      requireAlpn := options.requireAlpn
      cipherSuites := options.cipherSuites
      initialKeyShareGroups := options.initialKeyShareGroups
      requestTickets := options.requestTickets
      resumptionTicket := options.resumptionTicket
      nowNanos := ← nowNanos }
    let out ← IO.ofExcept (Client.startAuthenticated config peerAuth)
    establish transport {session := .client out.state #[], wireBytes := out.wireBytes}
      options.rekeyThreshold
  catch error =>
    transport.abort
    throw error

/-- Before routing there is no selected compatibility profile. Use strict
plaintext alerts with record version 0x0303 and the decoder's description. -/
private def rejectHello (transport : Transport) (error : Server.Error) : IO α :=
  (failServer {
    error
    state := {
      phase := .waitingClientHello, compatProfile := .strict
      serverRandom := .empty, x25519Private := .empty} }).report transport

/-- Incremental framing avoids reparsing the entire prefix on each short TCP
read. Bound both the message and record overhead before invoking user code.
Only the authoritative peek parser supplies routing information. -/
private def readHello (transport : Transport) : IO (Handshake.ClientHello × ByteArray) := do
  let mut wire := ByteArray.empty
  let mut decoder : Record.Decoder := {}
  let mut header := ByteArray.empty
  let mut size := 0
  let mut warnings := 0
  repeat
    let chunk ← transport.receive
    if chunk.isEmpty then throw (IO.userError "TLS unexpectedEOF before ClientHello")
    wire := wire ++ chunk
    if wire.size > 131072 then
      return ← rejectHello transport (.handshakeTooLarge wire.size 131072)
    let (next, records, error) := decoder.feedIncremental chunk
    decoder := next
    let mut ready := error.isSome
    for record in records do
      if size == 0 && record.contentType == .alert && record.fragment.size == 2 &&
          !Record.isFatalAlert record.fragment && record.fragment[1]? == some 90 then
        warnings := warnings + 1
        if warnings > Server.maxUserCanceledAlerts then return ← rejectHello transport .controlRecordLimit
        continue
      if record.contentType != .handshake || record.fragment.isEmpty then
        ready := true
        break
      size := size + record.fragment.size
      if header.size < 4 then header := header ++ record.fragment.extract 0 (4 - header.size)
      if header.size == 4 then
        if let .error error := Server.checkHandshakeMessageBound false header then
          return ← rejectHello transport error
        if size ≥ 4 + Handshake.uint24AtOne header then
          ready := true
          break
    if ready then
      match Server.peekClientHello wire with
      | .error error => return ← rejectHello transport error
      | .ok (some hello) => return (hello, wire)
      | .ok none => continue

/-- Route one ClientHello, then replay every buffered byte, including any
coalesced records, through the selected server exactly once. -/
def accept (transport : Transport)
    (resolveConfig : Handshake.ClientHello → IO ServerAcceptConfig) : IO ServerConnection := do
  try
    let (hello, wire) ← readHello transport
    let selected ← try resolveConfig hello catch error =>
      let alert ← IO.ofExcept (Record.encodePlaintext .alert ⟨#[2, 80]⟩)
      transport.flush alert
      throw error
    unless selected.identity.purpose == .serverAuth do
      return ← rejectHello transport (.invalidConfig "server identity has the wrong certificate purpose")
    let refresh ← selected.ticketKeys?.mapM fun ring => do
      let nonce ← HaclStar.Random.bytes 12
      let ageAdd ← HaclStar.Random.bytes 4
      return fun now => SessionTicket.authenticatedConfig ring nonce ageAdd now
    let now ← nowNanos
    let state := Server.start {
      compatProfile := selected.compatProfile
      certificateChain := selected.identity.certificateChain
      signingKey := selected.identity.signingKey
      signingEntropy := ← signingEntropy selected.identity.signingKey
      serverRandom := ← HaclStar.Random.bytes 32
      x25519Private := ← HaclStar.Random.sampleX25519Private
      p256Private := ← scalar .p256 selected.enableP256
      p384Private := ← scalar .p384 selected.enableP384
      p521Private := ← scalar .p521 selected.enableP521
      mlkemEntropy := ← if selected.enableMLKEM then
        some <$> HaclStar.Random.sampleMLKEMCoins else pure none
      alpnProtocols := selected.alpnProtocols
      requireAlpn := selected.requireAlpn
      clientAuth := selected.clientAuth
      cipherSuites := selected.cipherSuites
      hasAesGcmHardware := selected.hasAesGcmHardware
      retryCookie := selected.retryCookie
      ticketConfig := refresh.map (· now) }
    match (Session.server state).feed wire now with
    | .error failure => failure.report transport
    | .ok first => establish transport first selected.rekeyThreshold refresh
  catch error =>
    transport.abort
    throw error

end Tls.IO
