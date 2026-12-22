module

public import Std.Async.TCP
public import Std.Sync.Mutex
import Std.Internal.UV.Timer
import Init.Data.Queue
public import Tls.Client
public import Tls.Server
import HaclStar.Random
import HaclStar.TCP

public section

namespace Tls.IO

/-!
A connection exclusively owns its transport and its TLS state. The reader and
writer can block independently. Both commit pure transitions under a short
state lock. Only the writer drains ciphertext, in the order it was sealed.
-/

/-- A byte stream. `send` must write the entire buffer or throw. `recv` returns
up to the requested number of bytes, `some .empty` for no progress or `none`
at EOF. `shutdownWrite` preserves the read direction after close_notify.
`close` releases the transport after bilateral closure or on abort. It must
interrupt pending sends and receives and prevent new I/O from blocking.
After giving a transport to TLS, use only the returned handle. -/
structure Transport where
  recv : UInt64 → IO (Option ByteArray)
  send : ByteArray → IO Unit
  shutdownWrite : IO Unit := pure ()
  close : IO Unit

/-- Take exclusive ownership of a connected TCP socket after all previous
operations have completed. Abort uses the descriptor shim on stable Lean
4.35.0 or native TCP close on supported Lean 4.37+ builds. On other builds
this raises an IO error at capture. Callers can supply a custom `Transport`.
Serialize registration with detach, then wait outside the mutex. Keep only
the result task so cancelRecv can drop the promise. -/
def Transport.ofTCP (sock : Std.Async.TCP.Socket.Client) : IO Transport := do
  let abort ← HaclStar.TCP.abortAction sock.native
  let socket ← Std.Mutex.new (some (sock.native, abort))
  let start {α : Type} (op : Std.Internal.UV.TCP.Socket →
      IO (IO.Promise (Except IO.Error α))) : IO α := do
    let task ← socket.atomically do
      let some (s, _) ← get | throw (IO.userError "TLS transport closed")
      return (← op s).result?
    let some result ← IO.wait task | throw (IO.userError "TLS transport closed")
    IO.ofExcept result
  return {
    recv := fun n => start (·.recv? n)
    send := fun bytes => start (·.send #[bytes])
    shutdownWrite := start (·.shutdown)
    close := do
      let some (s, stop) ← socket.atomically (modifyGet fun s => (s, none)) | return
      try s.cancelRecv finally stop }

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

private def Session.peerClosed (session : Session r) : Bool :=
  session.project (·.peerClosed) (·.peerClosed)

private structure Buffered (r : Role) where
  session : Session r
  wireBytes : ByteArray := .empty
  plaintext : ByteArray := .empty
  cursor : Nat := 0
  /-- Set only after the close_notify batch and half-close have completed. -/
  writeShutdown : Bool := false

private def Buffered.finished (b : Buffered r) : Bool :=
  b.writeShutdown && b.session.peerClosed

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

/-- Wake on a signal or a libuv deadline. IO.wait allows Lean to run other
pool tasks even with one worker. The timer callback only signals the waiter. -/
private def waitForSignal (signal : IO.Promise Unit) (ms : UInt64) : IO Unit := do
  if ← signal.isResolved then return
  let timer ← Std.Internal.UV.Timer.mk ms false
  try
    BaseIO.chainTask (← timer.next).result? (sync := true) fun _ => signal.resolve ()
    discard <| IO.wait signal.result?
  finally timer.stop

private structure GateState where
  held : Bool := false
  waiters : Std.Queue (IO.Ref (IO.Promise Unit)) := ∅

private abbrev Gate := Std.Mutex GateState

namespace Gate

private def notifyHead (state : GateState) : BaseIO Unit := do
  if !state.held then
    if let some (first, _) := state.waiters.dequeue? then
      (← first.get).resolve ()

private def release (gate : Gate) : BaseIO Unit :=
  gate.atomically do
    modify fun state => {state with held := false}
    notifyHead (← get)

/-- A protocol reply can use an idle gate even during handoff. A waiter
which withdraws must never be responsible for draining replies. -/
private def tryAcquire (gate : Gate) : BaseIO Bool :=
  gate.atomically do
    if (← get).held then return false
    modify fun state => {state with held := true}
    return true

private def checkCancellation : IO Unit := do
  if ← IO.checkCanceled then throw (IO.userError "TLS gate wait cancelled")

/-- A wakeup only invites the head to claim the gate. Keep its place until
it checks cancellation under the lock. IO.cancel sets a task-local flag
without a notification, so periodically wake the waiting task itself. -/
private def acquire (gate : Gate) : IO Unit := do
  let some waiter ← gate.atomically do
    checkCancellation
    let state ← get
    if !state.held && state.waiters.isEmpty then
      set {state with held := true}
      return none
    let waiter ← IO.mkRef (← IO.Promise.new)
    set {state with waiters := state.waiters.enqueue waiter}
    return some waiter
    | return
  try
    repeat
      waitForSignal (← waiter.get) 10
      let claimed ← gate.atomically do
        checkCancellation
        let state ← get
        if !state.held then
          if let some (first, rest) := state.waiters.dequeue? then
            if ← first.ptrEq waiter then
              set {state with held := true, waiters := rest}
              return true
        waiter.set (← IO.Promise.new)
        return false
      if claimed then return
  catch error =>
    gate.atomically do
      let state ← get
      let waiters ← state.waiters.filterM fun other => do return !(← other.ptrEq waiter)
      set {state with waiters}
      notifyHead (← get)
    throw error

end Gate

private structure Owner (r : Role) where
  transport : Transport
  rekeyThreshold : Option Nat
  readGate : Gate
  writeGate : Gate
  /-- A fatal error replaces the entire session, including all traffic keys. -/
  stateLock : Std.Mutex (Except IO.Error (Buffered r))

private def nowNanos : IO Int := do
  return (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.toInt

private def Transport.receive (transport : Transport) : IO (Option ByteArray) := do
  let limit := Record.headerLength + Record.maxCiphertextLength
  repeat
    let some chunk ← transport.recv limit.toUInt64 | return none
    if chunk.size > limit then throw (IO.userError "TLS transport exceeded receive bound")
    if !chunk.isEmpty then return some chunk
    -- Keep the timer alive through cleanup when backing off on zero progress.
    waitForSignal (← IO.Promise.new) 1

private def Transport.flush (transport : Transport) (wire : ByteArray) : IO Unit := do
  unless wire.isEmpty do transport.send wire

private def Transport.release (transport : Transport) : IO Unit := do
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

/-- Give the committed prefix and the alert a single 100 ms budget. On
timeout the caller closes the transport, interrupting an outstanding send.
Preserve the original protocol error even when the alert cannot be sent. -/
private def Transport.flushFatal (transport : Transport) (committed alert : ByteArray) : IO Unit := do
  if committed.isEmpty && alert.isEmpty then return
  let done ← IO.Promise.new
  let sender ← IO.asTask do
    if !(← IO.checkCanceled) then transport.flush committed
    if !(← IO.checkCanceled) then transport.flush alert
  BaseIO.chainTask sender (sync := true) fun _ => done.resolve ()
  try waitForSignal done 100
  catch _ => pure ()
  finally IO.cancel sender

private def Failure.report (failure : Failure) (transport : Transport) : IO α := do
  match failure with
  | .rejected error => throw error
  | .fatal error committed alert =>
    transport.flushFatal committed alert
    throw error

/-- Called only once earlier plaintext has been drained. Timestamp tickets
at receipt. On retry the authenticated provider must also capture the new
time in its open and seal callbacks. -/
private def Session.feed (session : Session r) (input : Option ByteArray) (now : Int)
    (refresh : Option (Int → SessionTicket.Config) := none)
    (queued : ByteArray := .empty) : Except Failure (Buffered r) :=
  match session with
  | .client state tickets => do
    let some chunk := input |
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
    let some chunk := input |
      Server.receiveEOF state |>.mapError fun _ => .fatal (IO.userError "TLS server: unexpectedEOF before close_notify")
      return {session := .server state, wireBytes := queued}
    let state := match state.phase, state.ticketConfig, refresh with
      | .waitingSecondClientHello, some config, some make =>
        {state with ticketConfig := some {make now with allowWeakRSA := config.allowWeakRSA}}
      | _, _, _ => state
    let out ← (Server.feedWithFailure state chunk).mapError (failServer · queued)
    return {session := .server out.state, wireBytes := queued ++ out.wireBytes, plaintext := out.plaintext}

namespace Owner

private def new (transport : Transport) (current : Buffered r) (threshold : Option Nat) :
    IO (Owner r) := do
  return {
    transport, rekeyThreshold := threshold
    readGate := ← Std.Mutex.new {}
    writeGate := ← Std.Mutex.new {}
    stateLock := ← Std.Mutex.new (.ok current) }

private def tryWrite (conn : Owner r) (action : IO Unit) : IO Bool := do
  unless ← conn.writeGate.tryAcquire do return false
  try
    action
    return true
  finally conn.writeGate.release

private def terminal (error : IO.Error) : IO.Error :=
  IO.userError s!"TLS connection permanently invalidated: {error}"

/-- A failed send may have consumed any prefix. Never restore keys or retry
the batch. A reader woken by close observes the original invalidation. -/
private def fail (conn : Owner r) (cause : IO.Error) : IO α := do
  conn.stateLock.atomically do
    discard <| IO.ofExcept (← get)
    set (Except.error (α := Buffered r) (terminal cause))
  conn.transport.release
  throw cause

/-- Commit a pure transition before releasing the state lock. The reader
never waits for a busy writer to deliver a fatal alert. If a write is stuck,
abort the transport instead of trying to send past that batch. -/
private def transition (conn : Owner r) (ownsWriteGate : Bool)
    (step : Buffered r → Except Failure (Buffered r × α)) : IO α := do
  let result ← conn.stateLock.atomically do
    let current ← IO.ofExcept (← get)
    match step current with
    | .ok (next, value) =>
      set (Except.ok (ε := IO.Error) next)
      -- Only the transition completing the second half releases the transport.
      -- Preserve the TLS state and any coalesced plaintext for subsequent reads.
      return Except.ok (value, next.finished && !current.finished)
    | .error (.rejected error) => throw error
    | .error failure@(.fatal error _ _) =>
      set (Except.error (α := Buffered r) (terminal error))
      return Except.error (failure, error)
  match result with
  | .ok (value, finished) =>
    if finished then conn.transport.release
    return value
  | .error (failure, error) =>
    try
      if ownsWriteGate then return ← failure.report conn.transport
      discard <| conn.tryWrite (failure.report (α := Unit) conn.transport)
      throw error
    finally
      conn.transport.release

/-- Read-only errors (for instance a bad exporter label) never consume keys. -/
private def inspect (conn : Owner r) (f : Session r → IO α) : IO α := do
  let session ← conn.stateLock.atomically do
    let current ← IO.ofExcept (← get)
    return current.session
  f session

/-- Called with the write gate. Take one committed batch, release stateLock and
send it once. The queue may grow again during the send. -/
private def drain (conn : Owner r) : IO Unit := do
  let bytes ← conn.stateLock.atomically do
    let current ← IO.ofExcept (← get)
    set (Except.ok (ε := IO.Error) {current with wireBytes := .empty})
    return current.wireBytes
  try conn.transport.flush bytes catch error => conn.fail error

/-- A reader never waits behind a blocked send. Every writer checks for
queued replies *after* unlocking, including a reader acting as writer.
Thus if tryWrite finds a busy writer, that writer will see the reply
or another writer will already have taken it. -/
private def flushReplies (conn : Owner r) : IO Unit := do
  repeat
    let pending ← conn.stateLock.atomically do
      return (← get).toOption.any (!·.wireBytes.isEmpty)
    if !pending then return
    unless ← conn.tryWrite conn.drain do return

private def withWriter (conn : Owner r) (action : IO Unit) : IO Unit := do
  conn.writeGate.acquire
  try action
  finally
    conn.writeGate.release
    conn.flushReplies

private def read (conn : Owner r) (maxBytes : UInt64) : IO (Option ByteArray) := do
  conn.readGate.acquire
  try
    if maxBytes == 0 then throw (IO.userError "TLS read size must be positive")
    repeat
      let ready ← conn.transition false fun current => do
        if current.cursor < current.plaintext.size then
          let stop := min current.plaintext.size (current.cursor + maxBytes.toNat)
          let bytes := current.plaintext.extract current.cursor stop
          let next := if stop == current.plaintext.size then
            {current with plaintext := .empty, cursor := 0} else {current with cursor := stop}
          return (next, some (some bytes))
        if current.session.peerClosed then
          return (current, some none)
        return (current, none)
      if let some result := ready then return result
      let bytes ← try conn.transport.receive catch error => conn.fail error
      let now ← nowNanos
      let flush ← conn.transition false fun current => do
        let next ← current.session.feed bytes now (queued := current.wireBytes)
        return ({next with writeShutdown := current.writeShutdown}, !next.wireBytes.isEmpty)
      if flush then conn.flushReplies
  finally conn.readGate.release

private inductive Send where
  | application (bytes : ByteArray)
  | update (peer : Bool)
  | close

private def emit (current : Buffered r) (op : Send) : Except Failure (Buffered r) :=
  match r, current with
  | .client, ⟨.client state tickets, queued, plaintext, cursor, shutdown⟩ =>
    let result := match op with
      | .application bytes => Client.sealApplication state bytes
      | .update peer => Client.requestKeyUpdate state peer
      | .close => Client.closeNotify state
    match result with
    | .error error@(.illegalParameter _) => .error (.rejected (IO.userError s!"TLS client: {error}"))
    | .error error => .error (failClient {state, error} queued)
    | .ok out => .ok ⟨.client out.state tickets, queued ++ out.wireBytes, plaintext, cursor, shutdown⟩
  | .server, ⟨.server state, queued, plaintext, cursor, shutdown⟩ =>
    let result := match op with
      | .application bytes => Server.sealApplication state bytes
      | .update peer => Server.requestKeyUpdate state peer
      | .close => Server.closeNotify state
    match result with
    | .error error@(.illegalParameter _) => .error (.rejected (IO.userError s!"TLS server: {error}"))
    | .error error => .error (failServer {state, error} queued)
    | .ok out => .ok ⟨.server out.state, queued ++ out.wireBytes, plaintext, cursor, shutdown⟩

/-- Called with the write gate. Commit the nonce and append behind any response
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
    conn.transition true fun current => .ok ({current with writeShutdown := true}, ())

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
  return (← Owner.new transport current threshold).handle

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
    transport.release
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
    let some chunk ← transport.receive | throw (IO.userError "TLS unexpectedEOF before ClientHello")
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
      transport.flushFatal .empty alert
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
    match (Session.server state).feed (some wire) now with
    | .error failure => failure.report transport
    | .ok first => establish transport first selected.rekeyThreshold refresh
  catch error =>
    transport.release
    throw error

end Tls.IO
