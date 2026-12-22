import Std.Async.TCP
import Std.Data.ByteSlice
import Std.Time
import HaclStar.Hex
import Tls.Client
import Tls.Runtime

/-!
One-shot loopback client for the live interop gates. All ephemerals are fresh.
Run with e.g. --port 8443 --cafile ca.pem --http-get / --expect OK.
-/

open Std.Async Tls

private def logLine (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

private inductive Verification where
  | trust (caFile : String)
  | insecure

private inductive KeyUpdateExpectation where
  | none
  | peerOnly
  | reciprocal
  deriving BEq

private structure Options where
  address : Std.Net.SocketAddress
  serverName : String
  verification : Verification
  readSize : UInt64
  suites : Array CipherSuite
  groups : Array Handshake.NamedGroup
  shares : Option (Array Handshake.NamedGroup)
  alpn : Option String
  credentials : Option (String × String)
  request : ByteArray
  http : Bool
  expect : Option ByteArray
  keyUpdate : KeyUpdateExpectation
  exporter : Option (String × Nat)
  expectAlert : Option UInt8
  noMiddlebox : Bool

private def suiteNames : List (String × CipherSuite) :=
  [("chacha20", .chacha20Poly1305Sha256), ("aes128", .aes128GcmSha256),
   ("aes256", .aes256GcmSha384)]

private def suiteName : CipherSuite → String
  | .chacha20Poly1305Sha256 => "TLS_CHACHA20_POLY1305_SHA256"
  | .aes128GcmSha256 => "TLS_AES_128_GCM_SHA256"
  | .aes256GcmSha384 => "TLS_AES_256_GCM_SHA384"

-- Match the order in Handshake.ClientHelloConfig.configuredShares.
private def groupNames : List (String × Handshake.NamedGroup) :=
  [("hybrid", .x25519mlkem768), ("x25519", .x25519), ("p256", .secp256r1),
   ("p384", .secp384r1), ("p521", .secp521r1)]

private def parseList (names : List (String × α)) (value : String) : Except String (Array α) := do
  if value == "all" then return (names.map Prod.snd).toArray
  let items := value.splitOn ","
  unless items.eraseDups.length == items.length do throw s!"duplicate entry in {value}"
  let parsed ← items.mapM fun item => do
    let some entry := names.lookup item | throw s!"unknown entry '{item}' in {value}"
    pure entry
  return parsed.toArray

private def parseNumber (name value : String) (lo hi : Nat) : Except String Nat := do
  let some n := value.toNat? | throw s!"invalid {name}: {value}"
  unless lo ≤ n && n ≤ hi do throw s!"{name} must be in {lo}..{hi}"
  return n

private def loopback (host : String) (port : UInt16) : Except String Std.Net.SocketAddress := do
  if host == "localhost" then return .v4 ⟨.ofParts 127 0 0 1, port⟩
  if let some addr := Std.Net.IPv4Addr.ofString host then
    if addr.octets[0] == 127 then return .v4 ⟨addr, port⟩
  if let some addr := Std.Net.IPv6Addr.ofString host then
    if addr == .ofParts 0 0 0 0 0 0 0 1 then return .v6 ⟨addr, port⟩
  throw "--host must be a loopback address or localhost"

private def collectArgs (args : List String) (seen : List (String × String) := []) :
    Except String (List (String × String)) := do
  match args with
  | [] => return seen
  | key :: rest =>
    if (seen.lookup key).isSome then throw s!"repeated option {key}"
    if ["--expect-key-update", "--expect-peer-key-update", "--insecure-no-verify",
        "--no-middlebox"].contains key then
      return ← collectArgs rest ((key, "") :: seen)
    unless ["--host", "--port", "--cafile", "--servername", "--read-size", "--suites",
            "--groups", "--initial-shares", "--alpn", "--client-cert", "--client-key",
            "--send", "--http-get", "--expect", "--export-label", "--export-len",
            "--expect-alert"].contains key do
      throw s!"unknown option {key}"
    let value :: remaining := rest | throw s!"missing value for {key}"
    if value.isEmpty || value.startsWith "--" then throw s!"missing value for {key}"
    collectArgs remaining ((key, value) :: seen)

private def unescape (s : String) : String :=
  (s.replace "\\r" "\r").replace "\\n" "\n"

private def parseArgs (args : List String) : Except String Options := do
  let opts ← collectArgs args
  let get := fun key => opts.lookup key
  let some port := get "--port" | throw "--port is required"
  let port := (← parseNumber "--port" port 1 65535).toUInt16
  let address ← loopback ((get "--host").getD "127.0.0.1") port
  let readSize ← parseNumber "--read-size" ((get "--read-size").getD "16384") 1 (UInt64.size - 1)
  let serverName := (get "--servername").getD "localhost"
  let verification ← match get "--cafile", get "--insecure-no-verify" with
    | some file, none => pure (Verification.trust file)
    | none, some _ => pure Verification.insecure
    | none, none => throw "--cafile is required unless --insecure-no-verify is explicit"
    | _, _ => throw "--cafile conflicts with --insecure-no-verify"
  let credentials ← match get "--client-cert", get "--client-key" with
    | some cert, some key =>
      if (get "--insecure-no-verify").isSome then throw "mTLS requires server verification"
      else pure (some (cert, key))
    | none, none => pure none
    | _, _ => throw "supply both --client-cert and --client-key"
  let suites ← parseList suiteNames ((get "--suites").getD "all")
  let groups ← parseList groupNames ((get "--groups").getD "x25519")
  let shares ← match get "--initial-shares" with
    | none => pure none
    | some "none" => pure (some #[])
    | some list => do
      let selected ← parseList groupNames list
      unless selected.all groups.contains do throw "--initial-shares must be a subset of --groups"
      pure (some ((groupNames.map Prod.snd).toArray.filter selected.contains))
  let keyUpdate ← match get "--expect-key-update", get "--expect-peer-key-update" with
    | some _, some _ => throw "--expect-key-update and --expect-peer-key-update are mutually exclusive"
    | some _, none => pure KeyUpdateExpectation.reciprocal
    | none, some _ => pure KeyUpdateExpectation.peerOnly
    | none, none => pure KeyUpdateExpectation.none
  let request ← match get "--send", get "--http-get" with
    | some _, some _ => throw "--send and --http-get are mutually exclusive"
    | some text, none => pure (unescape text)
    | none, some path => do
      unless path.startsWith "/" && path.toList.all (fun c => c > ' ' && c ≤ '~') do
        throw "invalid HTTP request path"
      pure s!"GET {path} HTTP/1.1\r\nHost: {serverName}\r\nConnection: close\r\n\r\n"
    | none, none => pure (if keyUpdate != .none then "ping\n" else "")
  let exporter ← match get "--export-label", get "--export-len" with
    | none, none => pure none
    | none, some _ => throw "--export-len requires --export-label"
    | some label, len => do
      let n ← parseNumber "--export-len" (len.getD "32") 1 (255 * 48)
      pure (some (label, n))
  let expectAlert ← (get "--expect-alert").mapM fun code => do
    return (← parseNumber "--expect-alert" code 0 255).toUInt8
  return {
    address, serverName, verification, readSize := readSize.toUInt64, suites, groups, shares
    alpn := get "--alpn", credentials, request := request.toUTF8, http := (get "--http-get").isSome
    expect := (get "--expect").map (fun text => (unescape text).toUTF8)
    keyUpdate, exporter, expectAlert, noMiddlebox := (get "--no-middlebox").isSome }

/-- The fixture and OpenSSL use RFC 8410 PKCS#8 with a nested OCTET STRING.
Check the entire version, algorithm identifier and lengths before taking the seed. -/
private def readSeed (path : String) : IO ByteArray := do
  let raw ← IO.FS.readBinFile path
  let der ← if raw[0]? == some 0x30 then pure raw else do
    let some text := String.fromUTF8? raw | throw (IO.userError "invalid private key encoding")
    let blocks ← IO.ofExcept (TLS13.X509.PEM.decodeBlocks text)
    let #[block] := blocks | throw (IO.userError "expected a single PKCS#8 PEM block")
    unless block.label == "PRIVATE KEY" do throw (IO.userError "expected unencrypted PKCS#8")
    pure block.der
  unless der.size == 48 && der.extract 0 16 == HaclStar.Hex.decode! "302e020100300506032b657004220420" do
    throw (IO.userError "expected an Ed25519 PKCS#8 private key")
  return der.extract 16 48

private def scalar (curve : HaclStar.ECDSA.Curve) (enabled : Bool) : IO (Option ByteArray) := do
  unless enabled do return none
  repeat
    let mut bytes ← IO.getRandomBytes curve.scalarBytes.toUSize
    if curve.bits == 521 then bytes := bytes.set! 0 (bytes[0]! &&& 1)
    if HaclStar.ECDSA.validScalar curve bytes then return some bytes

private def start (opts : Options) : IO Client.Output := do
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  let identity ← opts.credentials.mapM fun (cert, key) => do
    let chain ← IO.ofExcept (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile cert))
    IO.ofExcept (Identity.create chain (← readSeed key) .clientAuth now)
  let config : Client.Config := {
    clientRandom := ← IO.getRandomBytes 32
    legacySessionId := ← if opts.noMiddlebox then pure .empty else IO.getRandomBytes 32
    x25519Private := ← IO.getRandomBytes 32
    offerX25519 := opts.groups.contains .x25519
    p256Private := ← scalar .p256 (opts.groups.contains .secp256r1)
    p384Private := ← scalar .p384 (opts.groups.contains .secp384r1)
    p521Private := ← scalar .p521 (opts.groups.contains .secp521r1)
    mlkemSeed := ← if opts.groups.contains .x25519mlkem768 then some <$> IO.getRandomBytes 64 else pure none
    alpnProtocols := opts.alpn.toArray
    cipherSuites := opts.suites
    initialKeyShareGroups := opts.shares
    identity }
  match opts.verification with
  | .trust path =>
    let trustStore ← IO.ofExcept (TLS13.X509.Chain.TrustStore.decodePEM (← IO.FS.readFile path))
    IO.ofExcept (Client.startAuthenticated config { trustStore, now, hostname := opts.serverName })
  | .insecure =>
    logLine "WARNING --insecure-no-verify disables chain and hostname verification"
    let serverName := if (TLS13.X509.Hostname.parseIPLiteral opts.serverName).isSome then none
      else some opts.serverName
    IO.ofExcept (Client.start { config with serverName })

private def sendBytes (socket : TCP.Socket.Client) (bytes : ByteArray) : IO Unit := do
  unless bytes.isEmpty do (socket.send bytes).block

private def handleFailure (socket : TCP.Socket.Client) (opts : Options)
    (failure : Client.Failure) : IO Unit := do
  let desc := failure.error.fatalAlertDescription?
  match failure.error with
  | .peerAlert _ _ =>
      -- Discard even a retry ClientHello queued by this read (RFC 9846 §6.2).
      pure ()
  | _ =>
      -- Earlier records in the same feed already consumed their sequence numbers.
      sendBytes socket failure.wireBytes
      if let some code := desc then
        let alert ← IO.ofExcept (Client.sealFatalAlert failure.state code)
        sendBytes socket alert.wireBytes
  logLine s!"TLS_ERROR alert={(desc.map toString).getD "none"} msg={failure.error}"
  unless !failure.state.connected && desc.isSome && desc == opts.expectAlert do
    throw (IO.userError "unexpected TLS failure")

private def connected (opts : Options) (state : Client.State) (hrr : Bool) : IO Unit := do
  if let some code := opts.expectAlert then
    throw (IO.userError s!"handshake succeeded despite --expect-alert {code}")
  let alpn := state.alpnSelected.getD "none"
  logLine s!"CONNECTED suite={suiteName state.suite} alpn={alpn} hrr={hrr}"
  if let some (label, len) := opts.exporter then
    let bytes ← IO.ofExcept (Client.exportKeyingMaterial state label len)
    logLine s!"EXPORTER {HaclStar.Hex.encode bytes}"

private structure Response where
  size : Nat := 0
  tail : ByteArray := .empty
  matched : Bool := false

/-- A match can cross record boundaries. Keep only the suffix needed by the
next read, and allow arbitrary binary data around the expected text. -/
private def Response.add (response : Response) (expected : Option ByteArray)
    (chunk : ByteArray) : Response := Id.run do
  if chunk.isEmpty then return response
  let size := response.size + chunk.size
  let some text := expected | return { size, matched := true }
  if response.matched then return { size, matched := true }
  let bytes := response.tail ++ chunk
  let needle := text.toByteSlice
  let stop := bytes.size + 1 - text.size
  for i in [:stop] do
    if bytes.toByteSlice i (i + text.size) == needle then return { size, matched := true }
  return { size, tail := bytes.extract stop bytes.size }

#guard Id.run do
  let expected := some "OK".toUTF8
  let first := Response.add {} expected ⟨#[0xff, 0x4f]⟩
  return !first.matched && (first.add expected ⟨#[0x4b, 0xff]⟩).matched

private def exchange (socket : TCP.Socket.Client) (opts : Options) (initial : Client.Output) :
    IO Unit := do
  sendBytes socket initial.wireBytes
  let mut state := initial.state
  let mut hrr := false
  let mut peerKeyUpdated := false
  let mut sent := false
  let mut received : Response := { matched := opts.expect.isNone && opts.keyUpdate == .none && !opts.http }
  while !state.closed do
    let some chunk ← (socket.recv? opts.readSize).block
      | throw (IO.userError s!"unexpected EOF in {repr state.phase} before close_notify")
    match Client.feedWithFailure state chunk with
    | .error failure => return ← handleFailure socket opts failure
    | .ok output =>
      -- Flush Finished, retry ClientHello or reciprocal KeyUpdate before any
      -- application write. A single feed can also deliver application data.
      sendBytes socket output.wireBytes
      hrr := hrr || output.state.hrrCipherSuite?.isSome
      if !state.connected && output.state.connected then connected opts output.state hrr
      state := output.state
      unless state.connected do continue
      if state.consecutiveKeyUpdates > 0 then peerKeyUpdated := true
      if opts.keyUpdate != .none && !sent && !output.plaintext.isEmpty then
        throw (IO.userError "unexpected application data before post-KeyUpdate request")
      received := received.add opts.expect output.plaintext
      let keyUpdateReady := match opts.keyUpdate with
        | .none => true
        | .peerOnly => peerKeyUpdated
        | .reciprocal => state.sendingKeyUpdates > 0
      if !sent && keyUpdateReady then
        if opts.keyUpdate == .peerOnly && state.sendingKeyUpdates != 0 then
          throw (IO.userError "unexpected reciprocal KeyUpdate on update_not_requested")
        let request ← IO.ofExcept (Client.sealApplication state opts.request)
        sendBytes socket request.wireBytes
        state := request.state
        sent := true
      -- HTTP closes from the server side. For an interactive peer, initiate
      -- closure ourselves once the expected reply has arrived.
      if !state.localClosed && (state.peerClosed || (sent && !opts.http && received.matched)) then
        let close ← IO.ofExcept (Client.closeNotify state)
        sendBytes socket close.wireBytes
        state := close.state
  logLine s!"APP_RECV_BYTES {received.size}"
  unless sent do throw (IO.userError "missing expected KeyUpdate")
  unless received.matched do throw (IO.userError "expected response not received")
  if opts.keyUpdate == .peerOnly && state.sendingKeyUpdates != 0 then
    throw (IO.userError "unexpected reciprocal KeyUpdate")
  if opts.keyUpdate != .none then logLine "KEY_UPDATE_OK"
  logLine "CLOSED_OK"

private def tcpPair : IO (TCP.Socket.Client × TCP.Socket.Client) := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 {addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := 0})
  listener.listen 1
  let client ← TCP.Socket.Client.mk
  (client.connect (← listener.getSockName)).block
  return (client, ← listener.accept.block)

private def checkTcpUnsupported : IO Unit := do
  let (client, peer) ← tcpPair
  match ← (Tls.IO.Transport.ofTCP client).toBaseIO with
  | .ok _ => throw (IO.userError "unexpected TCP transport support")
  | .error error =>
    unless error.toString.contains "Transport.ofTCP" && error.toString.contains "unavailable" do
      throw error
  for (sender, receiver) in [(client, peer), (peer, client)] do
    (sender.send ⟨#[42]⟩).block
    unless (← (receiver.recv? 1).block) == some ⟨#[42]⟩ do
      throw (IO.userError "failed TCP capture damaged the connection")
  logLine "TCP_UNSUPPORTED_OK"

/-- The peer stays open until we have checked that aborting the TCP
transport interrupts the local read. The live gate bounds this with timeout. -/
private def checkTcpAbort : IO Unit := do
  let (client, peer) ← tcpPair
  let transport ← Tls.IO.Transport.ofTCP client
  -- Register synchronously with libuv. Keep only the result task so
  -- cancelRecv can drop the last reference to the read promise.
  let reader := (← client.native.recv? 1).result?
  if ← IO.hasFinished reader then
    throw (IO.userError "TCP receive was not pending before abort")
  transport.close
  unless reader.get matches none | some (.error _) | some (.ok none) do
    throw (IO.userError "TCP abort delivered data")
  if (← (transport.recv 1).toBaseIO).isOk then
    throw (IO.userError "TCP transport still readable after abort")
  unless (← (peer.recv? 1).block).isNone do
    throw (IO.userError "TCP abort left peer waiting for EOF")
  logLine "TCP_ABORT_OK"

def main (args : List String) : IO Unit := do
  if args == ["--check-tcp-abort"] then return ← checkTcpAbort
  if args == ["--check-tcp-unsupported"] then return ← checkTcpUnsupported
  let opts ← IO.ofExcept (parseArgs args)
  let initial ← start opts
  let socket ← TCP.Socket.Client.mk
  (socket.connect opts.address).block
  try
    exchange socket opts initial
  finally
    try socket.shutdown.block catch _ => pure ()
