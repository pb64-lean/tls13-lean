import Std.Async.TCP
import Std.Time
import HaclStar.Hex
import Tls.Server

/-!
One-shot loopback TLS server for the external interop gate.
Run `bazel run //Test:tls_external_server -- PORT [READ-SIZE]`.
TLS13_TEST_SUITES accepts aes128, aes256, chacha20 (comma-separated), or all.
TLS13_TEST_RETRY_COOKIE forces a retry with the supplied UTF-8 cookie.
TLS13_TEST_CLIENT_CA requires client authentication against a PEM trust store.
The credentials and deterministic ephemerals are public test fixtures.
-/

open Std
open Std.Async
open Tls

private def resolveFixture (path : String) : IO String := do
  if ← System.FilePath.pathExists path then pure path
  else pure ("../tls13-lean+/" ++ path)

private def fill (count : Nat) (octet : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count octet)

/-- The interop script waits for READY on redirected stdout. -/
private def logLine (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

private def sendBytes (client : TCP.Socket.Client) (bytes : ByteArray) : IO Unit := do
  unless bytes.isEmpty do
    (client.send bytes).block

private def feed (client : TCP.Socket.Client) (state : Server.State)
    (chunk : ByteArray) : IO Server.Output := do
  match Server.feedWithFailure state chunk with
  | .error failure =>
      match failure.error with
      | .peerAlert _ _ | .clientFlightFailed _ (.peerAlert _ _) =>
          -- Discard all pending records on a peer alert (RFC 9846 §6.2).
          pure ()
      | _ =>
          -- Already sealed records consume sequence numbers before a local alert.
          sendBytes client failure.wireBytes
          if let .ok alert := Server.sealFailureAlert failure.state failure.error then
            sendBytes client alert.wireBytes
      throw (IO.userError s!"TLS server: {failure.error}")
  | .ok output =>
      sendBytes client output.wireBytes
      return output

/-- The gate sends a single GET, with no body or pipelining. -/
private def validRequest (request : String) : Bool := Id.run do
  let [head, ""] := request.splitOn "\r\n\r\n" | return false
  let line :: headers := head.splitOn "\r\n" | return false
  let ["GET", path, "HTTP/1.1"] := line.splitOn " " | return false
  unless path.startsWith "/" && path.toList.all (fun c => c > ' ' && c ≤ '~') do
    return false
  let mut hasHost := false
  for header in headers do
    let name := (header.takeWhile (· != ':')).toString
    unless !name.isEmpty && header.contains ':' &&
        name.toList.all (fun c => c.isAlphanum || c == '-') &&
        header.toList.all (fun c => c == '\t' || (c ≥ ' ' && c ≤ '~')) do
      return false
    let value := (header.drop (name.length + 1)).trimAscii
    match name.toLower with
    | "host" =>
      if hasHost || value.isEmpty then return false
      hasHost := true
    | "content-length" => if value != "0" then return false
    | "transfer-encoding" => return false
    | _ => pure ()
  return hasHost

#guard validRequest "GET / HTTP/1.1\r\nHost: localhost\r\n\r\n"
#guard !validRequest "garbage\r\n\r\n"
#guard !validRequest "GET / HTTP/1.1\r\nHost: localhost\r\n"
#guard !validRequest "GET / HTTP/1.1\r\nHost: localhost\r\nContent-Length: 1\r\n\r\n"

private def serve (client : TCP.Socket.Client) (readSize : UInt64)
    (config : Server.Config) : IO Unit := do
  let mut state := Server.start config
  let mut request := ByteArray.empty
  -- Finished, application records and close_notify can share one TCP read.
  while !state.peerClosed do
    let some chunk ← (client.recv? readSize).block
      | throw (IO.userError s!"unexpected EOF in {repr state.phase}")
    let output ← feed client state chunk
    if state.phase == .waitingClientHello && output.state.phase == .waitingSecondClientHello then
      logLine s!"HRR cookie={output.state.expectedCookie?.isSome} share={output.state.retryGroup?.isSome}"
    if !state.connected && output.state.connected then
      logLine s!"NEGOTIATED suite={repr output.state.suite} group={repr output.state.groupSelected}"
      if config.clientAuth.isSome then
        unless output.state.clientCertificateVerified && output.state.verifiedPeerChain?.isSome do
          throw (IO.userError "required mTLS completed without a verified client path")
      logLine s!"CLIENT_CERTIFICATES {output.state.peerCertificates.size}"
    state := output.state
    unless output.plaintext.isEmpty do
      request := request ++ output.plaintext
      if request.size > 65536 then throw (IO.userError "HTTP request too large")
      let some text := String.fromUTF8? request
        | throw (IO.userError "invalid HTTP request encoding")
      if text.contains "\r\n\r\n" then break

  logLine s!"APP_RECV_BYTES {request.size}"
  if request.isEmpty then
    -- A handshake-only s_client </dev/null sends close_notify without HTTP.
    if state.alpnSelected == some "http/1.1" then
      throw (IO.userError "peer closed without sending the negotiated HTTP request")
  else
    unless (String.fromUTF8? request).any validRequest do
      throw (IO.userError "invalid or incomplete HTTP/1.1 GET")
    let response :=
      "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nOK".toUTF8
    let responded ← IO.ofExcept (Server.sealApplication state response)
    sendBytes client responded.wireBytes
    state := responded.state
  let closed ← IO.ofExcept (Server.closeNotify state)
  sendBytes client closed.wireBytes

private def parseArgs (args : List String) : IO (UInt16 × UInt64) := do
  let (encodedPort, encodedReadSize) ←
    match args with
    | [port] => pure (port, "16384")
    | [port, readSize] => pure (port, readSize)
    | _ => throw (IO.userError "usage: tls_external_server PORT [READ-SIZE]")
  let some port := encodedPort.toNat?
    | throw (IO.userError s!"invalid TCP port: {encodedPort}")
  unless port > 0 && port ≤ 65535 do
    throw (IO.userError s!"TCP port out of range: {encodedPort}")
  let some readSize := encodedReadSize.toNat?
    | throw (IO.userError s!"invalid read size: {encodedReadSize}")
  unless readSize > 0 && readSize < UInt64.size do
    throw (IO.userError "read size out of range")
  pure (UInt16.ofNat port, UInt64.ofNat readSize)

private def testSuites : IO (List CipherSuite) := do
  let suites := (← IO.getEnv "TLS13_TEST_SUITES").getD "all"
  if suites == "all" then return CipherSuite.all
  (suites.splitOn ",").mapM fun
    | "aes128" => pure .aes128GcmSha256
    | "aes256" => pure .aes256GcmSha384
    | "chacha20" => pure .chacha20Poly1305Sha256
    | name => throw (IO.userError s!"unknown TLS13_TEST_SUITES entry: {name}")

def main (args : List String) : IO Unit := do
  let (port, readSize) ← parseArgs args
  let pem ← IO.FS.readFile (← resolveFixture "Test/Fixtures/Tls/server_cert.pem")
  let certificateChain ← IO.ofExcept (TLS13.X509.PEM.decodeCertificates pem)
  let config : Server.Config := {
    serverRandom := fill 32 0x33
    x25519Private := fill 32 0x44
    p256Private := some (fill 32 0x45)
    certificateChain
    signingKey := .ed25519
      (HaclStar.Hex.decode! "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be")
    alpnProtocols := ["http/1.1"]
    cipherSuites := ← testSuites
    retryCookie := (← IO.getEnv "TLS13_TEST_RETRY_COOKIE").map String.toUTF8
  }
  let config ← match ← IO.getEnv "TLS13_TEST_CLIENT_CA" with
    | none => pure config
    | some path => do
      let pem ← IO.FS.readFile path
      let trustStore ← IO.ofExcept (TLS13.X509.Chain.TrustStore.decodePEM pem)
      let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
      pure { config with clientAuth := some { trustStore, now } }

  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 {
    addr := Std.Net.IPv4Addr.ofParts 127 0 0 1
    port
  })
  listener.listen 1
  logLine s!"READY 127.0.0.1:{port}"

  let client ← listener.accept.block
  try
    serve client readSize config
  finally
    try (client.shutdown).block catch _ => pure ()
