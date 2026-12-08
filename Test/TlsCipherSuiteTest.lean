import Tls.Client
import Tls.Server
import HaclStar.Hex

open Tls

private def resolveFixture (path : String) : IO String := do
  if ← System.FilePath.pathExists path then pure path
  else pure ("../tls13-lean+/" ++ path)

private def check (value : Bool) (label : String) : IO Unit :=
  unless value do throw (IO.userError label)

@[nospecialize] private def result [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def bytes (size : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate size value⟩

private def keys (value : Option Record.TrafficKeys) : IO Record.TrafficKeys :=
  match value with
  | some value => pure value
  | none => throw (IO.userError "missing connected traffic keys")

private def checkKeys (suite : CipherSuite) (state : Record.TrafficKeys) : IO Unit := do
  check (state.suite == suite && state.key.size == suite.keyLength &&
    state.secret.size == suite.hash.length && state.iv.size == 12) "selected record parameters changed"

private def handshake (certificate : ByteArray) (suite : CipherSuite) : IO Unit := do
  let clientConfig : Client.Config := {
    clientRandom := bytes 32 0x11, x25519Private := bytes 32 0x22,
    legacySessionId := bytes 32 0x55, serverName := some "localhost",
    cipherSuites := #[suite] }
  let serverConfig : Server.Config := {
    serverRandom := bytes 32 0x33, x25519Private := bytes 32 0x44,
    certificateChain := #[certificate],
    signingKey := .ed25519 (HaclStar.Hex.decode! "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be"),
    cipherSuites := [suite], hasAesGcmHardware := true }
  let hello ← result (Client.start clientConfig)
  let flight ← result (Server.feed (Server.start serverConfig) hello.wireBytes)
  check (flight.state.cipherSuiteSelected == some suite.code && flight.state.suite == suite)
    "server did not select forced suite"
  let expected ← match flight.state.expectedClientFinished? with
    | some value => pure value
    | none => throw (IO.userError "missing expected Finished")
  check (expected.size == suite.hash.length) "Finished digest width does not match suite"
  let handshakeKeys ← keys flight.state.readKeys?
  checkKeys suite handshakeKeys
  let wrongFinished := expected.set! 0 (expected[0]! ^^^ 1)
  let badMessage ← result (Handshake.encodeFinished wrongFinished suite.hash)
  let (_, badWire) ← result (Record.«seal» handshakeKeys .handshake badMessage.encoded)
  match Server.feed flight.state badWire with
  | .error .clientFinishedMismatch => pure ()
  | _ => throw (IO.userError "authenticated but invalid Finished was accepted")
  -- A different digest width must fail even when its record authenticates.
  let wrongWidth := if suite.hash.length == 48 then 32 else 48
  let shortMessage ← result (Handshake.frame Handshake.finishedType (bytes wrongWidth 0))
  let (_, shortWire) ← result (Record.«seal» handshakeKeys .handshake shortMessage.encoded)
  check (!(Server.feed flight.state shortWire).isOk) "wrong Finished width accepted"
  let finished ← result (Client.feed hello.state flight.wireBytes)
  check (finished.state.connected && finished.state.suite == suite) "client handshake did not finish"
  let connected ← result (Server.feed flight.state finished.wireBytes)
  check connected.state.connected "server handshake did not finish"
  checkKeys suite (← keys connected.state.writeKeys?)
  checkKeys suite (← keys finished.state.writeKeys?)
  let data := bytes Record.maxPlaintextLength 0xa5
  let sent ← result (Client.sealApplication finished.state data)
  let received ← result (Server.feed connected.state sent.wireBytes)
  check (received.plaintext == data) "client application bytes changed"
  check (!(Server.feed received.state sent.wireBytes).isOk) "replayed application record accepted"
  let corrupted := sent.wireBytes.set! (sent.wireBytes.size - 1)
    (sent.wireBytes[sent.wireBytes.size - 1]! ^^^ 1)
  match Server.feed connected.state corrupted with
  | .error (.recordLayer .authenticationFailed) => pure ()
  | _ => throw (IO.userError "tampered application record was accepted")
  let reply ← result (Server.sealApplication received.state data)
  let delivered ← result (Client.feed sent.state reply.wireBytes)
  check (delivered.plaintext == data) "server application bytes changed"
  let oldKeys ← keys delivered.state.writeKeys?
  let updateMessage ← result (Handshake.encodeKeyUpdate .updateRequested)
  let (advanced, updateWire) ← result (Record.«seal» oldKeys .handshake updateMessage.encoded)
  let nextKeys ← result advanced.update
  checkKeys suite nextKeys
  check (nextKeys.seq == 0 && nextKeys.key != oldKeys.key && nextKeys.secret != oldKeys.secret)
    "KeyUpdate retained previous epoch"
  let updatedServer ← result (Server.feed reply.state updateWire)
  check (!updatedServer.wireBytes.isEmpty) "requested KeyUpdate omitted acknowledgement"
  check (!(Server.feed updatedServer.state sent.wireBytes).isOk) "previous epoch record accepted after KeyUpdate"
  let updatedClient ← result (Client.feed {delivered.state with writeKeys? := some nextKeys}
    updatedServer.wireBytes)
  let afterUpdate ← result (Client.sealApplication updatedClient.state "new epoch".toUTF8)
  let accepted ← result (Server.feed updatedServer.state afterUpdate.wireBytes)
  check (accepted.plaintext == "new epoch".toUTF8) "post-update traffic failed"
  checkKeys suite (← keys accepted.state.readKeys?)
  let lastReply ← result (Server.sealApplication accepted.state "reply epoch".toUTF8)
  let lastRead ← result (Client.feed afterUpdate.state lastReply.wireBytes)
  check (lastRead.plaintext == "reply epoch".toUTF8) "post-update reply failed"
  checkKeys suite (← keys lastRead.state.readKeys?)
  let closed ← result (Server.closeNotify lastReply.state)
  let closeRead ← result (Client.feed lastRead.state closed.wireBytes)
  check closeRead.state.peerClosed "authenticated close_notify failed"

def main : IO Unit := do
  let pem ← IO.FS.readFile (← resolveFixture "Test/Fixtures/Tls/server_cert.pem")
  let chain ← result (TLS13.X509.PEM.decodeCertificates pem)
  let some certificate := chain[0]? | throw (IO.userError "missing test certificate")
  for suite in CipherSuite.all do
    for size in [0,16,31,32,47,48,49] do
      if size != suite.hash.length then
        check (!(Record.deriveTrafficKeys (bytes size 1) suite).isOk) "incorrect traffic-secret width admitted"
    let state ← result (Record.deriveTrafficKeys (bytes suite.hash.length 0x42) suite)
    checkKeys suite state
    for bad in [0,15,16,31,32,33] do
      if bad != suite.keyLength then
        check (!(Record.«seal» {state with key := bytes bad 0} .applicationData .empty).isOk)
          "incorrect AEAD key width admitted"
    let state := {state with seq := 18446744073709551615}
    check (!(Record.«seal» state .applicationData .empty).isOk) "sequence exhaustion accepted"
    handshake certificate suite
  IO.println "TLS cipher suites: full handshakes, both directions, digest/key widths, tampering and key updates passed"
