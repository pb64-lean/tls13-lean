import Std.Async.TCP
import Std.Time
import HaclStar.Hex
import Tls.Client

/-!
A one-shot socket shell around the sans-I/O TLS client, for interoperability
checks against an independently implemented TLS 1.3 server. It exists for
`Test/interop/client_interop_test.sh` (OpenSSL `s_server`), not as a hermetic
unit test. With OpenSSL:

```
openssl s_server -accept 8443 -tls1_3 -cert cert.pem -key key.pem
bazel run //Test:tls_external_client -- 8443
```

The client offers every cipher suite and shares X25519, P-256, P-384 and P-521,
so the server's `-ciphersuites` and `-groups` choose. Options:

* `--suite aes128|aes256|chacha20`: offer only that cipher suite.
* `--mtls`: authenticate with the `Test/Fixtures/Identity` client certificate
  and Ed25519 key when the server sends a CertificateRequest, after validating
  the server's chain against that directory's root for the name `localhost`.

It completes the handshake and prints `CONNECTED suite=<code>`, then
`EXPORTER <hex>`: 32 bytes of the RFC 8446 exporter for the label
`EXPORTER-tls13-lean-test` and an empty context (compare with `openssl s_server
-keymatexport EXPORTER-tls13-lean-test -keymatexportlen 32`). It sends the line
`hello from tls13-lean`, prints the server's first line as `REPLY <line>`, and
sends close_notify. Without `--mtls` the server certificate is not validated
(no `peerAuth`); its CertificateVerify signature always is. The ephemeral
scalars are fixed test values: never use this against a real peer.
-/

open Std
open Std.Async
open Tls

private def fill (count : Nat) (octet : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count octet)

private def sendBytes (socket : TCP.Socket.Client) (bytes : ByteArray) : IO Unit := do
  unless bytes.isEmpty do
    (socket.send bytes).block

private def orThrow [ToString ε] (label : String) : Except ε α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: {error}")

/-- Feed server bytes until `done` holds, accumulating decrypted application data. -/
private partial def pump (socket : TCP.Socket.Client) (state : Client.State)
    (received : ByteArray) (done : Client.State → ByteArray → Bool) :
    IO (Client.State × ByteArray) := do
  if done state received then
    return (state, received)
  let some chunk ← (socket.recv? 16384).block
    | throw (IO.userError "server closed the connection")
  match Client.feed state chunk with
  | .error error => throw (IO.userError s!"TLS client: {error.render}")
  | .ok output =>
    sendBytes socket output.wireBytes
    pump socket output.state (received ++ output.plaintext) done

/-- The `Test/Fixtures/Identity` client credential, and server verification
against that directory's root for `localhost` (required before a client
certificate is disclosed). -/
private def withFixtureIdentity (config : Client.Config) : IO Client.Config := do
  let dir := "Test/Fixtures/Identity"
  let firstCertificate (name : String) : IO ByteArray := do
    let certificates ← orThrow name
      (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile s!"{dir}/{name}.pem"))
    let some der := certificates[0]? | throw (IO.userError s!"{name}: no certificate")
    pure der
  let clientDer ← firstCertificate "client"
  let rootDer ← firstCertificate "root"
  let root ← orThrow "root" (TLS13.X509.Certificate.decode rootDer)
  -- An Ed25519 PKCS#8 key: the 32-byte seed follows a 16-byte prefix.
  let keyDer ← IO.FS.readBinFile s!"{dir}/client-key.der"
  unless keyDer.size == 48 do
    throw (IO.userError "client-key.der is not an Ed25519 PKCS#8 key")
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  let identity ← orThrow "client identity"
    (Identity.create #[clientDer, rootDer] (keyDer.extract 16 48) .clientAuth now true)
  pure { config with
    identity := some identity
    peerAuth := some { trustStore := { anchors := #[root] }, now, hostname := "localhost" } }

private def suiteNamed : String → Option CipherSuite
  | "aes128" => some .aes128GcmSha256
  | "aes256" => some .aes256GcmSha384
  | "chacha20" => some .chacha20Poly1305Sha256
  | _ => none

private partial def parseOptions (config : Client.Config) :
    List String → IO (Client.Config × Bool)
  | [] => pure (config, false)
  | "--suite" :: name :: rest => do
    let some suite := suiteNamed name
      | throw (IO.userError s!"unknown suite {name} (aes128, aes256 or chacha20)")
    parseOptions { config with cipherSuites := #[suite] } rest
  | "--mtls" :: rest => do
    let (config, _) ← parseOptions config rest
    pure (config, true)
  | option :: _ => throw (IO.userError s!"unknown option {option}")

def main (args : List String) : IO Unit := do
  let usage := "usage: tls_external_client PORT [--suite aes128|aes256|chacha20] [--mtls]"
  let some port := (args.headD "").toNat? | throw (IO.userError usage)
  unless port < 65536 do throw (IO.userError usage)
  let base : Client.Config := {
    clientRandom := fill 32 0x51
    x25519Private := fill 32 0x52
    p256Private := some (fill 32 0x53)
    p384Private := some (fill 48 0x54)
    p521Private := some (fill 66 0x01)
    serverName := some "localhost" }
  let (config, mtls) ← parseOptions base args.tail
  let config ← if mtls then withFixtureIdentity config else pure config
  let output ← match Client.start config with
    | .ok output => pure output
    | .error error => throw (IO.userError s!"TLS client start: {error.render}")
  let socket ← TCP.Socket.Client.mk
  (socket.connect (.v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := port.toUInt16 })).block
  sendBytes socket output.wireBytes
  let (state, _) ← pump socket output.state .empty fun state _ => state.connected
  IO.println s!"CONNECTED suite={state.suite.code}"
  match Client.exportKeyingMaterial state "EXPORTER-tls13-lean-test" 32 with
  | .ok material => IO.println s!"EXPORTER {HaclStar.Hex.encode material}"
  | .error error => throw (IO.userError s!"TLS exporter: {error.render}")
  let state ← match Client.sealApplication state "hello from tls13-lean\n".toUTF8 with
    | .ok output => sendBytes socket output.wireBytes; pure output.state
    | .error error => throw (IO.userError s!"TLS application data: {error.render}")
  let (state, reply) ← pump socket state .empty fun _ received => received.data.contains 10
  IO.println s!"REPLY {(String.fromUTF8! reply).trimAscii}"
  match Client.closeNotify state with
  | .ok output => sendBytes socket output.wireBytes
  | .error error => throw (IO.userError s!"TLS close_notify: {error.render}")
  socket.shutdown.block
