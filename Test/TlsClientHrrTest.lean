import HaclStar.Hex
import HaclStar.P256
import HaclStar.Sha256
import Tls.Client
import Tls.Server

/-!
Client-side HelloRetryRequest (RFC 8446 §4.1.4).

`Client.Config.deferredGroups` advertises configured groups in supported_groups
without a first-flight key share. The client then:

- answers a HelloRetryRequest with a second ClientHello that carries exactly the
  requested share, which this repository's server accepts as a valid retry
  (`Tls.Server.checkRetryClientHello`), and completes the handshake with that
  server against both a classical and a hybrid retry;
- keeps the transcript as `message_hash(ClientHello1) ‖ HelloRetryRequest ‖
  ClientHello2` and echoes a cookie verbatim, including in a cookie-only
  HelloRetryRequest without key_share;
- refuses each RFC 8446 §4.1.4 violation: a second HelloRetryRequest, a group
  it already shared or never offered, a cipher suite it did not offer, a changed
  session id, an extension not allowed there, a malformed cookie, and a retry
  that would not change the ClientHello;
- after a retry, refuses a ServerHello that changes the group or the suite.
-/

open HaclStar Tls

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def fill (count : Nat) (octet : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count octet)

private def u16 (value : Nat) : ByteArray :=
  ByteArray.mk #[(value >>> 8).toUInt8, value.toUInt8]

private def vec8 (bytes : ByteArray) : ByteArray :=
  ByteArray.mk #[bytes.size.toUInt8] ++ bytes

private def vec16 (bytes : ByteArray) : ByteArray := u16 bytes.size ++ bytes

private def ext (extensionType : Nat) (data : ByteArray) : ByteArray :=
  u16 extensionType ++ vec16 data

private def sessionId : ByteArray := fill 32 0x5e

private def p256Private : ByteArray := fill 32 0x53

/-- A HelloRetryRequest with explicit fields, so malformed variants are easy. -/
private def hrrMessage (group : Nat) (suite : Nat := 0x1301) (sid : ByteArray := sessionId)
    (extra : ByteArray := .empty) (keyShare : Bool := true) : Handshake.Message :=
  let extensions := ext 43 (u16 0x0304) ++
    (if keyShare then ext 51 (u16 group) else .empty) ++ extra
  let body := u16 0x0303 ++ Handshake.helloRetryRequestRandom ++ vec8 sid ++ u16 suite ++
    ByteArray.mk #[0] ++ vec16 extensions
  match Handshake.frame Handshake.serverHelloType body with
  | .ok message => message
  | .error _ => default

private def record (message : Handshake.Message) : ByteArray :=
  match Record.encodePlaintext .handshake message.encoded with
  | .ok bytes => bytes
  | .error _ => .empty

private def startClient (p256 : Bool := true) (x25519Share : Bool := true)
    (p256Share : Bool := false) : IO (Client.State × Handshake.Message) := do
  match Client.start {
      clientRandom := fill 32 0x51
      x25519Private := fill 32 0x52
      p256Private := if p256 then some p256Private else none
      deferredGroups := (if x25519Share then #[] else #[.x25519]) ++
        (if p256Share then #[] else #[.secp256r1])
      cipherSuites := #[.aes128GcmSha256, .chacha20Poly1305Sha256]
      legacySessionId := sessionId
      serverName := some "plc.example" } with
  | .error error => throw (IO.userError s!"start: {error}")
  | .ok output =>
    match Handshake.decode (output.wireBytes.extract 5 output.wireBytes.size) with
    | .ok hello => pure (output.state, hello)
    | .error error => throw (IO.userError s!"ClientHello: {error}")

/-- The single handshake message carried by plaintext record bytes. -/
private def onlyMessage (wire : ByteArray) : IO Handshake.Message := do
  match ({} : Record.Decoder).feed wire with
  | .ok (_, #[raw]) =>
    match Handshake.decode raw.fragment with
    | .ok message => pure message
    | .error error => throw (IO.userError s!"handshake decode: {error}")
  | .ok (_, records) => throw (IO.userError s!"expected one record, got {records.size}")
  | .error error => throw (IO.userError s!"record decode: {error}")

private def parseHello (message : Handshake.Message) : IO Handshake.ClientHello :=
  match Handshake.parseClientHello message with
  | .ok hello => pure hello
  | .error error => throw (IO.userError s!"parseClientHello: {error}")

private def expectError (label : String) (result : Except Client.Error Client.Output)
    (expected : Client.Error → Bool) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: accepted")
  | .error error =>
    check s!"{label}: wrong error {error}" (expected error)

private def isIllegal : Client.Error → Bool
  | .illegalParameter _ => true
  | _ => false

private def retryToP256 : IO Unit := do
  let (state, ch1Message) ← startClient
  let ch1 ← parseHello ch1Message
  check "first ClientHello shares only X25519"
    (ch1.keyShares.map (·.group) == #[.x25519])
  check "first ClientHello advertises P-256"
    (ch1.supportedGroups == #[.x25519, .secp256r1])
  let hrr := hrrMessage 0x0017
  let output ← match Client.feed state (record hrr) with
    | .ok output => pure output
    | .error error => throw (IO.userError s!"HelloRetryRequest refused: {error}")
  check "client did not record the retry" output.state.helloRetried
  let ch2Message ← onlyMessage output.wireBytes
  let ch2 ← parseHello ch2Message
  let some p256Public := HaclStar.P256.publicKey p256Private
    | throw (IO.userError "P-256 public key")
  check "second ClientHello key_share is not exactly the P-256 share"
    (ch2.keyShares.size == 1 && ch2.keyShares[0]!.group == .secp256r1 &&
      ch2.keyShares[0]!.keyExchange == p256Public)
  match Server.checkRetryClientHello ch1 ch2 .secp256r1 with
  | .ok () => pure ()
  | .error error => throw (IO.userError s!"server refuses the retry ClientHello: {error}")
  let messageHash ← match Handshake.frame Handshake.messageHashType
      (sha256 ch1Message.encoded) with
    | .ok message => pure message
    | .error error => throw (IO.userError error)
  check "transcript is not message_hash(CH1) || HRR || CH2"
    (output.state.transcript == messageHash.encoded ++ hrr.encoded ++ ch2Message.encoded)
  check "retry did not narrow the suites and groups"
    (output.state.offeredCipherSuites == #[0x1301] &&
      output.state.offeredKeyShareGroups == #[.secp256r1])
  expectError "second HelloRetryRequest" (Client.feed output.state (record hrr)) fun
    | .unexpectedHandshake _ _ => true
    | _ => false
  -- After the retry, the ServerHello must keep the retry's group and suite.
  let serverHello (group : Handshake.NamedGroup) (share : ByteArray) (suite : UInt16) :=
    match Handshake.encodeServerHello (fill 32 0x77) sessionId group share suite with
    | .ok message => record message
    | .error _ => .empty
  expectError "ServerHello switched back to X25519"
    (Client.feed output.state (serverHello .x25519 (HaclStar.X25519.base (fill 32 0x66)) 0x1301))
    isIllegal
  expectError "ServerHello changed the cipher suite"
    (Client.feed output.state (serverHello .secp256r1 p256Public 0x1303)) isIllegal

private def cookieEcho : IO Unit := do
  let (state, ch1Message) ← startClient
  let cookie := vec16 (ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8, 9])
  match Client.feed state (record (hrrMessage 0x0017 (extra := ext 44 cookie))) with
  | .error error => throw (IO.userError s!"HelloRetryRequest with cookie refused: {error}")
  | .ok output =>
    let ch2 ← parseHello (← onlyMessage output.wireBytes)
    check "cookie not echoed verbatim"
      (ch2.extensions.any fun e => e.extensionType == 44 && e.data == cookie)
    -- Apart from the cookie, still a valid retry of the first ClientHello.
    let ch1 ← parseHello ch1Message
    let withoutCookie := { ch2 with
      extensions := ch2.extensions.filter (·.extensionType != 44) }
    match Server.checkRetryClientHello ch1 withoutCookie .secp256r1 with
    | .ok () => pure ()
    | .error error => throw (IO.userError s!"retry with cookie: {error}")

private def refusals : IO Unit := do
  let (state, _) ← startClient
  expectError "retry to a group that already had a share"
    (Client.feed state (record (hrrMessage 0x001d))) isIllegal
  expectError "retry to a cipher suite the client did not offer"
    (Client.feed state (record (hrrMessage 0x0017 (suite := 0x1304)))) isIllegal
  expectError "retry with a different session id"
    (Client.feed state (record (hrrMessage 0x0017 (sid := fill 32 0x00)))) isIllegal
  expectError "retry with an extension the client did not offer"
    (Client.feed state (record (hrrMessage 0x0017 (extra := ext 16 (vec16 (vec8 "h2".toUTF8))))))
    fun
      | .handshakeCodec _ => true
      | _ => false
  expectError "retry with a malformed cookie"
    (Client.feed state (record (hrrMessage 0x0017 (extra := ext 44 (u16 5 ++ fill 2 0)))))
    fun
      | .handshakeCodec _ => true
      | _ => false
  let (noP256, _) ← startClient (p256 := false)
  expectError "retry to P-256 when the client did not offer it"
    (Client.feed noP256 (record (hrrMessage 0x0017))) isIllegal

/-- With an empty first key_share (`x25519KeyShare := false`, as the probe's
`--hrr` sends), a retry to either advertised group is legal and the second
ClientHello carries that group's share. -/
private def emptyShareRetry : IO Unit := do
  for (groupId, group) in [(0x001d, Handshake.NamedGroup.x25519), (0x0017, .secp256r1)] do
    let (state, ch1Message) ← startClient (x25519Share := false)
    let ch1 ← parseHello ch1Message
    check "first ClientHello key_share is not empty" ch1.keyShares.isEmpty
    check "first ClientHello does not advertise both groups"
      (ch1.supportedGroups == #[.x25519, .secp256r1])
    match Client.feed state (record (hrrMessage groupId)) with
    | .error error => throw (IO.userError s!"retry to {groupId} after an empty key_share: {error}")
    | .ok output =>
      let ch2 ← parseHello (← onlyMessage output.wireBytes)
      let expected := match group with
        | .x25519 => HaclStar.X25519.base (fill 32 0x52)
        | _ => (HaclStar.P256.publicKey p256Private).getD .empty
      check s!"second ClientHello share for {groupId}"
        (ch2.keyShares.size == 1 && ch2.keyShares[0]!.group == group &&
          ch2.keyShares[0]!.keyExchange == expected)
      match Server.checkRetryClientHello ch1 ch2 group with
      | .ok () => pure ()
      | .error error => throw (IO.userError s!"server refuses the retry to {groupId}: {error}")

/-- With only the P-256 share in the first flight (X25519 advertised), a retry
to X25519 yields a second ClientHello with the X25519 share; a retry to the
already-shared P-256 is refused. -/
private def p256OnlyRetry : IO Unit := do
  let (state, ch1Message) ← startClient (x25519Share := false) (p256Share := true)
  let ch1 ← parseHello ch1Message
  check "first ClientHello is not P-256-only"
    (ch1.keyShares.map (·.group) == #[.secp256r1] &&
      ch1.supportedGroups == #[.x25519, .secp256r1])
  expectError "retry to the already-shared P-256"
    (Client.feed state (record (hrrMessage 0x0017))) isIllegal
  match Client.feed state (record (hrrMessage 0x001d)) with
  | .error error => throw (IO.userError s!"retry to X25519 after a P-256-only flight: {error}")
  | .ok output =>
    let ch2 ← parseHello (← onlyMessage output.wireBytes)
    check "second ClientHello is not the X25519 share"
      (ch2.keyShares.size == 1 && ch2.keyShares[0]!.group == .x25519 &&
        ch2.keyShares[0]!.keyExchange == HaclStar.X25519.base (fill 32 0x52))
    match Server.checkRetryClientHello ch1 ch2 .x25519 with
    | .ok () => pure ()
    | .error error => throw (IO.userError s!"server refuses the retry to X25519: {error}")

/-- A cookie-only HelloRetryRequest (no key_share), as
`openssl s_server -stateless` sends when the first share was acceptable: the
second ClientHello is the first one plus the cookie, the offered groups stay,
and the suite narrows. One with neither key_share nor cookie is refused. -/
private def cookieOnlyRetry : IO Unit := do
  let (state, ch1Message) ← startClient
  let ch1 ← parseHello ch1Message
  let cookie := vec16 (ByteArray.mk #[0xc0, 0x0c, 0x1e])
  match Client.feed state (record (hrrMessage 0 (keyShare := false) (extra := ext 44 cookie))) with
  | .error error => throw (IO.userError s!"cookie-only HelloRetryRequest refused: {error}")
  | .ok output =>
    let ch2 ← parseHello (← onlyMessage output.wireBytes)
    check "cookie-only retry: second ClientHello is not the first plus the cookie"
      (ch2.extensions.filter (·.extensionType != 44) == ch1.extensions &&
        ch2.extensions.any (fun e => e.extensionType == 44 && e.data == cookie) &&
        ch2.random == ch1.random && ch2.legacySessionId == ch1.legacySessionId &&
        ch2.cipherSuites == ch1.cipherSuites)
    check "cookie-only retry changed the offered groups or kept both suites"
      (output.state.offeredKeyShareGroups == #[.x25519] &&
        output.state.offeredCipherSuites == #[0x1301])
  expectError "HelloRetryRequest with neither key_share nor cookie"
    (Client.feed state (record (hrrMessage 0 (keyShare := false)))) isIllegal

private def result [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def scalar (size : Nat) (value : UInt8) : ByteArray := (fill (size - 1) 0).push value

private def signingKey := HaclStar.Hex.decode!
  "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be"

/-- The whole handshake against this repository's server, which retries when
the first ClientHello lacks the share it prefers: X25519 when every share is
deferred, and the hybrid group when only that one is. -/
private def retryAgainstServer (certificate : ByteArray) : IO Unit := do
  for suite in CipherSuite.all do
    for hybrid in [false, true] do
      let config : Client.Config := {
        clientRandom := fill 32 0x51
        x25519Private := fill 32 0x52
        p256Private := some p256Private
        mlkemSeed := if hybrid then some (fill 64 19) else none
        legacySessionId := sessionId
        cipherSuites := #[suite]
        deferredGroups :=
          if hybrid then #[.x25519mlkem768] else #[.x25519, .secp256r1] }
      let expected : Handshake.NamedGroup := if hybrid then .x25519mlkem768 else .x25519
      let initial ← result (Client.start config)
      let server := Server.start {
        serverRandom := fill 32 51, x25519Private := fill 32 68
        p256Private := some (scalar 32 4)
        mlkemEntropy := if hybrid then some (fill 32 23) else none
        certificateChain := #[certificate]
        signingKey := .ed25519 signingKey, cipherSuites := [suite] }
      let retried ← result (Server.feed server initial.wireBytes)
      check "server did not retry"
        (retried.state.phase == .waitingSecondClientHello &&
          retried.state.retryGroup? == some expected)
      let second ← result (Client.feed initial.state retried.wireBytes)
      check "client did not answer the retry" (second.state.helloRetried && !second.wireBytes.isEmpty)
      let flight ← result (Server.feed retried.state second.wireBytes)
      check "server did not select the retry group" (flight.state.groupSelected == some expected)
      let finished ← result (Client.feed second.state flight.wireBytes)
      check "client handshake after a retry did not complete" finished.state.connected
      let connected ← result (Server.feed flight.state finished.wireBytes)
      check "server handshake after a retry did not complete" connected.state.connected
      let request := (fill 2048 0).push 255
      let sent ← result (Client.sealApplication finished.state request)
      let received ← result (Server.feed connected.state sent.wireBytes)
      check "request plaintext changed after a retry" (received.plaintext == request)
      let response := (fill 1025 255).push 0
      let replied ← result (Server.sealApplication received.state response)
      let accepted ← result (Client.feed sent.state replied.wireBytes)
      check "response plaintext changed after a retry" (accepted.plaintext == response)

def main (args : List String) : IO Unit := do
  let [certificatePath] := args | throw (IO.userError "expected Ed25519 certificate fixture")
  let chain ← result (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile certificatePath))
  let some certificate := chain[0]? | throw (IO.userError "empty certificate fixture")
  retryAgainstServer certificate
  cookieOnlyRetry
  retryToP256
  cookieEcho
  refusals
  emptyShareRetry
  p256OnlyRetry
  IO.println "client HelloRetryRequest: server retries, cookie echo and refusals passed"
