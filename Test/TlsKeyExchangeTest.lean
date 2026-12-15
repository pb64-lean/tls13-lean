import Tls.Client
import Tls.Hybrid
import Tls.Server
import HaclStar.Hex

open Tls

/-! Drive the actual client/server machines with explicit disposable ephemerals.
The ClientHello modifier reads and rebuilds the public codec structure; it does
not search for fixed offsets or a particular default extension/offer list. -/

@[nospecialize] private def same [BEq α] (left right : α) : Bool := BEq.beq left right
local infix:50 (priority := high) " == " => same

private def check (value : Bool) (label : String) : IO Unit :=
  unless value do throw (IO.userError label)

@[nospecialize] private def result [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def need (value : Option α) : IO α :=
  match value with
  | some value => pure value
  | none => throw (IO.userError "missing key-exchange test value")

private def bytes (size : Nat) (value : UInt8) : ByteArray := ⟨Array.replicate size value⟩
private def scalar (size : Nat) (value : UInt8) : ByteArray := (bytes (size-1) 0).push value
private def groups : Array Handshake.NamedGroup := #[.x25519,.secp256r1,.secp384r1,.secp521r1]
private def ids : List UInt16 := groups.toList.map (·.toUInt16)
private def signingKey := HaclStar.Hex.decode!
  "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be"

private def clientConfig (suite : CipherSuite) : Client.Config := {
  clientRandom := bytes 32 17, x25519Private := bytes 32 34
  p256Private := some (scalar 32 1), p384Private := some (scalar 48 2)
  p521Private := some (scalar 66 3), legacySessionId := bytes 32 85
  cipherSuites := #[suite] }

private def serverConfig (certificate : ByteArray) (suite : CipherSuite) : Server.Config := {
  serverRandom := bytes 32 51, x25519Private := bytes 32 68
  p256Private := some (scalar 32 4), p384Private := some (scalar 48 5)
  p521Private := some (scalar 66 6), certificateChain := #[certificate]
  signingKey := .ed25519 signingKey, cipherSuites := [suite] }

private def clientHello (initial : Client.Output) : IO Handshake.ClientHello := do
  let (_,records) ← result (({} : Record.Decoder).feed initial.wireBytes)
  check (records.size == 1) "expected one initial ClientHello record"
  let record ← need records[0]?
  let (message,rest) ← result (Handshake.decodeOne record.fragment)
  check rest.isEmpty "ClientHello record contained another message"
  result (Handshake.parseClientHello message)

private def offered (hello : Handshake.ClientHello) (group : Handshake.NamedGroup) : IO ByteArray := do
  return (← need (hello.keyShares.find? (·.group == group))).keyExchange

private def modifyHello (initial : Client.Output) (groupIds : List UInt16)
    (shares : List (UInt16 × ByteArray)) (random : Option ByteArray := none) : IO Client.Output := do
  let hello ← clientHello initial
  let groupData ← result (Handshake.encodeVector16 (Handshake.uint16ListBytes groupIds))
  let shareData ← result (Handshake.encodeVector16 (Handshake.keyShareEntriesBytes shares))
  let extensions := hello.extensions.toList.map fun extension =>
    if extension.extensionType == Handshake.supportedGroupsExtension then
      { extension with data := groupData }
    else if extension.extensionType == Handshake.keyShareExtension then
      { extension with data := shareData }
    else extension
  let message ← result (Handshake.frame Handshake.clientHelloType
    (Handshake.clientHelloBody (random.getD hello.random) hello.legacySessionId
      hello.cipherSuites.toList extensions))
  let wire ← result (Record.encodePlaintext .handshake message.encoded)
  let offeredGroups := shares.filterMap fun share => Handshake.NamedGroup.ofUInt16? share.1
  return { initial with wireBytes := wire, state := { initial.state with
    transcript := message.encoded, offeredKeyShareGroups := offeredGroups.toArray } }

private def firstMessage (wire : ByteArray) : IO Handshake.Message := do
  let (_,records) ← result (({} : Record.Decoder).feed wire)
  let first ← need records[0]?
  check (first.contentType == .handshake) "first response record is not a plaintext handshake"
  let (message,rest) ← result (Handshake.decodeOne first.fragment)
  check rest.isEmpty "first response record has unexpected trailing handshake data"
  return message

private def serverCleared (state : Server.State) : Bool :=
  state.x25519Private.isEmpty && state.p256Private.isNone &&
    state.p384Private.isNone && state.p521Private.isNone && state.mlkemEntropy.isNone &&
    state.signingKey.isNone

private def clientCleared (state : Client.State) : Bool :=
  state.x25519Private.isEmpty && state.p256Private.isNone &&
    state.p384Private.isNone && state.p521Private.isNone && state.mlkemKeys.isNone

private def finish (initial : Client.Output) (flight : Server.Output)
    (group : Handshake.NamedGroup) : IO Unit := do
  let hello ← result (Handshake.parseServerHello (← firstMessage flight.wireBytes))
  check (hello.selectedGroup == group && flight.state.groupSelected == some group)
    "wrong selected key exchange group"
  let expectedPointBytes := if group == .x25519mlkem768 then 1120
    else if group == .x25519 then 32 else 1+2*group.sharedBytes
  check (hello.keyExchange.size == expectedPointBytes) "wrong emitted public-value width"
  let secret ← result (Client.keyExchange initial.state hello)
  check (secret.size == group.sharedBytes) "shared secret follows cipher hash instead of group"
  check (serverCleared flight.state) "server retained an ephemeral after publishing its flight"
  let finished ← result (Client.feed initial.state flight.wireBytes)
  check (finished.state.connected && clientCleared finished.state)
    "client handshake incomplete or retained ephemerals"
  let connected ← result (Server.feed flight.state finished.wireBytes)
  check (connected.state.connected && serverCleared connected.state)
    "server handshake incomplete or retained ephemerals"
  let request := (bytes 2048 0).push 255
  let sent ← result (Client.sealApplication finished.state request)
  let received ← result (Server.feed connected.state sent.wireBytes)
  check (received.plaintext == request) "ECDHE request plaintext changed"
  let response := (bytes 1025 255).push 0
  let replied ← result (Server.sealApplication received.state response)
  let accepted ← result (Client.feed sent.state replied.wireBytes)
  check (accepted.plaintext == response) "ECDHE response plaintext changed"

private def restrictedOffer : IO Unit := do
  let config : Client.Config := {
    clientRandom := bytes 32 17, x25519Private := bytes 32 34
    offerX25519 := false, p256Private := some (scalar 32 1) }
  let hello ← clientHello (← result (Client.start config))
  check (hello.supportedGroups == #[.secp256r1] && hello.keyShareGroupIds == #[Handshake.secp256r1Group])
    "P-256 only offer included an unrequested group"
  for invalid in [{ config with p256Private := none },
                  { config with initialKeyShareGroups := some #[.x25519] }] do
    match Client.start invalid with
    | .error (.handshakeCodec _) => pure ()
    | _ => throw (IO.userError "accepted an empty group list or a disabled key share")

private def handshakeMatrix (certificate : ByteArray) : IO Unit := do
  for suite in CipherSuite.all do
    let original ← result (Client.start (clientConfig suite))
    let hello ← clientHello original
    check (hello.supportedGroupIds == ids.toArray && hello.keyShareGroupIds == ids.toArray)
      "client did not emit all four configured groups"
    for group in groups do
      -- Advertise every available group, with only this actual share. Every
      -- supported existing share must avoid HRR, regardless of fixed preference.
      let initial ← modifyHello original ids [(group.toUInt16, ← offered hello group)]
      let flight ← result (Server.feed (Server.start (serverConfig certificate suite)) initial.wireBytes)
      finish initial flight group

private def selectedFailure (state : Server.State) (initial : Client.Output)
    (group : Handshake.NamedGroup) (shapeError : Bool) : IO Unit := do
  match Server.feed state initial.wireBytes with
  | .error (.invalidClientKeyShare actual _) =>
      check (shapeError && actual == group) "wrong selected-share shape failure"
  | .error .keyExchangeFailed => check (!shapeError) "expected share-shape error before arithmetic"
  | .error error => throw (IO.userError s!"unexpected selected-share failure: {error}")
  | .ok _ => throw (IO.userError "malformed selected share fell through or succeeded")

private def invalidShareOrder (state : Server.State) (hello : Client.Output) : IO Unit := do
  let .error (.illegalParameter _) := Server.feed state hello.wireBytes
    | throw (IO.userError "expected strict rejection of non-unique or unordered shares")

private def selectionCases (certificate : ByteArray) : IO Unit := do
  let suite := CipherSuite.chacha20Poly1305Sha256
  let state := Server.start (serverConfig certificate suite)
  let original ← result (Client.start (clientConfig suite))
  let hello ← clientHello original
  let compat := {state with compatProfile := .go124}
  let reverseIds := ids.reverse
  let mut reversed : List (UInt16 × ByteArray) := []
  for group in groups do reversed := (group.toUInt16, ← offered hello group) :: reversed
  let reversedHello ← modifyHello original reverseIds reversed
  let parsed ← clientHello reversedHello
  check (parsed.supportedGroupIds == reverseIds.toArray && parsed.keyShareGroupIds == reverseIds.toArray)
    "raw unordered groups/shares were normalized"
  check ((← result (Server.selectGroup state parsed)) == .x25519) "client order replaced fixed preference"
  finish reversedHello (← result (Server.feed state reversedHello.wireBytes)) .x25519

  for group in groups do
    let point ← offered hello group
    let badShape := bytes 1 4
    let badPoint := if group == .x25519 then bytes 32 0 else (bytes point.size 0).set! 0 4
    -- Only the compatibility profile selects the first duplicate.
    let badFirst ← modifyHello original [group.toUInt16]
      [(group.toUInt16,badShape),(group.toUInt16,point)]
    invalidShareOrder state badFirst
    selectedFailure compat badFirst group true
    let offCurve ← modifyHello original [group.toUInt16] [(group.toUInt16,badPoint)]
    selectedFailure state offCurve group false
    let goodFirst ← modifyHello original [group.toUInt16]
      [(group.toUInt16,point),(group.toUInt16,badShape)]
    let duplicate ← clientHello goodFirst
    check (duplicate.keyShareGroupIds == #[group.toUInt16,group.toUInt16] && duplicate.keyShares.size == 2)
      "duplicate shares were dropped during parsing"
    invalidShareOrder state goodFirst
    finish goodFirst (← result (Server.feed compat goodFirst.wireBytes)) group

  let p521 ← offered hello .secp521r1
  let ignored ← modifyHello original [Handshake.secp521r1Group]
    [(0x7a7a,bytes 1 0),(Handshake.x25519Group,bytes 1 0),(Handshake.secp521r1Group,p521)]
  let ignoredHello ← clientHello ignored
  check (ignoredHello.keyShareGroupIds == #[0x7a7a,Handshake.x25519Group,Handshake.secp521r1Group])
    "unknown or unsupported share was not preserved"
  invalidShareOrder state ignored
  finish ignored (← result (Server.feed compat ignored.wireBytes)) .secp521r1
  -- Availability is independent of the peer's order and advertised groups.
  let limited := { state with p256Private := none, p384Private := none }
  let noShares ← modifyHello original reverseIds []
  check ((← result (Server.selectGroup limited (← clientHello noShares))) == .x25519)
    "fallback preference did not retain X25519"
  let onlyLarge ← modifyHello original [Handshake.secp384r1Group,Handshake.secp521r1Group] []
  check ((← result (Server.selectGroup limited (← clientHello onlyLarge))) == .secp521r1)
    "unconfigured group selected for retry"
  let unavailable ← modifyHello original [Handshake.secp384r1Group] []
  match Server.selectGroup limited (← clientHello unavailable) with
  | .error .noSupportedGroup => pure ()
  | _ => throw (IO.userError "unavailable mutual group accepted")

private def retryFailure (state : Server.State) (hello : Client.Output) : IO Unit := do
  match Server.feed state hello.wireBytes with
  | .error (.invalidRetryClientHello _) => pure ()
  | .error error => throw (IO.userError s!"unexpected retry failure: {error}")
  | .ok _ => throw (IO.userError "changed or duplicate retry offer accepted")

private def retryCases (certificate : ByteArray) : IO Unit := do
  for suite in CipherSuite.all do
    for group in groups do
      let original ← result (Client.start (clientConfig suite))
      let point ← offered (← clientHello original) group
      let first ← modifyHello original [group.toUInt16] []
      let retried ← result (Server.feed (Server.start (serverConfig certificate suite)) first.wireBytes)
      check (retried.state.phase == .waitingSecondClientHello && retried.state.retryGroup? == some group)
        "missing share did not request exact group"
      check (!retried.state.x25519Private.isEmpty && retried.state.p256Private.isSome &&
        retried.state.p384Private.isSome && retried.state.p521Private.isSome)
        "retry discarded caller-owned ephemerals before use"
      let retryMessage ← firstMessage retried.wireBytes
      let retry ← result (Handshake.parseHelloRetryRequest retryMessage)
      check (retry.selectedGroup == some group && retry.cipherSuite == suite.code) "wrong retry group/cipher"
      let second ← modifyHello original [group.toUInt16] [(group.toUInt16,point)]
      invalidShareOrder retried.state (← modifyHello original [group.toUInt16]
        [(group.toUInt16,point),(group.toUInt16,point)])
      retryFailure retried.state (← modifyHello original ids [(group.toUInt16,point)])
      retryFailure retried.state (← modifyHello original [group.toUInt16]
        [(group.toUInt16,point)] (some (bytes 32 99)))
      -- This synthetic peer advertises exactly one group, even for NIST-only
      -- offers. Bind its custom CH2 to the matching synthetic CH1 transcript.
      let hashed ← result (Handshake.frame Handshake.messageHashType
        (suite.hash.digest first.state.transcript))
      let second := { second with state := { second.state with
        transcript := hashed.encoded ++ retryMessage.encoded ++ second.state.transcript } }
      let flight ← result (Server.feed retried.state second.wireBytes)
      finish second flight group

private def hybridCases (certificate : ByteArray) : IO Unit := do
  let group := Handshake.NamedGroup.x25519mlkem768
  let groupIds := group.toUInt16 :: ids
  for suite in CipherSuite.all do
    let config := { clientConfig suite with mlkemSeed := some (bytes 64 19) }
    let state := Server.start { serverConfig certificate suite with mlkemEntropy := some (bytes 32 23) }
    let original ← result (Client.start config)
    let hello ← clientHello original
    let share ← offered hello group
    let classical ← offered hello .x25519
    check (share.size == 1216 && share.extract 1184 1216 == classical)
      "hybrid fallback did not reuse the same X25519 ephemeral"
    check (group.sharedBytes == 64) "hybrid secret width"
    finish original (← result (Server.feed state original.wireBytes)) group

    -- Post-quantum preference precedes share availability, including when the
    -- classical share appears first in both client-controlled offer vectors.
    let reversed ← modifyHello original groupIds.reverse
      [(Handshake.x25519Group,classical),(group.toUInt16,share)]
    finish reversed (← result (Server.feed state reversed.wireBytes)) group
    let first ← result (Client.start {config with initialKeyShareGroups := some #[.x25519]})
    -- A cookie challenge reuses the best mutual share in server order.
    -- Without any such share, the hybrid retry preference still applies.
    let challenge := {state with retryCookie := some (bytes 1 1)}
    let noShares ← modifyHello original groupIds.reverse []
    check ((← result (Server.selectInitialGroup challenge (← clientHello reversed))) == group)
      "cookie challenge used client order for present shares"
    check ((← result (Server.selectInitialGroup challenge (← clientHello first))) == .x25519)
      "cookie challenge ignored a present classical share"
    check ((← result (Server.selectInitialGroup challenge (← clientHello noShares))) == group)
      "cookie challenge lost hybrid preference without shares"
    let retry ← result (Server.feed state first.wireBytes)
    check (retry.state.phase == .waitingSecondClientHello &&
      retry.state.retryGroup? == some group && retry.state.mlkemEntropy == state.mlkemEntropy)
      "present classical share bypassed hybrid retry or retry lost entropy"
    let retryMessage ← firstMessage retry.wireBytes
    let parsedRetry ← result (Handshake.parseHelloRetryRequest retryMessage)
    check (parsedRetry.selectedGroup == some group) "retry did not request hybrid group"
    let second ← result (Client.feed first.state retry.wireBytes)
    finish second (← result (Server.feed retry.state second.wireBytes)) group
    retryFailure retry.state (← modifyHello original groupIds
      [(group.toUInt16,share),(Handshake.x25519Group,classical)])
    retryFailure retry.state (← modifyHello original groupIds
      [(Handshake.x25519Group,classical)])

    -- A disabled hybrid capability may use the classical share without retry.
    finish original (← result (Server.feed {state with mlkemEntropy := none} original.wireBytes)) .x25519
    let unavailable ← modifyHello original [group.toUInt16] [(group.toUInt16,share)]
    let unavailableHello ← clientHello unavailable
    for initial in [state, challenge] do
      match Server.selectInitialGroup {initial with mlkemEntropy := none} unavailableHello with
      | .error .noSupportedGroup => pure ()
      | _ => throw (IO.userError "disabled hybrid exchange remained available")

    for malformed in [share.extract 0 1215, share.push 0] do
      selectedFailure state (← modifyHello original groupIds [(group.toUInt16,malformed)]) group true
    let zeroX := share.extract 0 1184 ++ bytes 32 0
    selectedFailure state (← modifyHello original groupIds [(group.toUInt16,zeroX)]) group false
    -- Coefficients are packed two per three bytes. Encode q=3329 in the
    -- first coefficient, preserving the next coefficient's low nibble.
    let noncanonical := (share.set! 0 1).set! 1 ((share[1]! &&& 240) ||| 13)
    selectedFailure state (← modifyHello original groupIds [(group.toUInt16,noncanonical)]) group false
    let bothBad := noncanonical.extract 0 1184 ++ bytes 32 0
    selectedFailure state (← modifyHello original groupIds [(group.toUInt16,bothBad)]) group false
    let compat := {state with compatProfile := .go124}
    let goodFirst ← modifyHello original groupIds [(group.toUInt16,share),(group.toUInt16,bytes 1 0)]
    invalidShareOrder state goodFirst
    finish goodFirst (← result (Server.feed compat goodFirst.wireBytes)) group
    let badFirst ← modifyHello original groupIds [(group.toUInt16,bytes 1 0),(group.toUInt16,share)]
    invalidShareOrder state badFirst
    selectedFailure compat badFirst group true

    let flight ← result (Server.feed state original.wireBytes)
    let serverHello ← result (Handshake.parseServerHello (← firstMessage flight.wireBytes))
    let changed := serverHello.keyExchange.set! 0 (serverHello.keyExchange[0]! ^^^ 1)
    let tampered := {serverHello with keyExchange := changed}
    let acceptedSecret ← result (Client.keyExchange original.state tampered)
    let originalSecret ← result (Client.keyExchange original.state serverHello)
    check (acceptedSecret.size == 64 && acceptedSecret != originalSecret)
      "ML-KEM implicit rejection failed or exposed ciphertext validity"
    let message ← result (Handshake.encodeServerHello tampered.random tampered.legacySessionIdEcho
      group changed suite.code)
    let wire ← result (Record.encodePlaintext .handshake message.encoded)
    let (_,records) ← result (({} : Record.Decoder).feed flight.wireBytes)
    let first ← need records[0]?
    let originalWire ← result (Record.encodePlaintext .handshake first.fragment)
    let changedFlight := wire ++ flight.wireBytes.extract originalWire.size flight.wireBytes.size
    match Client.feed original.state changedFlight with
    | .error _ => pure ()
    | .ok output =>
      check (!output.state.connected && output.plaintext.isEmpty)
        "tampered hybrid ciphertext authenticated application traffic"

/-- Model substitutions exercise the combiner guards independently of the
native wrappers, including opposite errors that keep the total width at 64. -/
private def hybridWidths : IO Unit := do
  for (kemSize, xSize) in [(32, 32), (31, 33), (33, 31), (31, 32), (32, 33)] do
    let kem := bytes kemSize 0x91
    let x := bytes xSize 0x62
    let model : HaclStar.Model := { HaclStar.Model.native with
      x25519 := fun _ _ => some x
      x25519Base := fun _ => bytes 32 1
      mlkemEncapsulate := fun _ _ => some ⟨bytes 1088 2, kem⟩
      mlkemDecapsulate := fun _ _ => some kem }
    let enc := Hybrid.encapsulate model .empty .empty (bytes 1216 0)
    let dec := Hybrid.decapsulate model .empty .empty (bytes 1120 0)
    if kemSize == 32 && xSize == 32 then
      check (enc.map Prod.snd == some (kem ++ x) && dec == some (kem ++ x))
        "hybrid combiner reordered or truncated a secret"
    else
      check (enc.isNone && dec.isNone) "hybrid combiner accepted invalid component widths"

def main (args : List String) : IO Unit := do
  let [certificatePath] := args | throw (IO.userError "expected Ed25519 certificate fixture")
  let chain ← result (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile certificatePath))
  let certificate ← need chain[0]?
  restrictedOffer
  handshakeMatrix certificate
  selectionCases certificate
  retryCases certificate
  hybridWidths
  hybridCases certificate
  IO.println "classical and hybrid/three-cipher exchange, selection, malformed inputs, retry binding and ephemeral clearing passed"
