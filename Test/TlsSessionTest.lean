module

import all Tls.Runtime
import HaclStar.Hex

open Tls

@[nospecialize] private def same [BEq α] (left right : α) : Bool := BEq.beq left right
local infix:50 (priority := high) " == " => same

private def check (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)
@[nospecialize] private def result [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))
private def need (value : Option α) : IO α :=
  match value with
  | some value => pure value
  | none => throw (IO.userError "missing session test value")
private def bytes (size : Nat) (value : UInt8) : ByteArray := ⟨Array.replicate size value⟩
private def scalar (size : Nat) (value : UInt8) : ByteArray := (bytes (size-1) 0).push value
private def signingKey := HaclStar.Hex.decode!
  "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be"
private def groups : List Handshake.NamedGroup := [.x25519,.secp256r1,.secp384r1,.secp521r1,.x25519mlkem768]

private def session (suite : CipherSuite) (width : Nat := 32) : SessionTicket.Session := {
  version := 0x0304, cipherSuite := suite.code, createdAt := 100
  secret := bytes width 37, extMasterSecret := false }
private def saved (state : SessionTicket.Session) : ByteArray :=
  state.secret ++ ByteArray.mk #[
    (state.createdAt >>> 24).toUInt8, (state.createdAt >>> 16).toUInt8,
    (state.createdAt >>> 8).toUInt8, state.createdAt.toUInt8,
    (state.originalCreatedAt >>> 24).toUInt8, (state.originalCreatedAt >>> 16).toUInt8,
    (state.originalCreatedAt >>> 8).toUInt8, state.originalCreatedAt.toUInt8]
private def ticketConfig (suite : CipherSuite) (width : Nat := 32) : SessionTicket.Config := {
  «open» := fun label => if label == "ticket".toUTF8 then some (session suite width) else none
  «seal» := fun state => some (saved state)
  timeNanoseconds := 200000000000
  ageAdd := ByteArray.mk #[1,2,3,4] }
private def server (certificate : ByteArray) (suite : CipherSuite) : Server.Config := {
  serverRandom := bytes 32 51, x25519Private := bytes 32 68
  p256Private := some (scalar 32 4), p384Private := some (scalar 48 5)
  p521Private := some (scalar 66 6), mlkemEntropy := some (bytes 32 19)
  certificateChain := #[certificate], signingKey := .ed25519 signingKey
  cipherSuites := [suite], ticketConfig := some (ticketConfig suite) }
private def client (suite : CipherSuite) : Client.Config := {
  clientRandom := bytes 32 17, x25519Private := bytes 32 34
  p256Private := some (scalar 32 1), p384Private := some (scalar 48 2)
  p521Private := some (scalar 66 3), mlkemSeed := some (bytes 64 35)
  legacySessionId := bytes 32 85, cipherSuites := #[suite] }

private def helloOf (output : Client.Output) : IO Handshake.ClientHello := do
  let (_, records) ← result (({} : Record.Decoder).feed output.wireBytes)
  let record ← need records[0]?
  result (Handshake.parseClientHello (← result (Handshake.decode record.fragment)))

private def makeHello (base : Handshake.ClientHello) (group : Handshake.NamedGroup)
    (shares : Bool) (labels : List ByteArray) (binders : List ByteArray)
    (modes : Option ByteArray := some (ByteArray.mk #[1]))
    (signatures : Bool := false) (extras : List Handshake.Extension := []) : IO Handshake.Message := do
  let mut extensions := []
  for ext in base.extensions do
    if ext.extensionType == Handshake.pskKeyExchangeModesExtension then continue
    if ext.extensionType == Handshake.supportedGroupsExtension then
      extensions := extensions ++ [Handshake.clientSupportedGroupsExtension [group.toUInt16]]
    else if ext.extensionType == Handshake.keyShareExtension then
      let entries := if shares then base.keyShares.toList.filterMap fun share =>
        if share.group == group then some (group.toUInt16,share.keyExchange) else none
        else []
      extensions := extensions ++ [Handshake.clientKeyShareExtension entries]
    else if ext.extensionType != Handshake.signatureAlgorithmsExtension || signatures then
      extensions := extensions ++ [ext]
  if let some modes := modes then
    extensions := extensions ++ [⟨45, ← result (Handshake.encodeVector8 modes)⟩]
  extensions := extensions ++ extras
  if !labels.isEmpty then
    let mut ids := ByteArray.empty
    for label in labels do
      ids := ids ++ (← result (Handshake.encodeVector16 label)) ++ ByteArray.mk #[255,255,255,255]
    let mut bs := ByteArray.empty
    for binder in binders do bs := bs ++ (← result (Handshake.encodeVector8 binder))
    let data := (← result (Handshake.encodeVector16 ids)) ++ (← result (Handshake.encodeVector16 bs))
    extensions := extensions ++ [⟨41,data⟩]
  result (Handshake.frame 1 (Handshake.clientHelloBody base.random base.legacySessionId
    base.cipherSuites.toList extensions base.legacyVersion))

private def boundHello (base : Handshake.ClientHello) (group : Handshake.NamedGroup)
    (shares : Bool) (suite : CipherSuite) (psk transcript : ByteArray)
    (labels : List ByteArray := ["ticket".toUTF8])
    (extras : List Handshake.Extension := []) : IO Handshake.Message := do
  let placeholder ← makeHello base group shares labels (labels.map fun _ => bytes suite.hash.length 0)
    (extras := extras)
  let offer ← result (SessionTicket.parseOffer (← result (Handshake.parseClientHello placeholder)))
  let value := SessionTicket.binder suite.hash psk (transcript ++ offer.truncated)
  makeHello base group shares labels (labels.map fun _ => value) (extras := extras)
private def wire (message : Handshake.Message) : IO ByteArray :=
  result (Record.encodePlaintext .handshake message.encoded)
private def first (output : Server.Output) : IO Handshake.Message := do
  let (_,records) ← result (({} : Record.Decoder).feed output.wireBytes)
  result (Handshake.decode (← need records[0]?).fragment)

/-- Decode the entire abbreviated flight using a peer-derived DH+PSK schedule,
then authenticate the actual client Finished, including bytewise fragmentation. -/
private def finishResume (initial : Client.Output) (hello : Handshake.Message)
    (transcriptBeforeHello : ByteArray) (flight : Server.Output)
    (suite : CipherSuite) (psk : ByteArray) : IO Unit := do
  check (flight.state.resumed && !flight.state.connected && flight.state.ticketConfig.isNone)
    "resumed first flight became ready or retained ticket capability"
  check (flight.state.x25519Private.isEmpty && flight.state.p256Private.isNone &&
    flight.state.p384Private.isNone && flight.state.p521Private.isNone &&
    flight.state.mlkemEntropy.isNone && flight.state.signingKey.isNone)
    "resumed first flight retained ephemeral or signing secrets"
  let (_,records) ← result (({} : Record.Decoder).feed flight.wireBytes)
  check ((records.toList.filter (·.contentType == .changeCipherSpec)).length ==
    (if transcriptBeforeHello.isEmpty && !initial.state.legacySessionId.isEmpty then 1 else 0))
    "resumed CCS was missing, unsolicited, or repeated after HRR"
  let shMessage ← first flight
  let sh ← result (Handshake.parseServerHello shMessage)
  let selected ← need (sh.extensions.toList.find? (·.extensionType == 41))
  check (selected.data == ByteArray.mk #[0,0]) "wrong selected PSK identity"
  let shared ← result (Client.keyExchange initial.state sh)
  let hash := suite.hash
  let hs := TLS13.KeySchedule.handshakeSecretFor hash
    (TLS13.KeySchedule.earlySecretFor hash psk) shared (hash.digest .empty)
  let shTranscript := transcriptBeforeHello ++ hello.encoded ++ shMessage.encoded
  let cHs := TLS13.KeySchedule.deriveSecretFor hash hs "c hs traffic" (hash.digest shTranscript)
  let sHs := TLS13.KeySchedule.deriveSecretFor hash hs "s hs traffic" (hash.digest shTranscript)
  let handshakeKeys ← result (Record.deriveTrafficKeys sHs suite)
  let encrypted := records.toList.filter (·.contentType == .applicationData)
  check (encrypted.length == 2) "abbreviated flight must contain handshake and application ticket epochs"
  let (_, plain) ← result (Record.open handshakeKeys (← need encrypted[0]?))
  let (ee, rest) ← result (Handshake.decodeOne plain.fragment)
  let (sf, rest) ← result (Handshake.decodeOne rest)
  check (ee.msgType == 8 && sf.msgType == 20 && rest.isEmpty)
    "resumed flight included a certificate or omitted Finished"
  let sfTranscript := shTranscript ++ ee.encoded
  let expectedSF := Server.finishedVerifyData sHs (hash.digest sfTranscript) hash
  check ((← result (Handshake.parseFinished sf hash)).verifyData == expectedSF) "resumed server Finished mismatch"
  let transcript := sfTranscript ++ sf.encoded
  let cf := Server.finishedVerifyData cHs (hash.digest transcript) hash
  let master := TLS13.KeySchedule.masterSecretFor hash hs (hash.digest .empty)
  let sApp := TLS13.KeySchedule.deriveSecretFor hash master "s ap traffic" (hash.digest transcript)
  let cApp := TLS13.KeySchedule.deriveSecretFor hash master "c ap traffic" (hash.digest transcript)
  let sAppKeys ← result (Record.deriveTrafficKeys sApp suite)
  let (sAppNext, ticketPlain) ← result (Record.open sAppKeys (← need encrypted[1]?))
  let ticket ← result (Handshake.parseNewSessionTicket (← result (Handshake.decode ticketPlain.fragment)))
  check (ticket.ticketLifetime == 604800 && ticket.ticketAgeAdd == 0x04030201 &&
    ticket.ticketNonce.isEmpty && ticket.extensions.isEmpty) "NST fields differ from source"
  let expectedSession ← need (SessionTicket.issueSession (ticketConfig suite) suite master transcript cf)
  check (ticket.ticket == saved {expectedSession with originalCreatedAt := 100} &&
      expectedSession.createdAt == 200)
    "renewal changed the original creation time or used the wrong transcript"
  check ((← need flight.state.writeKeys?).seq == 1 && sAppNext.seq == 1)
    "NST did not advance the application write epoch"
  let cAppKeys ← result (Record.deriveTrafficKeys cApp suite)
  let (_,early) ← result (Record.seal cAppKeys .applicationData "too soon".toUTF8)
  match Server.feed flight.state early with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "application read admitted before client Finished")
  let cHsKeys ← result (Record.deriveTrafficKeys cHs suite)
  let incorrect ← result (Handshake.encodeFinished (cf.set! 0 (cf[0]! ^^^ 1)) hash)
  let (_,badWire) ← result (Record.seal cHsKeys .handshake incorrect.encoded)
  match Server.feedWithFailure flight.state badWire with
  | .error failed =>
    check (failed.error.fatalAlertDescription? == some 51) "bad resumed Finished lost decrypt_error"
    let alert ← result (Server.sealFailureAlert failed.state failed.error)
    let (_,alerts) ← result (({} : Record.Decoder).feed alert.wireBytes)
    let (_,clear) ← result (Record.open sAppNext (← need alerts[0]?))
    check (clear.fragment == ByteArray.mk #[2,51]) "post-NST failure reused application nonce"
  | .ok _ => throw (IO.userError "bad resumed Finished accepted")
  let finished ← result (Handshake.encodeFinished cf hash)
  let (_,cfWire) ← result (Record.seal cHsKeys .handshake finished.encoded)
  let badTagWire := cfWire.set! (cfWire.size-1) (cfWire[cfWire.size-1]! ^^^ 1)
  match Server.feedWithFailure flight.state badTagWire with
  | .error failed =>
    check (!failed.state.connected && failed.wireBytes.isEmpty &&
      failed.error.fatalAlertDescription? == some 20) "corrupt Finished ciphertext lost bad_record_mac"
    let alert ← result (Server.sealFailureAlert failed.state failed.error)
    let (_,alerts) ← result (({} : Record.Decoder).feed alert.wireBytes)
    check (alerts.size == 1) "corrupt Finished ciphertext did not emit exactly one alert"
    let (_,clear) ← result (Record.open sAppNext (← need alerts[0]?))
    check (clear.contentType == .alert && clear.fragment == ByteArray.mk #[2,20])
      "corrupt Finished ciphertext alert reused the ticket application nonce"
  | .ok _ => throw (IO.userError "corrupt Finished ciphertext accepted")
  let mut current := flight.state
  for index in [:cfWire.size] do
    let next ← result (Server.feed current (cfWire.extract index (index+1)))
    check (next.wireBytes.isEmpty && next.plaintext.isEmpty) "client Finished generated duplicate ticket/data"
    if index+1 < cfWire.size then check (!next.state.connected) "incomplete client Finished established readiness"
    current := next.state
  check (current.connected && current.expectedClientFinished?.isNone && current.transcript.isEmpty)
    "resumed completion retained handshake state or did not connect"
  let (_,request) ← result (Record.seal cAppKeys .applicationData "resumed request".toUTF8)
  let received ← result (Server.feed current request)
  check (received.plaintext == "resumed request".toUTF8) "resumed application read failed"
  let response ← result (Server.sealApplication received.state "resumed response".toUTF8)
  let (_,responseRecords) ← result (({} : Record.Decoder).feed response.wireBytes)
  let (_,clear) ← result (Record.open sAppNext (← need responseRecords[0]?))
  check (clear.fragment == "resumed response".toUTF8) "resumed application write failed"

private def matrix (certificate : ByteArray) : IO Unit := do
  for suite in CipherSuite.all do
    for sid in [0,32] do
      let initial ← result (Client.start {client suite with legacySessionId := bytes sid 85})
      let base ← helloOf initial
      for group in groups do
        for retry in [false,true] do
          let config := server certificate suite
          let start := Server.start config
          let mut beforeHello := ByteArray.empty
          let mut state := start
          if retry then
            -- The unverified CH1 binder may be wrong; only CH2 is authenticated.
            let ch1 ← makeHello base group false ["ignored first identity".toUTF8] [bytes suite.hash.length 0]
            let hrr ← result (Server.feed start (← wire ch1))
            check (hrr.state.phase == .waitingSecondClientHello && hrr.state.ticketConfig.isSome)
              "retry authenticated CH1 binder or discarded ticket snapshot"
            let (_, retryRecords) ← result (({} : Record.Decoder).feed hrr.wireBytes)
            check ((retryRecords.toList.filter (·.contentType == .changeCipherSpec)).length == if sid == 0 then 0 else 1)
              "HRR sent compatibility CCS outside legacy session-ID mode"
            let messageHash ← result (Handshake.frame 254 (suite.hash.digest ch1.encoded))
            beforeHello := messageHash.encoded ++ (← first hrr).encoded
            check (beforeHello == hrr.state.transcript) "retry transcript did not bind original complete CH1"
            state := hrr.state
          let ch ← boundHello base group true suite (session suite).secret beforeHello
          let flight ← result (Server.feed state (← wire ch))
          finishResume initial ch beforeHello flight suite (session suite).secret
      -- A fresh, certificate-authenticated handshake also sends exactly one NST.
      let ch ← makeHello base .x25519 true [] [] (signatures := true)
      let initial := {initial with state := {initial.state with transcript := ch.encoded}}
      let flight ← result (Server.feed (Server.start (server certificate suite)) (← wire ch))
      check (!flight.state.resumed && !flight.state.connected && (← need flight.state.writeKeys?).seq == 1)
        "fresh first-flight ticket changed authentication mode or epoch"
      let (_, freshRecords) ← result (({} : Record.Decoder).feed flight.wireBytes)
      check ((freshRecords.toList.filter (·.contentType == .changeCipherSpec)).length == if sid == 0 then 0 else 1)
        "fresh certificate flight emitted the wrong number of compatibility CCS records"
      let completed ← result (Client.feed initial.state flight.wireBytes)
      let ready ← result (Server.feed flight.state completed.wireBytes)
      check (completed.state.connected && ready.state.connected) "fresh ticket disrupted certificate handshake"

private def expectDecodeError (name : String) (call : Except Server.Error α) : IO Unit := do
  let .error err@(.handshakeCodec _) := call
    | throw (IO.userError s!"{name} failed to reject malformed signature_algorithms_cert")
  check (err.fatalAlertDescription? == some 50) s!"{name} lost decode_error"

/-- Exercise public negotiation functions with the lossless wire projection.
The PSK binder covers the malformed extension, so resumption would otherwise succeed. -/
private def malformedCertificateOffers (certificate : ByteArray) : IO Unit := do
  let suite := CipherSuite.aes128GcmSha256
  let state := {Server.start (server certificate suite) with suite}
  let base ← helloOf (← result (Client.start (client suite)))
  let publicKey := HaclStar.X25519.base state.x25519Private
  let shared ← need (HaclStar.X25519.ecdh state.x25519Private (← need (Server.clientShare? base .x25519)))
  for data in [ByteArray.empty, ⟨#[0,0]⟩, ⟨#[0,1,4]⟩, ⟨#[0,2,4,3,0]⟩] do
    let msg ← boundHello base .x25519 true suite (session suite).secret .empty
      (extras := [⟨Handshake.signatureAlgorithmsCertExtension, data⟩])
    let hello ← result (Handshake.parseClientHello msg)
    let offer ← result (SessionTicket.parseOffer hello)
    let .ok (some selection) := SessionTicket.select (ticketConfig suite) suite offer .empty
      | throw (IO.userError "invalid PSK test fixture")
    expectDecodeError "sendHelloRetryRequest" (Server.sendHelloRetryRequest
      {state with retryCookie := some "retry".toUTF8} msg hello .x25519)
    expectDecodeError "selectResumption" (Server.selectResumption state hello .empty)
    expectDecodeError "completeSelectedClientHello"
      (Server.completeSelectedClientHello state hello .x25519 msg.encoded)
    expectDecodeError "completeResumedClientHello" (Server.completeResumedClientHello
      state hello .x25519 msg.encoded publicKey shared selection)

private def selectionCases (certificate : ByteArray) : IO Unit := do
  let suite := CipherSuite.aes128GcmSha256
  let ageAdd ← need (SessionTicket.ageAddValue (ByteArray.mk #[1,2,3,4]))
  check (ageAdd == 0x04030201) "ticket age entropy was not interpreted little-endian"
  let nst ← result (Handshake.encodeNewSessionTicket 604800 ageAdd .empty "ticket".toUTF8)
  check (nst.encoded.extract 8 12 == ByteArray.mk #[4,3,2,1])
    "ticket age field was not encoded in network byte order"
  let initial ← result (Client.start (client suite))
  let base ← helloOf initial
  let config := server certificate suite
  let start := Server.start config
  let go := Server.start {config with compatProfile := .go124}
  let good ← boundHello base .x25519 true suite (session suite).secret .empty
  let parsed ← result (Handshake.parseClientHello good)
  let offered ← result (SessionTicket.parseOffer parsed)
  for width in [1,32,48,255] do
    let ch ← boundHello base .x25519 true suite (session suite width).secret .empty
    let candidate := Server.start {config with ticketConfig := some (ticketConfig suite width)}
    check ((← result (Server.feed candidate (← wire ch))).state.resumed) "non-hash-width valid PSK rejected"
  for oldSuite in CipherSuite.all do
    let candidate := Server.start {config with ticketConfig := some (ticketConfig oldSuite)}
    let ch ← if oldSuite.hash == suite.hash then pure good
      else makeHello base .x25519 true ["ticket".toUTF8] [bytes 32 0] (signatures := true)
    check ((← result (Server.feed candidate (← wire ch))).state.resumed == (oldSuite.hash == suite.hash))
      "resumption used exact cipher equality or accepted mismatched hash"
  for ignored in [0,4,5] do
    let labels := List.replicate ignored "unknown".toUTF8 ++ ["ticket".toUTF8]
    let ch ← boundHello base .x25519 true suite (session suite).secret .empty labels
    if ignored < 5 then
      let flight ← result (Server.feed start (← wire ch))
      check (flight.state.resumed && flight.state.selectedIdentity == some ignored.toUInt16)
        "first-five candidate selection changed"
    else
      match Server.feed start (← wire ch) with
      | .error (.missingRequiredExtension 13) => pure ()
      | _ => throw (IO.userError "sixth identity was used instead of certificate fallback")
  let badFirst ← makeHello base .x25519 true ["ticket".toUTF8,"ticket".toUTF8]
    [bytes 32 0,offered.binders[0]!]
  match Server.feed start (← wire badFirst) with
  | .error .pskBinderMismatch => pure ()
  | _ => throw (IO.userError "eligible bad binder did not abort immediately")
  for modes in [none,some .empty,some (ByteArray.mk #[0])] do
    let mismatch ← makeHello base .x25519 true ["ticket".toUTF8] [bytes 1 0,bytes 2 0] modes true
    let .error rejected := Server.feed start (← wire mismatch)
      | throw (IO.userError "strict PSK modes/count policy bypassed by non-DHE offer")
    check (rejected.fatalAlertDescription? == some (if modes.isNone then 109 else
      if modes == some .empty then 50 else 47)) "wrong strict PSK modes/count alert"
    let fallback ← result (Server.feed go (← wire mismatch))
    check (!fallback.state.resumed)
      "non-DHE modes did not bypass binder-count semantic checks"
    check ((← need fallback.state.writeKeys?).seq == 0 && fallback.state.ticketConfig.isNone)
      "non-DHE modes emitted a ticket or retained the ticket capability"
  let mismatch ← makeHello base .x25519 true ["ticket".toUTF8] [bytes 1 0,bytes 2 0]
  match Server.feed start (← wire mismatch) with
  | .error error@(.illegalParameter _) =>
    check (error.fatalAlertDescription? == some 47) "wrong PSK identity/binder count alert"
  | _ => throw (IO.userError "DHE binder-count mismatch did not reject")
  let disabled := Server.start {config with ticketConfig := none}
  let mismatch ← makeHello base .x25519 true ["ticket".toUTF8] [bytes 1 0,bytes 2 0] (signatures := true)
  let .error (.illegalParameter _) := Server.feed disabled (← wire mismatch)
    | throw (IO.userError "disabled tickets bypassed strict binder count validation")
  let fallback ← result (Server.feed {disabled with compatProfile := .go124} (← wire mismatch))
  check (!fallback.state.resumed)
    "disabled tickets still checked binder count"
  check ((← need fallback.state.writeKeys?).seq == 0)
    "disabled tickets consumed an application write sequence"
  for width in [1,31,33,255] do
    let bad ← makeHello base .x25519 true ["ticket".toUTF8] [bytes width 0]
    let .error rejected := Server.feed start (← wire bad)
      | throw (IO.userError "malformed binder accepted")
    check (rejected.fatalAlertDescription? == some (if width < 32 then 50 else 51))
      "strict PSK binder width/verification alert"
    match Server.feed go (← wire bad) with
    | .error .pskBinderMismatch => pure ()
    | _ => throw (IO.userError "nonempty malformed binder was rejected at wrong stage")
  for early in [.empty,bytes 1 0] do
    let ch ← makeHello base .x25519 true [] [] (signatures := true) (extras := [⟨42,early⟩])
    if early.isEmpty then
      let flight ← result (Server.feed start (← wire ch))
      check (flight.state.phase == .waitingClientFinished) "strict early_data refusal interrupted handshake"
    match Server.feedWithFailure go (← wire ch) with
    | .error failed =>
      check (failed.error.fatalAlertDescription? == some (if early.isEmpty then 110 else 10))
        "early-data syntax/admission error precedence changed"
    | .ok _ => throw (IO.userError "TCP early data accepted")
  let last := 100000000000 + 604800000000000
  check (!SessionTicket.expired last 100 && SessionTicket.expired (last+1) 100)
    "ticket seven-day boundary changed"
  for failure in [0,1] do
    let ticket := {ticketConfig suite with
      «seal» := fun state => if failure == 0 then none else some (saved state)
      ageAdd := if failure == 1 then .empty else ByteArray.mk #[1,2,3,4]}
    match Server.feedWithFailure (Server.start {config with ticketConfig := some ticket}) (← wire good) with
    | .error failed =>
      check (failed.error.fatalAlertDescription?.isNone && failed.wireBytes.isEmpty)
        "ticket failure emitted an alert or unflushed first-flight prefix"
    | .ok _ => throw (IO.userError "ticket failure ignored")


private def signingFailureCCS (certificate : ByteArray) : IO Unit := do
  let suite := CipherSuite.chacha20Poly1305Sha256
  let initial ← result (Client.start {client suite with legacySessionId := .empty})
  let hello ← helloOf initial
  let keys ← result (Record.deriveTrafficKeys (bytes 32 7) suite)
  let sh ← result (Handshake.encodeServerHello (bytes 32 51) .empty .x25519 (bytes 32 9) suite.code)
  let ee ← result (Handshake.encodeEncryptedExtensions none)
  for sent in [false,true] do
    let state := {Server.start (server certificate suite) with compatibilityCcsSent := sent}
    let failed ← result (Server.buildSigningFailurePrefix state hello .ed25519 false keys sh ee.encoded)
    let (_, records) ← result (({} : Record.Decoder).feed failed.wireBytes)
    check (!records.any (·.contentType == .changeCipherSpec))
      "signing-failure prefix sent CCS with empty session ID"

/-- This peer retains the exact test ClientHello transcript while the existing
client authenticates the actual certificate, server Finished and application
records. A first-flight ticket must advance only the application write epoch. -/
private def finishFull (initial : Client.Output) (flight : Server.Output) : IO Unit := do
  check (!flight.state.resumed && !flight.state.connected && flight.state.ticketConfig.isNone &&
    (← need flight.state.writeKeys?).seq == 1) "legacy full flight changed mode, readiness or ticket epoch"
  let completed ← result (Client.feed initial.state flight.wireBytes)
  check (completed.state.connected && (← need completed.state.readKeys?).seq == 1)
    "legacy full peer did not authenticate Finished and consume exactly one ticket"
  let ready ← result (Server.feed flight.state completed.wireBytes)
  check (ready.state.connected && ready.wireBytes.isEmpty && ready.plaintext.isEmpty)
    "legacy full client Finished was not authenticated exactly once"
  let sent ← result (Client.sealApplication completed.state "legacy request".toUTF8)
  let received ← result (Server.feed ready.state sent.wireBytes)
  check (received.plaintext == "legacy request".toUTF8) "legacy full request changed"
  let reply ← result (Server.sealApplication received.state "legacy response".toUTF8)
  let received ← result (Client.feed sent.state reply.wireBytes)
  check (received.plaintext == "legacy response".toUTF8 &&
    (← need reply.state.writeKeys?).seq == 2 && (← need received.state.readKeys?).seq == 2)
    "legacy full response did not follow the ticket application sequence"

/-- A declining server can receive already-sent 0-RTT ciphertext. Such bytes
must neither enter the transcript nor advance the handshake read sequence. -/
private def declineEarlyData (certificate : ByteArray) : IO Unit := do
  let suite := CipherSuite.chacha20Poly1305Sha256
  let initial ← result (Client.start (client suite))
  let base ← helloOf initial
  let earlyKeys ← result (Record.deriveTrafficKeys (bytes 32 0x80) suite)
  let (_, early) ← result (Record.seal earlyKeys .applicationData "discard me".toUTF8)
  let (_, large) ← result (Record.seal earlyKeys .applicationData (bytes Record.maxPlaintextLength 1))
  for retry in [false, true] do
    let ch1 ← makeHello base .x25519 (!retry) [] [] (signatures := true)
      (extras := [⟨Handshake.earlyDataExtension, .empty⟩])
    let firstFlight ← result (Server.feed (Server.start (server certificate suite)) (← wire ch1))
    let skipped ← result (Server.feed firstFlight.state early)
    check (skipped.wireBytes.isEmpty && skipped.plaintext.isEmpty &&
      skipped.state.readKeys? == firstFlight.state.readKeys? &&
      skipped.state.rejectedEarlyDataBudget + early.size == Server.maxRejectedEarlyDataBytes)
      "rejected early data changed the handshake sequence or escaped the discard budget"
    check (!(Server.feed skipped.state (large ++ large ++ large ++ large)).isOk)
      "rejected early data was discarded without a wire-byte limit"
    check (!(Server.feed skipped.state (early.set! 2 1)).isOk)
      "early-data refusal ignored an invalid ciphertext record version"
    let (flight, transcript) ← if retry then do
        let ch2 ← makeHello base .x25519 true [] [] (signatures := true)
        let finalFlight ← result (Server.feed skipped.state (← wire ch2))
        check (!(Server.feed finalFlight.state early).isOk)
          "early data accepted after ClientHello2"
        pure (finalFlight, skipped.state.transcript ++ ch2.encoded)
      else do
        let (_, warning) ← result (Record.seal (← need skipped.state.readKeys?) .alert (ByteArray.mk #[1,90]))
        let warned ← result (Server.feed skipped.state warning)
        check (!(Server.feed warned.state early).isOk)
          "early data accepted after an authenticated handshake-epoch record"
        pure ({firstFlight with state := skipped.state}, ch1.encoded)
    finishFull {initial with state := {initial.state with transcript}} flight

private def legacyVersions (certificate : ByteArray) : IO Unit := do
  for suite in CipherSuite.all do
    let initial ← result (Client.start (client suite))
    let original ← helloOf initial
    for legacy in ([0x0000,0x0300,0x0301,0x0302,0x0304,0xffff] : List UInt16) do
      let base := {original with legacyVersion := legacy}
      for retry in [false,true] do
        for resumed in [false,true] do
          let mut state := Server.start {server certificate suite with compatProfile := .go124}
          let mut beforeHello := ByteArray.empty
          let mut normalizedFirst := ByteArray.empty
          if retry then
            let ch1 ← makeHello base .x25519 false [] [] (signatures := !resumed)
            let hrr ← result (Server.feed state (← wire ch1))
            check (hrr.state.phase == .waitingSecondClientHello &&
              (← need hrr.state.retryHello?).legacyVersion == legacy)
              "legacy HRR did not retain the original version"
            let retryMessage ← first hrr
            let hashMessage ← result (Handshake.frame 254 (suite.hash.digest ch1.encoded))
            beforeHello := hashMessage.encoded ++ retryMessage.encoded
            check (hrr.state.transcript == beforeHello) "legacy HRR normalized the original transcript"
            let changed := (ch1.encoded.set! 4 3).set! 5 3
            let normalizedHash ← result (Handshake.frame 254 (suite.hash.digest changed))
            normalizedFirst := normalizedHash.encoded ++ retryMessage.encoded
            state := hrr.state
            let changedBase := {base with legacyVersion := 0x0303}
            let changed ← if resumed then
                boundHello changedBase .x25519 true suite (session suite).secret beforeHello
              else makeHello changedBase .x25519 true [] [] (signatures := true)
            match Server.feedWithFailure state (← wire changed) with
            | .error failed =>
              match failed.error with
              | .invalidRetryClientHello _ => pure ()
              | _ => throw (IO.userError "changed retry legacy version failed at another validation stage")
              let alert ← result (Server.sealFailureAlert failed.state failed.error)
              check (failed.wireBytes.isEmpty && alert.wireBytes == ByteArray.mk #[21,3,3,0,2,2,47])
                "changed retry legacy version lost illegal_parameter after negotiation"
            | .ok _ => throw (IO.userError "changed retry legacy version accepted")
          let ch ← if resumed then boundHello base .x25519 true suite (session suite).secret beforeHello
            else makeHello base .x25519 true [] [] (signatures := true)
          let parsed ← result (Handshake.parseClientHello ch)
          check (parsed.legacyVersion == legacy && parsed.encoded == ch.encoded)
            "parsed legacy version or original ClientHello bytes changed"
          let flight ← result (Server.feed state (← wire ch))
          if resumed then
            finishResume initial ch beforeHello flight suite (session suite).secret
            let offer ← result (SessionTicket.parseOffer parsed)
            for normalizeFirst in (if retry then [false,true] else [false]) do
              let transcript := if normalizeFirst then normalizedFirst ++ offer.truncated
                else beforeHello ++ ((offer.truncated.set! 4 3).set! 5 3)
              let normalizedBinder := SessionTicket.binder suite.hash (session suite).secret transcript
              let bad ← makeHello base .x25519 true ["ticket".toUTF8] [normalizedBinder]
              match Server.feedWithFailure state (← wire bad) with
              | .error failed =>
                match failed.error with
                | .pskBinderMismatch => pure ()
                | _ => throw (IO.userError "normalized legacy binder failed at another validation stage")
                let alert ← result (Server.sealFailureAlert failed.state failed.error)
                check (failed.wireBytes.isEmpty && alert.wireBytes == ByteArray.mk #[21,3,3,0,2,2,51])
                  "normalized legacy binder did not emit decrypt_error"
              | .ok _ => throw (IO.userError "binder authenticated normalized rather than original legacy bytes")
          else
            let peer := {initial with state := {initial.state with transcript := beforeHello ++ ch.encoded}}
            finishFull peer flight


/-- Exercise requested identity publication, delayed ticket ownership and the
actual record nonce after a coalesced invalid Finished. -/
private def requestedCertificates (certificate : ByteArray) : IO Unit := do
  for suite in CipherSuite.all do
    for presented in [false,true] do
      let identity : PeerCertificate.Identity := {
        certificates := if presented then #[certificate] else #[]
        ocspResponse := if presented then ByteArray.mk #[1,2,3] else .empty
        signedCertificateTimestamps := if presented then #[ByteArray.mk #[4,5]] else #[] }
      let sealPeer := fun (issuedSession : SessionTicket.Session) =>
        if same (Server.sessionPeerIdentity issuedSession) identity then some (saved issuedSession) else none
      let tickets := {ticketConfig suite with «seal» := sealPeer}
      let config := {server certificate suite with
        requestClientCertificate := true
        ticketConfig := some tickets}
      let initial ← result (Client.start (client suite))
      let hello ← makeHello (← helloOf initial) .x25519 true [] [] (signatures := true)
      let flight ← result (Server.feed (Server.start config) (← wire hello))
      check (!flight.state.connected && flight.state.peerIdentity.isNone &&
        flight.state.pendingRequestedTicket.isSome && (← need flight.state.writeKeys?).seq == 0)
        "requested certificate flight emitted an early ticket or identity"
      let mut transcript := flight.state.transcript
      let mut requestMessage : Option Handshake.Message := none
      for _ in [:7] do
        let (message, rest) ← result (Handshake.decodeOne transcript)
        transcript := rest
        if message.msgType == Handshake.certificateRequestType then requestMessage := some message
      let request ← need requestMessage
      check ((← result (Handshake.parseCertificateRequest request)).signatureAlgorithms ==
        PeerCertificate.offeredSchemes) "production CertificateRequest omitted or reordered receiving schemes"
      let (_, reader) ← result (({bytes := request.body} : Handshake.Reader).readVector8)
      let (extensions, _) ← result reader.readVector16
      let extensions ← result (Handshake.parseExtensions extensions)
      check (extensions.size == 3 && extensions[0]!.extensionType == 5 && extensions[0]!.data.isEmpty &&
        extensions[1]!.extensionType == 18 && extensions[1]!.data.isEmpty)
        "production CertificateRequest did not request OCSP/SCT without CA constraints"
      -- An independent client validates the advertised CertificateRequest and
      -- complete server flight before any client credentials are submitted.
      let _ ← result (Client.feed {initial.state with transcript := hello.encoded} flight.wireBytes)
      let pending ← need flight.state.pendingRequestedTicket
      let later := 201000000000
      let refreshed := {pending with config := {pending.config with timeNanoseconds := later}}
      let before := {flight.state with pendingRequestedTicket := some refreshed}
      let certificateMessage ← result (Handshake.frame Handshake.certificateType
        (ByteArray.mk #[0] ++ (← result (PeerCertificate.encodeListTLS13 identity))))
      let mut authentication := certificateMessage.encoded
      if presented then
        let content ← result (TLS13.X509.Signature.clientCertificateVerifyContent
          (suite.hash.digest (before.transcript ++ authentication)) suite.hash)
        let signature := HaclStar.Signature.ed25519Sign signingKey content
        let verify ← result (Handshake.encodeCertificateVerify Handshake.ed25519 signature)
        authentication := authentication ++ verify.encoded
      let expected := Server.finishedVerifyData (← need before.clientHandshakeSecret?)
        (suite.hash.digest (before.transcript ++ authentication)) suite.hash
      let finished ← result (Handshake.encodeFinished expected suite.hash)
      let clientKeys ← need before.readKeys?
      let (_, missingCertificate) ← result (Record.seal clientKeys .handshake finished.encoded)
      match Server.feedWithFailure before missingCertificate with
      | .error failed =>
        check (failed.error.fatalAlertDescription? == some 10 && failed.wireBytes.isEmpty)
          "Finished before requested Certificate bypassed handshake-order validation"
      | .ok _ => throw (IO.userError "Finished without requested Certificate accepted")
      for body in [ByteArray.empty, ByteArray.mk #[0], ByteArray.mk #[0,0,0,1], ByteArray.mk #[1,7,0,0,0]] do
        let malformed ← result (Handshake.frame Handshake.certificateType body)
        let (_, malformedWire) ← result (Record.seal clientKeys .handshake malformed.encoded)
        match Server.feedWithFailure before malformedWire with
        | .error failed =>
          check (failed.error.fatalAlertDescription? == some 10 && failed.wireBytes.isEmpty)
            "malformed requested Certificate framing did not produce unexpected_message"
        | .ok _ => throw (IO.userError "malformed requested Certificate framing accepted")
      if presented then
        let (afterCertificateKeys, certificateWire) ← result
          (Record.seal clientKeys .handshake certificateMessage.encoded)
        let certificateOnly ← result (Server.feed before certificateWire)
        check (certificateOnly.wireBytes.isEmpty && !certificateOnly.state.requestedCertificateVerified &&
          certificateOnly.state.peerIdentity.isNone) "parsed certificate alone issued a ticket or identity"
        let (_, missingVerify) ← result (Record.seal afterCertificateKeys .handshake finished.encoded)
        match Server.feedWithFailure certificateOnly.state missingVerify with
        | .error failed =>
          check (failed.error.fatalAlertDescription? == some 10 && failed.wireBytes.isEmpty)
            "Finished before CertificateVerify bypassed handshake-order validation"
        | .ok _ => throw (IO.userError "Finished without CertificateVerify accepted")
        for (body, alertCode) in [
            (ByteArray.mk #[8,7,0],10), (ByteArray.mk #[8,7,0,0,7],10),
            (ByteArray.mk #[8,7,0,0],51), (ByteArray.mk #[254,254,0,0],47),
            (ByteArray.mk #[2,3,0,0],47), (ByteArray.mk #[4,1,0,0],47)] do
          let verify ← result (Handshake.frame Handshake.certificateVerifyType body)
          let (_, verifyWire) ← result (Record.seal afterCertificateKeys .handshake verify.encoded)
          match Server.feedWithFailure certificateOnly.state verifyWire with
          | .error failed =>
            check (failed.error.fatalAlertDescription? == some alertCode && failed.wireBytes.isEmpty &&
              failed.state.peerIdentity.isNone)
              "requested CertificateVerify syntax/scheme/signature validation precedence changed"
          | .ok _ => throw (IO.userError "invalid requested CertificateVerify accepted")
      for header in [ByteArray.mk #[11,4,0,1], ByteArray.mk #[20,1,0,1]] do
        let (_, announced) ← result (Record.seal clientKeys .handshake header)
        match Server.feedWithFailure before announced with
        | .error failed =>
          check (failed.error.fatalAlertDescription? == some 80 && failed.wireBytes.isEmpty)
            "oversized announced handshake did not fail before buffering its absent body"
        | .ok _ => throw (IO.userError "oversized announced handshake waited for its body")
      let (nextClientKeys, authenticationWire) ← result (Record.seal clientKeys .handshake authentication)
      let authenticated ← result (Server.feed before authenticationWire)
      check (!authenticated.state.connected && authenticated.state.peerIdentity.isNone &&
        authenticated.state.pendingRequestedTicket.isSome && authenticated.state.requestedCertificateVerified &&
        (← need authenticated.state.writeKeys?).seq == 0 && authenticated.wireBytes.isEmpty)
        "optional certificate possession published an identity or sealed a ticket before Finished"
      let (_, finishedWire) ← result (Record.seal nextClientKeys .handshake finished.encoded)
      let connected ← result (Server.feed authenticated.state finishedWire)
      check (connected.state.connected && connected.state.peerIdentity == some identity &&
        connected.state.pendingPeerIdentity.isNone && connected.state.pendingPeerLeaf.isNone &&
        connected.state.pendingRequestedTicket.isNone && (← need connected.state.writeKeys?).seq == 1)
        "actual Finished did not publish exactly the requested peer metadata and ticket"
      let (_, together) ← result (Record.seal clientKeys .handshake (authentication ++ finished.encoded))
      let coalesced ← result (Server.feed before together)
      check (coalesced.state.connected && coalesced.wireBytes == connected.wireBytes)
        "coalescing valid client authentication with Finished changed the ticket"
      let (_, ticketRecords) ← result (({} : Record.Decoder).feed connected.wireBytes)
      check (ticketRecords.size == 1) "client Finished did not emit exactly one deferred NST"
      let (_, ticketPlain) ← result (Record.open (← need before.writeKeys?) (← need ticketRecords[0]?))
      let ticket ← result (Handshake.parseNewSessionTicket (← result (Handshake.decode ticketPlain.fragment)))
      let expectedSession ← need (SessionTicket.issueSession {tickets with timeNanoseconds := later} suite
        pending.master (before.transcript ++ authentication) expected)
      check (ticket.ticket == saved expectedSession && expectedSession.createdAt == 201)
        "deferred ticket used ClientHello time or the transcript before client authentication"
      let badFinished ← result (Handshake.encodeFinished (expected.set! 0 (expected[0]! ^^^ 1)) suite.hash)
      let unexpected ← result (Handshake.encodeKeyUpdate .updateNotRequested)
      let emptyFinished ← result (Handshake.frame Handshake.finishedType .empty)
      let shortFinished ← result (Handshake.frame Handshake.finishedType (expected.extract 0 (expected.size-1)))
      for malformedFinished in [emptyFinished,shortFinished] do
        let (_, malformedWire) ← result (Record.seal nextClientKeys .handshake malformedFinished.encoded)
        match Server.feedWithFailure authenticated.state malformedWire with
        | .error failed =>
          check (failed.error.fatalAlertDescription? == some 51 && failed.wireBytes.isEmpty &&
            (← need failed.state.writeKeys?).seq == 0 && failed.state.peerIdentity.isNone &&
            failed.state.pendingRequestedTicket.isNone && failed.state.pendingPeerIdentity.isNone)
            "wrong-size Finished emitted a ticket or retained pending identity material"
        | .ok _ => throw (IO.userError "wrong-size Finished accepted")
      for (following, alertCode) in [(badFinished,51),(emptyFinished,51),(shortFinished,51),(unexpected,10)] do
        let (_, coalesced) ← result (Record.seal clientKeys .handshake (authentication ++ following.encoded))
        match Server.feedWithFailure before coalesced with
        | .ok _ => throw (IO.userError "invalid coalesced post-certificate handshake accepted")
        | .error failed =>
          check (failed.error.fatalAlertDescription? == some alertCode && !failed.state.connected &&
            failed.state.peerIdentity.isNone && failed.state.pendingRequestedTicket.isNone &&
            failed.state.clientHandshakeSecret?.isNone && (← need failed.state.writeKeys?).seq == 0 &&
            failed.wireBytes.isEmpty && failed.state.pendingPeerIdentity.isNone)
            "coalesced client failure emitted a ticket, exposed identity or consumed a nonce"
          let alert ← result (Server.sealFailureAlert failed.state failed.error)
          let (_, records) ← result (({} : Record.Decoder).feed alert.wireBytes)
          let (_, plaintext) ← result (Record.open (← need before.writeKeys?) (← need records[0]?))
          check (plaintext.fragment == ByteArray.mk #[2,alertCode])
            "fatal alert after failed Finished did not use the first application nonce"

private def requestedTicketClock (certificate : ByteArray) : IO Unit := do
  let suite := CipherSuite.aes128GcmSha256
  let oversized ← result (Record.encodePlaintext .handshake (ByteArray.mk #[11,1,0,1]))
  match Server.feedWithFailure (Server.start (server certificate suite)) oversized with
  | .error failed =>
    check (failed.error.fatalAlertDescription? == some 80)
      "pre-negotiation Certificate used the enlarged post-negotiation body limit"
  | .ok _ => throw (IO.userError "pre-negotiation oversized Certificate announcement was buffered")
  let parsed ← result (TLS13.X509.Certificate.decodePeer certificate)
  let boundary := parsed.tbsCertificate.validity.notAfter.unixSeconds * 1000000000
  let identity : PeerCertificate.Identity := {
    certificates := #[certificate]
    ocspResponse := ByteArray.mk #[1]
    signedCertificateTimestamps := #[ByteArray.mk #[2]]}
  let issued := {session suite with
    createdAt := SessionTicket.unixSeconds boundary
    peerCertificates := identity.certificates
    ocspResponse := identity.ocspResponse
    signedCertificateTimestamps := identity.signedCertificateTimestamps}
  let tickets := {ticketConfig suite with
    timeNanoseconds := 0
    «open» := fun _ => some issued}
  let initial ← result (Client.start (client suite))
  let base ← helloOf initial
  let good ← boundHello base .x25519 true suite issued.secret .empty
  let bad ← makeHello base .x25519 true ["ticket".toUTF8] [bytes 32 0] (signatures := true)
  for requested in [false,true] do
    let zero := Server.start {server certificate suite with
      requestClientCertificate := requested
      ticketConfig := some tickets}
    for expired in [false,true] do
      let now := boundary + if expired then 1 else 0
      let current := {zero with ticketConfig := zero.ticketConfig.map fun config =>
        {config with timeNanoseconds := now}}
      let hello := if requested && !expired then good else bad
      let flight ← result (Server.feed current (← wire hello))
      check (flight.state.resumed == (requested && !expired))
        "certificate ticket admission captured time zero or checked binder before mode/expiry"
      if flight.state.resumed then
        check (flight.state.pendingPeerIdentity == some identity && flight.state.peerIdentity.isNone &&
          flight.state.requestedCertificateReceived && flight.state.requestedCertificateVerified)
          "resumed request-only identity was lost, requested afresh or published before Finished"
        check (flight.state.pendingRequestedTicket.isSome && (← need flight.state.writeKeys?).seq == 0)
          "identity-bearing resumption ticket renewed before Finished"
        let expected ← need flight.state.expectedClientFinished?
        let read ← need flight.state.readKeys?
        let incorrect ← result (Handshake.encodeFinished (expected.set! 0 (expected[0]! ^^^ 1)) suite.hash)
        let (_, badWire) ← result (Record.seal read .handshake incorrect.encoded)
        let .error failed := Server.feedWithFailure flight.state badWire
          | throw (IO.userError "invalid resumed Finished accepted")
        check (failed.wireBytes.isEmpty && failed.state.pendingRequestedTicket.isNone &&
          failed.state.pendingPeerIdentity.isNone && (← need failed.state.writeKeys?).seq == 0)
          "invalid resumed Finished renewed a ticket or retained pending identity material"
        let finished ← result (Handshake.encodeFinished expected suite.hash)
        let (_, finishedWire) ← result (Record.seal read .handshake finished.encoded)
        let connected ← result (Server.feed flight.state finishedWire)
        check (connected.state.connected && connected.state.peerIdentity == some identity &&
          connected.state.pendingRequestedTicket.isNone && !connected.wireBytes.isEmpty &&
          (← need connected.state.writeKeys?).seq == 1)
          "verified resumed Finished failed to issue the deferred identity ticket"


private def cachedTicket : Client.ResumptionTicket := {
  ticket := "ticket".toUTF8, psk := (session .aes128GcmSha256).secret
  suite := .aes128GcmSha256, ticketAgeAdd := 71, receivedAtNanos := 0, lifetimeSeconds := 2 }

private def checkTicketNames (certificate : ByteArray) : IO Unit := do
  let leaf ← result (TLS13.X509.Certificate.decode certificate)
  let ticket := {cachedTicket with peerCertificates := #[leaf]}
  for (hostname, sni, permitted) in [
      ("localhost", "localhost", true), ("127.0.0.1", "localhost", true),
      ("localhost", "other.example", false), ("other.example", "localhost", false)] do
    let initial ← result (Client.startAuthenticated {client ticket.suite with
      resumptionTicket := some ticket, serverName := some sni} {
        trustStore := {anchors := #[leaf]}, now := leaf.tbsCertificate.validity.notBefore.unixSeconds,
        hostname})
    let hello ← helloOf initial
    let offer ← result (SessionTicket.parseOffer hello)
    check (hello.serverName == some sni && offer.dhe &&
      (!offer.identities.isEmpty) == permitted && initial.state.offeredTicket?.isSome == permitted)
      "cached ticket did not require both the authenticated hostname and SNI"

/-- Sample each clock independently. The renewed ticket has two seconds left
on the client, but the server's original seven-day lifetime ends after one. -/
private def delayedRetry (certificate : ByteArray) : IO Unit := do
  let ring : SessionTicket.KeyRing := {keys := #[⟨bytes 4 1, bytes 32 2⟩]}
  let suite := cachedTicket.suite
  let issued := {session suite with createdAt := 604800, originalCreatedAt := 1}
  let label ← need (SessionTicket.sealAuthenticated ring (bytes 12 3) issued)
  let now := SessionTicket.createdNanoseconds issued.createdAt
  let ticket := {cachedTicket with ticket := label, receivedAtNanos := now}
  let config := fun time => SessionTicket.authenticatedConfig ring (bytes 12 4) (bytes 4 5) time
  let initial ← result (Client.start {client suite with
    resumptionTicket := some ticket, nowNanos := now, initialKeyShareGroups := some #[],
    legacySessionId := .empty})
  check (initial.state.offeredTicket?.isSome) "fresh ticket omitted from ClientHello1"
  let start := Server.start {server certificate suite with ticketConfig := some (config now)}
  let retry ← result (Server.feed start initial.wireBytes)
  check (retry.state.phase == .waitingSecondClientHello) "expected HelloRetryRequest"
  for delayMs in [125, 1001, 2001] do
    let later := now + Int.ofNat delayMs * 1000000
    -- Drive the same clock refresh as connect and accept, without sleeping.
    let .ok second := (Tls.IO.Session.client initial.state #[]).feed retry.wireBytes later
      | throw (IO.userError "runtime rejected HelloRetryRequest")
    let .client clientState _ := second.session
    let offer ← result (SessionTicket.parseOffer (← helloOf {
      state := clientState, wireBytes := second.wireBytes }))
    let expected := if delayMs < 2000 then
      #[⟨label, ticket.ticketAgeAdd + delayMs.toUInt32⟩] else (#[] : Array SessionTicket.Identity)
    check (offer.identities == expected && offer.dhe &&
      clientState.offeredTicket?.isNone == expected.isEmpty) "stale ticket age or expired PSK in ClientHello2"
    let .ok flight := (Tls.IO.Session.server retry.state).feed second.wireBytes later (some config)
      | throw (IO.userError "runtime rejected ClientHello2")
    let .server serverState := flight.session
    check (serverState.resumed == (delayMs ≤ 1000)) "server admitted an expired ticket across HRR"
    let finished ← result (Client.feed clientState flight.wireBytes)
    check ((← result (Server.feed serverState finished.wireBytes)).state.connected)
      "retry failed to complete after ticket admission or fallback"

private def expectClientAlert (state : Client.State) (input : ByteArray)
    (code : UInt8) (label : String) : IO Unit := do
  match Client.feedWithFailure state input with
  | .ok _ => throw (IO.userError s!"accepted {label}")
  | .error failed =>
    check (failed.error.fatalAlertDescription? == some code) s!"wrong alert for {label}: {failed.error}"

private def pskExtensionAlerts (certificate : ByteArray) : IO Unit := do
  let initial ← result (Client.start {client cachedTicket.suite with resumptionTicket := some cachedTicket})
  let flight ← result (Server.feed (Server.start (server certificate cachedTicket.suite)) initial.wireBytes)
  check flight.state.resumed "PSK alert fixture did not negotiate resumption"
  let message ← first flight
  let hello ← result (Handshake.parseServerHello message)
  let replaceExtensions := fun extensions => do
    let body := message.body.extract 0 (38 + hello.legacySessionIdEcho.size)
    let encoded ← result (Handshake.encodeVector16 (Handshake.extensionsBytes extensions))
    wire (← result (Handshake.frame Handshake.serverHelloType (body ++ encoded)))
  let malformed := hello.extensions.toList.map fun ext =>
    if ext.extensionType == Handshake.preSharedKeyExtension then {ext with data := ext.data.push 0} else ext
  expectClientAlert initial.state (← replaceExtensions malformed) 50 "three-byte selected_identity"
  let missingShare := hello.extensions.toList.filter (·.extensionType != Handshake.keyShareExtension)
  expectClientAlert initial.state (← replaceExtensions missingShare) 47 "PSK without required key_share"
  let misplaced ← result (Handshake.encodeVector16
    (Handshake.extensionsBytes [⟨Handshake.preSharedKeyExtension, bytes 2 0⟩]))
  let waiting ← result (Client.feed initial.state (← wire message))
  let ee ← result (Handshake.frame Handshake.encryptedExtensionsType misplaced)
  let (_, eeWire) ← result (Record.seal (← need waiting.state.readKeys?) .handshake ee.encoded)
  expectClientAlert waiting.state eeWire 47 "PSK in EncryptedExtensions"
  let completed ← result (Client.feed initial.state flight.wireBytes)
  let ticket ← result (Handshake.encodeNewSessionTicket 1 0 .empty "new".toUTF8)
  let nst ← result (Handshake.frame Handshake.newSessionTicketType
    (ticket.body.extract 0 (ticket.body.size - 2) ++ misplaced))
  let (_, ticketWire) ← result (Record.seal (← need completed.state.readKeys?) .handshake nst.encoded)
  expectClientAlert completed.state ticketWire 47 "PSK in NewSessionTicket"

private def authenticatedCodec : IO Unit := do
  let oldKey : SessionTicket.TicketKey := {keyId := bytes 4 1, secret := bytes 32 2}
  let newKey : SessionTicket.TicketKey := {keyId := bytes 4 3, secret := bytes 32 4}
  let oldRing : SessionTicket.KeyRing := {keys := #[oldKey]}
  let rotated : SessionTicket.KeyRing := {keys := #[newKey, oldKey]}
  let data := {session .aes256GcmSha384 48 with
    createdAt := 12345678900, originalCreatedAt := 12345678000, extMasterSecret := true
    peerCertificates := #["peer".toUTF8, "issuer".toUTF8]
    ocspResponse := "status".toUTF8, signedCertificateTimestamps := #[bytes 9 0, bytes 42 13]}
  let ticket ← need (SessionTicket.sealAuthenticated oldRing (bytes 12 5) data)
  check (SessionTicket.openAuthenticated rotated ticket == some data)
    "key rotation lost a session field"
  let fresh ← need (SessionTicket.sealAuthenticated rotated (bytes 12 6) data)
  check (fresh.extract 0 4 == newKey.keyId && (SessionTicket.openAuthenticated oldRing fresh).isNone)
    "ticket was not issued by the active key"
  for invalid in [ticket.extract 0 31, ticket.extract 0 (ticket.size-1), ticket.push 0,
      ticket.set! 4 0, ticket.set! 16 (ticket[16]! ^^^ 1),
      ticket.set! (ticket.size-1) (ticket[ticket.size-1]! ^^^ 1)] do
    check ((SessionTicket.openAuthenticated rotated invalid).isNone) "tampered ticket accepted"
  let renamed : SessionTicket.KeyRing := {keys := #[{oldKey with keyId := newKey.keyId}]}
  check ((SessionTicket.openAuthenticated renamed (newKey.keyId ++ ticket.extract 4 ticket.size)).isNone)
    "key ID was not authenticated"
  for keys in [#[], #[oldKey, oldKey], #[{oldKey with keyId := bytes 3 1}],
      #[{oldKey with secret := bytes 31 2}], #[{oldKey with secret := bytes 33 2}]] do
    check ((SessionTicket.sealAuthenticated {keys} (bytes 12 7) data).isNone &&
      (SessionTicket.openAuthenticated {keys} ticket).isNone) "invalid key ring accepted"
  check ((SessionTicket.sealAuthenticated rotated (bytes 11 5) data).isNone &&
    (SessionTicket.sealAuthenticated rotated (bytes 12 8) {data with ocspResponse := bytes 17000 0}).isNone)
    "invalid nonce or oversized session accepted"
  let now := SessionTicket.createdNanoseconds data.createdAt
  let deadline := SessionTicket.createdNanoseconds data.originalCreatedAt + 604800000000000
  let config := fun time => SessionTicket.authenticatedConfig rotated (bytes 12 9) (bytes 4 10) time
  check (((config (now - 60000000000)).open ticket).isSome &&
    ((config (now - 60000000001)).open ticket).isNone) "ticket future skew boundary"
  check (((config deadline).open ticket).isSome && ((config (deadline + 1)).open ticket).isNone &&
    ((config (deadline + 1)).seal data).isNone) "ticket renewal extended the seven-day limit"

public def main (args : List String) : IO Unit := do
  let [certificatePath] := args | throw (IO.userError "expected Ed25519 certificate fixture")
  let chain ← result (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile certificatePath))
  let certificate ← need chain[0]?
  matrix certificate
  malformedCertificateOffers certificate
  selectionCases certificate
  signingFailureCCS certificate
  declineEarlyData certificate
  legacyVersions certificate
  requestedCertificates certificate
  requestedTicketClock certificate
  checkTicketNames certificate
  delayedRetry certificate
  pskExtensionAlerts certificate
  authenticatedCodec
  IO.println "TLS13 tickets, original transcripts, requested certificates, deferred ticket clocks, coalesced failure nonces, direct/retry handshakes, and epoch ownership passed"
