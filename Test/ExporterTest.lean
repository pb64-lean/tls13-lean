import HaclStar.Hex
import HaclStar.Curve25519
import TLS13.KeySchedule
import Tls.Client
import Tls.Server

/-!
RFC 8446 / RFC 9846 §7.5 exporter checks.

- `TLS13.KeySchedule.exporterFor` against `SSL_export_keying_material` output
  from OpenSSL with no context (`use_context = 0`) and explicit contexts
  (`use_context = 1`, including ASCII and binary with embedded NUL bytes) for
  SHA-256 and SHA-384 suites.
- Direct validation checks on `TLS13.KeySchedule.exporterFor` (secret/digest
  widths, label length/character bounds including the 473-byte VLA-limit
  regression, and HKDF-Expand output limits).
- Full in-process `Tls.Client` / `Tls.Server` handshakes across all three
  cipher suites exercising `Tls.Client.exportKeyingMaterial` across empty and
  non-empty contexts, bounds, `KeyUpdate`, half-close, full-close, and
  `sealFatalAlert`.

Arguments: SHA-256 fixture, SHA-384 fixture, context fixture, server cert PEM.
-/

open HaclStar

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def fill (count : Nat) (octet : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count octet)

private def expectOk [ToString ε] (label : String) (r : Except ε α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{label}: unexpected error: {e}")

private def expectInvalidExporter (label : String) (r : Except Tls.Client.Error ByteArray) : IO Unit :=
  match r with
  | .error (.invalidExporterRequest _) => pure ()
  | .error e => throw (IO.userError s!"{label}: expected invalidExporterRequest, got {e}")
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

/-- Each row: `EXPORTER_SECRET(hex) label length(decimal) expected(hex)`. -/
private def opensslVectors (path : String) (hash : TLS13.KeySchedule.Hash)
    (expectedRows : Nat) : IO Nat := do
  let text ← IO.FS.readFile path
  let rows := (text.splitOn "\n").filter fun line =>
    let line := line.trimAscii.toString
    !line.isEmpty && !line.startsWith "#"
  check s!"{path}: expected {expectedRows} rows, got {rows.length}" (rows.length == expectedRows)
  for line in rows, i in [0:rows.length] do
    let fields := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
    let [secret, label, length, expected] := fields
      | throw (IO.userError s!"{path} row {i}: expected 4 fields")
    let some length := length.toNat? | throw (IO.userError s!"{path} row {i}: length")
    let got ← expectOk s!"exporter {i} ({label}, {length})" <|
      TLS13.KeySchedule.exporterFor hash (Hex.decode! secret) label
        (hash.digest ByteArray.empty) (hash.digest ByteArray.empty) length
    check s!"exporter {i} ({label}, {length}): got {Hex.encode got}, want {expected}"
      (Hex.encode got == expected)
  return rows.length

/-- Each row: `hash EXPORTER_SECRET(hex) label context(hex or "-") length(decimal) expected(hex)`. -/
private def opensslContextVectors (path : String) (expectedRows : Nat) : IO Nat := do
  let text ← IO.FS.readFile path
  let rows := (text.splitOn "\n").filter fun line =>
    let line := line.trimAscii.toString
    !line.isEmpty && !line.startsWith "#"
  check s!"{path}: expected {expectedRows} rows, got {rows.length}" (rows.length == expectedRows)
  for line in rows, i in [0:rows.length] do
    let fields := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
    let [hashName, secret, label, ctxField, length, expected] := fields
      | throw (IO.userError s!"{path} row {i}: expected 6 fields")
    let hash ← match hashName with
      | "sha256" => pure TLS13.KeySchedule.Hash.sha256
      | "sha384" => pure TLS13.KeySchedule.Hash.sha384
      | other => throw (IO.userError s!"{path} row {i}: unknown hash {other}")
    let context := if ctxField == "-" then ByteArray.empty else Hex.decode! ctxField
    let some length := length.toNat? | throw (IO.userError s!"{path} row {i}: length")
    let got ← expectOk s!"context exporter {i}" <|
      TLS13.KeySchedule.exporterFor hash (Hex.decode! secret) label
        (hash.digest ByteArray.empty) (hash.digest context) length
    check s!"context exporter {i} ({hashName}, {ctxField}, {length}): got {Hex.encode got}, want {expected}"
      (Hex.encode got == expected)
  return rows.length

private def expectErr (label : String) (r : Except ε α) : IO Unit :=
  match r with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly succeeded")

private def directExporterValidation : IO Unit := do
  for hash in [TLS13.KeySchedule.Hash.sha256, .sha384] do
    let secret := fill hash.length 0x42
    let emptyH := hash.digest ByteArray.empty
    let maxLen := TLS13.KeySchedule.maxExporterLength hash
    -- Regression: a 473-byte label exceeds the 514-byte HKDF info cap and must be rejected
    -- rather than expanding an empty intermediate PRK.
    let longLabel := String.ofList (List.replicate 473 'a')
    expectErr s!"direct {repr hash} 473-byte label rejected"
      (TLS13.KeySchedule.exporterFor hash secret longLabel emptyH emptyH 32)
    expectErr s!"direct {repr hash} empty label rejected"
      (TLS13.KeySchedule.exporterFor hash secret "" emptyH emptyH 32)
    expectErr s!"direct {repr hash} NUL label rejected"
      (TLS13.KeySchedule.exporterFor hash secret "EXPORTER\x00x" emptyH emptyH 32)
    expectErr s!"direct {repr hash} non-ASCII label rejected"
      (TLS13.KeySchedule.exporterFor hash secret "EXPORTER-é" emptyH emptyH 32)
    expectErr s!"direct {repr hash} short secret rejected"
      (TLS13.KeySchedule.exporterFor hash (fill (hash.length - 1) 0x42) "EXPORTER" emptyH emptyH 32)
    expectErr s!"direct {repr hash} bad emptyHash rejected"
      (TLS13.KeySchedule.exporterFor hash secret "EXPORTER" ByteArray.empty emptyH 32)
    expectErr s!"direct {repr hash} bad contextHash rejected"
      (TLS13.KeySchedule.exporterFor hash secret "EXPORTER" emptyH ByteArray.empty 32)
    expectErr s!"direct {repr hash} maxLen+1 rejected"
      (TLS13.KeySchedule.exporterFor hash secret "EXPORTER" emptyH emptyH (maxLen + 1))
    let z ← expectOk s!"direct {repr hash} len 0" <|
      TLS13.KeySchedule.exporterFor hash secret "EXPORTER" emptyH emptyH 0
    check s!"direct {repr hash} len 0 empty" z.isEmpty

private def establishPair (certDer : ByteArray) (suite : Tls.CipherSuite)
    (ticketConfig : Option Tls.SessionTicket.Config := none)
    (resumptionTicket : Option Tls.Client.ResumptionTicket := none)
    (retry : Bool := false) (nowNanos : Int := 0) :
    IO (Tls.Client.State × Tls.Server.State) := do
  let serverPriv := Hex.decode! "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be"
  let c0 ← expectOk "client start" <| Tls.Client.start {
    clientRandom := fill 32 0x51
    x25519Private := fill 32 0x52
    cipherSuites := #[suite]
    initialKeyShareGroups := if retry then some #[] else none
    resumptionTicket, nowNanos
  }
  check "exporter refused before handshake completes"
    (match Tls.Client.exportKeyingMaterial c0.state "EXPORTER-test" 32 with
      | .error (.notConnected _) => true
      | _ => false)
  let s0 := Tls.Server.start {
    serverRandom := fill 32 0x61
    x25519Private := fill 32 0x62
    certificateChain := #[certDer]
    signingKey := .ed25519 serverPriv
    cipherSuites := [suite]
    ticketConfig
  }
  expectErr "server exporter before completion" (Tls.Server.exportKeyingMaterial s0 "test" 32)
  let (s0, c0) ← if retry then do
    let retryFlight ← expectOk "issue HRR" (Tls.Server.feed s0 c0.wireBytes)
    check "expected HRR" (retryFlight.state.phase == .waitingSecondClientHello)
    let ch2 ← expectOk "client retry" (Tls.Client.feed c0.state retryFlight.wireBytes)
    pure (retryFlight.state, ch2)
  else pure (s0, c0)
  let s1 ← expectOk "server feed 1" (Tls.Server.feed s0 c0.wireBytes)
  let c1 ← expectOk "client feed 1" (Tls.Client.feed c0.state s1.wireBytes)
  let s2 ← expectOk "server feed 2" (Tls.Server.feed s1.state c1.wireBytes)
  check s!"{repr suite} client connected" c1.state.connected
  check s!"{repr suite} server connected" s2.state.connected
  pure (c1.state, s2.state)

private def checkPskSelection (ticket : Tls.Client.ResumptionTicket) : IO Unit := do
  let config : Tls.Client.Config := {
    clientRandom := fill 32 0x31, x25519Private := fill 32 0x32
    nowNanos := ticket.receivedAtNanos + 1234567890 }
  let offered ← expectOk "offer PSK" (Tls.Client.start {config with resumptionTicket := some ticket})
  let some hello ← expectOk "peek PSK" (Tls.Server.peekClientHello offered.wireBytes)
    | throw (IO.userError "incomplete ClientHello")
  let offer ← expectOk "parse PSK" (Tls.SessionTicket.parseOffer hello)
  check "unexpected modes or ticket age" (offer.modes == ByteArray.mk #[1] &&
    offer.identities == #[⟨ticket.ticket, ticket.ticketAgeAdd + 1234⟩])
  check "incorrect PSK binder"
    (offer.binders == #[Tls.SessionTicket.binder ticket.suite.hash ticket.psk offer.truncated])
  let reply := fun (suite : Tls.CipherSuite) index => do
    let message ← expectOk "PSK ServerHello" (Tls.Handshake.encodeServerHelloPsk
      (fill 32 0x41) .empty .x25519 (X25519.base (fill 32 0x42)) suite.code index)
    expectOk "PSK ServerHello record" (Tls.Record.encodePlaintext .handshake message.encoded)
  let wrongHash := if ticket.suite == .aes256GcmSha384 then
    Tls.CipherSuite.aes128GcmSha256 else .aes256GcmSha384
  for (suite, index) in [(ticket.suite, (1 : UInt16)), (wrongHash, 0)] do
    let .error (.illegalParameter _) := Tls.Client.feed offered.state (← reply suite index)
      | throw (IO.userError "accepted a bad PSK index or incompatible suite")
  let plain ← expectOk "start without PSK" (Tls.Client.start config)
  let .error (.unsupportedExtension _) := Tls.Client.feed plain.state (← reply ticket.suite 0)
    | throw (IO.userError "accepted unsolicited server PSK selection")

private def resumeSuite (certDer : ByteArray) (suite : Tls.CipherSuite) : IO Unit := do
  let first : Tls.SessionTicket.TicketKey := ⟨"old1".toUTF8, fill 32 17⟩
  let second : Tls.SessionTicket.TicketKey := ⟨"new2".toUTF8, fill 32 18⟩
  let ring : Tls.SessionTicket.KeyRing := ⟨#[second, first]⟩
  let issue := fun keys nonce now => Tls.SessionTicket.authenticatedConfig keys
    (fill 12 nonce) (fill 4 nonce) now
  let (client, server) ← establishPair certDer suite (some (issue ⟨#[first]⟩ 1 0)) none true
  let exporter := fun c s => do
    let a ← expectOk "client context" (Tls.Client.exportKeyingMaterial c "EXPORTER-resume" 63 (fill 7 3))
    let b ← expectOk "server context" (Tls.Server.exportKeyingMaterial s "EXPORTER-resume" 63 (some (fill 7 3)))
    check "exporter disagreement" (a == b)
    return a
  let original ← exporter client server
  let some ticket := (Tls.Client.exportResumptionTickets client 0)[0]?
    | throw (IO.userError "missing ticket")
  let some opened := Tls.SessionTicket.openAuthenticated ring ticket.ticket
    | throw (IO.userError "rotation failed")
  check "PSK derivation disagrees" (ticket.psk == opened.secret)
  checkPskSelection ticket
  for (retry, index) in [(false, (2 : UInt8)), (true, 3)] do
    let (c, s) ← establishPair certDer suite (some (issue ring index 1000000000)) (some ticket) retry 1000000000
    check "expected PSK-DHE" (c.resumed && s.resumed && c.peerCertificates.size == 1)
    let fresh ← exporter c s
    check "resumed exporter unchanged" (fresh != original)
    let some renewed := (Tls.Client.exportResumptionTickets c 1000000000)[0]?
      | throw (IO.userError "missing renewed ticket")
    check "old ticket key still active" (renewed.ticket.extract 0 4 == second.keyId)
    let sent ← expectOk "request update and send" <|
      Tls.Client.run c [.requestKeyUpdate true, .send "after update".toUTF8]
    let received ← expectOk "peer update and read" (Tls.Server.feed s sent.wireBytes)
    check "resumed application read" (received.plaintext == "after update".toUTF8)
    let replied ← expectOk "server initiated update" <|
      Tls.Server.run received.state [.requestKeyUpdate false, .send "reply".toUTF8]
    let read ← expectOk "peer update and reply"
      (Tls.Client.feed sent.state (received.wireBytes ++ replied.wireBytes))
    check "resumed application reply" (read.plaintext == "reply".toUTF8)
    check "rekey changed exporter" ((← exporter read.state replied.state) == fresh)
  -- Check local expiry and independent server-side rejection of a stale ticket.
  for (age, index) in [(604800000000000, (4 : UInt8)), (1000000000, 5)] do
    let (c, s) ← establishPair certDer suite (some (issue ring index 604801000000000))
      (some ticket) false age
    check "expired ticket did not fall back" (!c.resumed && !s.resumed)
    let _ ← exporter c s

private def endToEndSuite (certDer : ByteArray) (suite : Tls.CipherSuite) : IO Unit := do
  let (client, server) ← establishPair certDer suite
  let hash := suite.hash
  let some secret := client.exporterMasterSecret?
    | throw (IO.userError s!"{repr suite}: missing exporterMasterSecret?")
  check s!"{repr suite} exporter secret width" (secret.size == hash.length)

  -- Omitted context matches explicit empty context; non-empty and binary contexts differ
  -- and agree byte-for-byte with TLS13.KeySchedule.exporterFor.
  let eDefault ← expectOk "export default ctx" <|
    Tls.Client.exportKeyingMaterial client "EXPORTER-e2e" 32
  let eEmpty ← expectOk "export empty ctx" <|
    Tls.Client.exportKeyingMaterial client "EXPORTER-e2e" 32 ByteArray.empty
  check s!"{repr suite} default == empty ctx" (eDefault == eEmpty)
  let peer ← expectOk "server exporter" (Tls.Server.exportKeyingMaterial server "EXPORTER-e2e" 32)
  check "full handshake exporter disagreement" (peer == eDefault)
  expectErr "server invalid exporter label" (Tls.Server.exportKeyingMaterial server "" 32)
  expectErr "server excessive exporter length" (Tls.Server.exportKeyingMaterial server "test" 65536)
  expectErr "closed server KeyUpdate" (Tls.Server.requestKeyUpdate {server with localClosed := true})
  expectErr "closed client KeyUpdate" (Tls.Client.requestKeyUpdate {client with localClosed := true})
  expectErr "server KeyUpdate limit" (Tls.Server.requestKeyUpdate
    {server with sendingKeyUpdates := Tls.Server.maxSendingKeyUpdates})
  expectErr "client KeyUpdate limit" (Tls.Client.requestKeyUpdate
    {client with sendingKeyUpdates := Tls.Client.maxSendingKeyUpdates})

  let binCtx := ByteArray.mk #[0x00, 0x01, 0x02, 0x00, 0xff]
  let eAscii ← expectOk "export ascii ctx" <|
    Tls.Client.exportKeyingMaterial client "EXPORTER-e2e" 32 "hello world".toUTF8
  let eBin ← expectOk "export binary ctx" <|
    Tls.Client.exportKeyingMaterial client "EXPORTER-e2e" 48 binCtx
  check s!"{repr suite} empty != ascii ctx" (eEmpty != eAscii)
  check s!"{repr suite} binary ctx len 48" (eBin.size == 48)
  let directBin ← expectOk "direct binary ctx" <|
    TLS13.KeySchedule.exporterFor hash secret "EXPORTER-e2e"
      (hash.digest ByteArray.empty) (hash.digest binCtx) 48
  check s!"{repr suite} client matches exporterFor on binary ctx" (eBin == directBin)

  -- Label & length bounds.
  expectInvalidExporter "empty label" (Tls.Client.exportKeyingMaterial client "" 16)
  expectInvalidExporter "250-byte label"
    (Tls.Client.exportKeyingMaterial client (String.ofList (List.replicate 250 'a')) 16)
  expectInvalidExporter "NUL in label"
    (Tls.Client.exportKeyingMaterial client "EXPORTER\x00tail" 16)
  expectInvalidExporter "non-ASCII label"
    (Tls.Client.exportKeyingMaterial client "EXPORTER-é" 16)
  let e1 ← expectOk "1-byte label" (Tls.Client.exportKeyingMaterial client "x" 16)
  let e249 ← expectOk "249-byte label"
    (Tls.Client.exportKeyingMaterial client (String.ofList (List.replicate 249 'a')) 16)
  check "1-byte label len 16" (e1.size == 16)
  check "249-byte label len 16" (e249.size == 16)

  let maxLen := TLS13.KeySchedule.maxExporterLength hash
  let e0 ← expectOk "len 0" (Tls.Client.exportKeyingMaterial client "EXPORTER-e2e" 0 binCtx)
  check "len 0 empty" e0.isEmpty
  let eMax ← expectOk "maxLen" (Tls.Client.exportKeyingMaterial client "EXPORTER-e2e" maxLen binCtx)
  check s!"maxLen {maxLen}" (eMax.size == maxLen)
  expectInvalidExporter "maxLen + 1"
    (Tls.Client.exportKeyingMaterial client "EXPORTER-e2e" (maxLen + 1) binCtx)

  -- Stability across KeyUpdate.
  let kuMsg ← expectOk "encode KeyUpdate" (Tls.Handshake.encodeKeyUpdate .updateRequested)
  let some sWrite := server.writeKeys? | throw (IO.userError "missing server writeKeys")
  let (_, kuWire) ← expectOk "seal KeyUpdate" (Tls.Record.«seal» sWrite .handshake kuMsg.encoded)
  let cKu ← expectOk "client feed KeyUpdate" (Tls.Client.feed client kuWire)
  let eAfterKu ← expectOk "export after KeyUpdate" <|
    Tls.Client.exportKeyingMaterial cKu.state "EXPORTER-e2e" 48 binCtx
  check s!"{repr suite} exporter unchanged across KeyUpdate" (eAfterKu == eBin)

  -- Half-close keeps exporter available; full close drops it and returns connectionClosed.
  let cLocalClose ← expectOk "client closeNotify" (Tls.Client.closeNotify client)
  let eHalfLocal ← expectOk "export after local closeNotify" <|
    Tls.Client.exportKeyingMaterial cLocalClose.state "EXPORTER-e2e" 32
  check "local half-close export matches" (eHalfLocal == eDefault)

  let sClose ← expectOk "server closeNotify" (Tls.Server.closeNotify server)
  let sBoth ← expectOk "server both closed" (Tls.Server.feed sClose.state cLocalClose.wireBytes)
  check "server full close kept exporter" sBoth.state.exporterMasterSecret?.isNone
  expectErr "server closed exporter" (Tls.Server.exportKeyingMaterial sBoth.state "test" 32)
  let sFatal ← expectOk "server fatal alert" (Tls.Server.sealFatalAlert server 80)
  check "server fatal alert kept exporter" sFatal.state.exporterMasterSecret?.isNone
  let cPeerClose ← expectOk "client recv peer close_notify" (Tls.Client.feed client sClose.wireBytes)
  let eHalfPeer ← expectOk "export after peer close_notify" <|
    Tls.Client.exportKeyingMaterial cPeerClose.state "EXPORTER-e2e" 32
  check "peer half-close export matches" (eHalfPeer == eDefault)

  let cBothClosed ← expectOk "client recv peer close_notify after local close" <|
    Tls.Client.feed cLocalClose.state sClose.wireBytes
  check "full close clears exporterMasterSecret?" cBothClosed.state.exporterMasterSecret?.isNone
  check "full close rejects export with connectionClosed"
    (match Tls.Client.exportKeyingMaterial cBothClosed.state "EXPORTER-e2e" 32 with
      | .error .connectionClosed => true
      | _ => false)

  -- sealFatalAlert clears exporterMasterSecret? and rejects further export.
  let cFatal ← expectOk "sealFatalAlert" (Tls.Client.sealFatalAlert client 80)
  check "sealFatalAlert clears exporterMasterSecret?" cFatal.state.exporterMasterSecret?.isNone
  check "sealFatalAlert state rejects export with connectionClosed"
    (match Tls.Client.exportKeyingMaterial cFatal.state "EXPORTER-e2e" 32 with
      | .error .connectionClosed => true
      | _ => false)

  -- Malformed or missing secret in synthetic state fails explicitly.
  check "missing secret in connected state -> internalState"
    (match Tls.Client.exportKeyingMaterial { client with exporterMasterSecret? := none } "EXPORTER-e2e" 32 with
      | .error (.internalState _) => true
      | _ => false)
  check "truncated secret in connected state -> internalState"
    (match Tls.Client.exportKeyingMaterial { client with exporterMasterSecret? := some (fill 8 0x11) } "EXPORTER-e2e" 32 with
      | .error (.internalState _) => true
      | _ => false)

def main (args : List String) : IO Unit := do
  let [sha256Fixture, sha384Fixture, contextFixture, certPath] := args
    | throw (IO.userError "usage: exporter_test SHA256_FIXTURE SHA384_FIXTURE CONTEXT_FIXTURE SERVER_CERT_PEM")
  let n ← opensslVectors sha256Fixture .sha256 5
  let n384 ← opensslVectors sha384Fixture .sha384 5
  let nCtx ← opensslContextVectors contextFixture 6
  directExporterValidation
  let pem ← IO.FS.readFile certPath
  let certs ← expectOk "decode server_cert.pem" (TLS13.X509.PEM.decodeCertificates pem)
  let some certDer := certs[0]? | throw (IO.userError "server_cert.pem contained no certificate")
  for suite in [Tls.CipherSuite.chacha20Poly1305Sha256, .aes128GcmSha256, .aes256GcmSha384] do
    endToEndSuite certDer suite
    resumeSuite certDer suite
  IO.println s!"exporter: {n} SHA-256, {n384} SHA-384, {nCtx} context OpenSSL vectors + 3-suite client e2e passed"
