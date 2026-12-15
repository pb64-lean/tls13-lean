module

import all Tls.Signing
import Tls.Client
import Tls.Server
import HaclStar.Hex

open Tls

private def check (value : Bool) (label : String) : IO Unit :=
  unless value do throw (IO.userError label)

@[nospecialize] private def result [ToString ε] (value : Except ε α) : IO α :=
  match value with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def bytes (size : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate size value⟩

private def scalar (value : UInt8) : ByteArray := (bytes 31 0).push value

private def need (value : Option α) : IO α :=
  match value with
  | some value => pure value
  | none => throw (IO.userError "missing test value")

/-- Start directly at RFC 6979 step h so we can force s = 0 for the first
candidate. With d = 1, z = q - r cancels r*d. Both hashes here produce a
full-width candidate in one block. Compute the retry independently. -/
private def zeroSRetry : IO Unit := do
  for curve in [HaclStar.ECDSA.Curve.p256, .p384] do
    let hmac := if curve == .p256 then HaclStar.hmacSha256 else HaclStar.hmacSha384
    let width := curve.scalarBytes
    let key := (bytes (width - 1) 0).push 1
    let k := bytes width 0
    let first := hmac k (bytes width 1)
    let point ← need (HaclStar.ECDSA.publicKey curve first)
    let r := TLS13.X509.RSA.os2ip (point.extract 1 (width + 1)) % curve.order
    let digest ← result (TLS13.X509.RSA.i2osp (curve.order - r) width)
    let sign := if curve == .p256 then HaclStar.ECDSA.signHandshakeDigest curve key digest
      else HaclStar.ECDSA.signDigest curve key digest
    check (r != 0 && (sign first).isNone) "expected a zero-s signature"
    let nextK := hmac k (first.push 0)
    let nextV := hmac nextK first
    let second := hmac nextK nextV
    let signed ← need (Signing.rfc6979Loop curve key digest k (bytes width 1))
    check (signed.nonce == second && sign second == some signed.raw)
      s!"{curve.name} failed to advance K and V after a zero-s signature"

private def derCases : IO Unit := do
  let small ← result (Signing.encodeP256Signature (scalar 1 ++ scalar 128))
  check (small == HaclStar.Hex.decode! "300702010102020080") "minimal DER scalar/sign padding"
  let high := (bytes 32 0).set! 0 0x80
  let large ← result (Signing.encodeP256Signature (high ++ high))
  check (large.size == 72) "largest DER signature width"
  check (large.extract 0 5 == HaclStar.Hex.decode! "3046022100") "positive high-bit INTEGER"
  let (r, s) ← result (TLS13.X509.Signature.parseECDSAP256Signature large)
  check (r == high && s == high) "DER roundtrip changed scalar"
  let order := HaclStar.Hex.decode! "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551"
  for invalid in [bytes 64 0, order ++ scalar 1, scalar 1 ++ order, bytes 63 1, bytes 65 1] do
    check (!(Signing.encodeP256Signature invalid).isOk) "invalid native signature admitted"
  let publicKey ← need (HaclStar.P256.publicKey (scalar 1))
  for nonce in [some .empty, some (bytes 31 1), some (bytes 32 0), some order] do
    check (!(Signing.sign (.p256 (scalar 1)) .ecdsaSecp256r1Sha256 "content".toUTF8 { nonce }).isOk) "invalid nonce admitted"
  for hash in [TLS13.KeySchedule.Hash.sha256, .sha384] do
    let content ← result (TLS13.X509.Signature.serverCertificateVerifyContent
      (hash.digest "transcript".toUTF8) hash)
    let signature ← result (Signing.sign (.p256 (scalar 1)) .ecdsaSecp256r1Sha256 content { nonce := some (scalar 2) })
    check (TLS13.X509.Signature.verify .ecdsaP256Sha256 (.p256 publicKey) content signature)
      "selected-hash CertificateVerify signature did not verify"
    check (!TLS13.X509.Signature.verify .ecdsaP256Sha256 (.p256 publicKey) "wrong".toUTF8 signature)
      "signature verified changed content"

private def serverConfig (certificate : ByteArray) (suite : CipherSuite) : Server.Config := {
  serverRandom := bytes 32 0x33
  x25519Private := bytes 32 0x44
  certificateChain := #[certificate]
  signingKey := .p256 (scalar 1)
  signingEntropy := { nonce := some (scalar 2) }
  cipherSuites := [suite] }

/-- Re-authenticate a deliberately changed CertificateVerify with the known
test handshake keys: rejection must come from the signature check, not AEAD. -/
private def changedSignature (initial : Client.Output) (flight : Server.Output) : IO Unit := do
  let (_, records) ← result (({} : Record.Decoder).feed flight.wireBytes)
  let first ← need records[0]?
  let header ← result (Record.encodePlaintext .handshake first.fragment)
  let client ← result (Client.feed initial.state header)
  let keys ← need client.state.readKeys?
  let encrypted ← need (records.find? fun record => record.contentType == .applicationData)
  let (_, clear) ← result (Record.«open» keys encrypted)
  let mut rest := clear.fragment
  let mut replaced := ByteArray.empty
  let mut found := false
  for _ in [:8] do
    if rest.isEmpty then break
    let (message, tail) ← result (Handshake.decodeOne rest)
    rest := tail
    if message.msgType == Handshake.certificateVerifyType then
      let verify ← result (Handshake.parseCertificateVerify message)
      check (verify.algorithm == (0x0403 : UInt16)) "wrong wire signature scheme"
      let bad := verify.signature.set! (verify.signature.size - 1)
        (verify.signature[verify.signature.size - 1]! ^^^ 1)
      replaced := replaced ++ (← result (Handshake.encodeCertificateVerify verify.algorithm bad)).encoded
      found := true
    else replaced := replaced ++ message.encoded
  check (found && rest.isEmpty) "test failed to locate CertificateVerify"
  let (_, wire) ← result (Record.«seal» keys .handshake replaced)
  match Client.feed client.state wire with
  | .error .certificateVerifyFailed => pure ()
  | _ => throw (IO.userError "authenticated invalid CertificateVerify was accepted")

private def fullHandshake (certificate : ByteArray) (suite : CipherSuite) : IO Unit := do
  let config : Client.Config := {
    clientRandom := bytes 32 0x11
    x25519Private := bytes 32 0x22
    cipherSuites := #[suite] }
  let initial ← result (Client.start config)
  let server := Server.start (serverConfig certificate suite)
  for nonce in [some (bytes 32 0), some (bytes 31 1)] do
    match Server.feed { server with signingEntropy := { nonce } } initial.wireBytes with
    | .error (.invalidConfig _) => pure ()
    | _ => throw (IO.userError "server accepted invalid signing nonce")
  let deterministic ← result (Server.feed { server with signingEntropy := {} } initial.wireBytes)
  let verified ← result (Client.feed initial.state deterministic.wireBytes)
  check verified.state.connected "P-256 deterministic signature did not verify"
  let flight ← result (Server.feed server initial.wireBytes)
  check (flight.state.signingEntropy.nonce.isNone && flight.state.signingKey.isNone)
    "signed flight retained signing secret/nonce"
  check (flight.state.suite == suite) "server changed selected cipher"
  changedSignature initial flight
  let finished ← result (Client.feed initial.state flight.wireBytes)
  let connected ← result (Server.feed flight.state finished.wireBytes)
  check (connected.state.connected && finished.state.connected) "P-256 handshake incomplete"
  let sent ← result (Client.sealApplication finished.state "P-256 authenticated request".toUTF8)
  let read ← result (Server.feed connected.state sent.wireBytes)
  check (read.plaintext == "P-256 authenticated request".toUTF8) "client data changed"
  let reply ← result (Server.sealApplication read.state "P-256 authenticated response".toUTF8)
  let received ← result (Client.feed sent.state reply.wireBytes)
  check (received.plaintext == "P-256 authenticated response".toUTF8) "server data changed"
  let old ← need received.state.writeKeys?
  let update ← result (Handshake.encodeKeyUpdate .updateRequested)
  let (advanced, wire) ← result (Record.«seal» old .handshake update.encoded)
  let next ← result advanced.update
  let updatedServer ← result (Server.feed reply.state wire)
  let updatedClient ← result (Client.feed { received.state with writeKeys? := some next }
    updatedServer.wireBytes)
  let final ← result (Client.sealApplication updatedClient.state "updated".toUTF8)
  let delivered ← result (Server.feed updatedServer.state final.wireBytes)
  check (delivered.plaintext == "updated".toUTF8 && delivered.state.signingEntropy.nonce.isNone)
    "KeyUpdate changed authentication state"

private def u16 (value : UInt16) : ByteArray :=
  Handshake.appendUInt16 ByteArray.empty value

private def extension (kind : UInt16) (body : ByteArray) : Except String ByteArray := do
  return u16 kind ++ (← Handshake.encodeVector16 body)

private def rawHello (suite : CipherSuite) (algorithms : Option (List UInt16))
    (share : Option ByteArray) (offerGroups : Bool := true) : Except String Handshake.Message := do
  let versions ← extension Handshake.supportedVersionsExtension
    (← Handshake.encodeVector8 (u16 Handshake.tls13Version))
  let groups ← extension Handshake.supportedGroupsExtension
    (← Handshake.encodeVector16 (u16 Handshake.x25519Group))
  let entries ← match share with
    | none => pure ByteArray.empty
    | some share => pure (u16 Handshake.x25519Group ++ (← Handshake.encodeVector16 share))
  let keyShare ← extension Handshake.keyShareExtension (← Handshake.encodeVector16 entries)
  let signatures ← match algorithms with
    | none => pure ByteArray.empty
    | some values => do
      let vector ← Handshake.encodeVector16 (Handshake.uint16ListBytes values)
      extension Handshake.signatureAlgorithmsExtension vector
  let body := u16 Handshake.legacyTls12Version ++ bytes 32 0x11 ++
    (← Handshake.encodeVector8 ByteArray.empty) ++
    (← Handshake.encodeVector16 (u16 suite.code)) ++
    (← Handshake.encodeVector8 (ByteArray.empty.push 0)) ++
    (← Handshake.encodeVector16 (versions ++ (if offerGroups then groups ++ keyShare else .empty) ++ signatures))
  Handshake.frame Handshake.clientHelloType body

private def expectMissing (state : Server.State) (wire : ByteArray) (required : UInt16) : IO Unit := do
  let .error error@(.missingRequiredExtension kind) := Server.feed state wire
    | throw (IO.userError s!"expected missing extension {required} before group selection")
  check (kind == required && error.fatalAlertDescription? == some 109)
    "wrong mandatory ClientHello extension alert"

private def retryCases (certificate : ByteArray) (suite : CipherSuite) : IO Unit := do
  let config := serverConfig certificate suite
  let strict := Server.start config
  let compat := Server.start {config with compatProfile := .go124}
  let share := HaclStar.X25519.base (bytes 32 0x22)
  let missing ← result (rawHello suite (some [0x0403]) none false)
  let missingWire ← result (Record.encodePlaintext .handshake missing.encoded)
  expectMissing strict missingWire Handshake.supportedGroupsExtension
  let .error .noSupportedGroup := Server.feed compat missingWire
    | throw (IO.userError "Go profile changed selection without groups or key_share")
  for algorithms in [none, some [Handshake.ed25519], some [0x0503], some [0x0403]] do
    let first ← result (rawHello suite algorithms none)
    let firstWire ← result (Record.encodePlaintext .handshake first.encoded)
    if algorithms.isNone then
      expectMissing strict firstWire Handshake.signatureAlgorithmsExtension
    let retry ← result (Server.feed (if algorithms.isNone then compat else strict) firstWire)
    check (retry.state.phase == .waitingSecondClientHello &&
      retry.state.signingEntropy.nonce == config.signingEntropy.nonce && (match retry.state.signingKey with | some (.p256 key) => key == scalar 1 | _ => false))
      "HRR consumed signing material or rejected signature offer too early"
    let second ← result (rawHello suite algorithms (some share))
    let wire ← result (Record.encodePlaintext .handshake second.encoded)
    match algorithms, Server.feed retry.state wire with
    | none, .error (.missingRequiredExtension kind) =>
      check (kind == Handshake.signatureAlgorithmsExtension) "wrong missing-extension precedence"
    | some values, .ok complete =>
      check (values == [0x0403] && complete.state.phase == .waitingClientFinished && complete.state.signingEntropy.nonce.isNone)
        "successful retry did not consume signing nonce"
    | some _, .error .noSupportedSignatureScheme => pure ()
    | _, _ => throw (IO.userError "signature offer/HRR ordering mismatch")
  let invalid ← result (rawHello suite none (some (bytes 32 0)))
  let invalidWire ← result (Record.encodePlaintext .handshake invalid.encoded)
  expectMissing strict invalidWire Handshake.signatureAlgorithmsExtension
  match Server.feed compat invalidWire with
  | .error .keyExchangeFailed => pure ()
  | _ => throw (IO.userError "missing signature extension masked invalid key share")

public def main (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "P-256 certificate path required")
  let chain ← result (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile path))
  let certificate ← need chain[0]?
  zeroSRetry
  derCases
  for suite in CipherSuite.all do
    fullHandshake certificate suite
    retryCases certificate suite
  IO.println "P-256 signing: DER, nonce boundaries, all-suite handshakes, signature tampering, HRR ordering, traffic and KeyUpdate passed"
