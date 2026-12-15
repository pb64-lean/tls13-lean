import Tls.Client
import Tls.Server

open Tls

private def resolveFixture (path : String) : IO String := do
  if ← System.FilePath.pathExists path then pure path
  else pure ("../tls13-lean+/" ++ path)

-- Keep comparisons generic to avoid importing private specialization IR in 4.35.
@[nospecialize] private def same [BEq α] (left right : α) : Bool := BEq.beq left right
local infix:50 (priority := high) " == " => same

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def get [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def rejected (label : String) (result : Except ε α) : IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError (label ++ " unexpectedly succeeded"))

private def load (name : String) : IO (ByteArray × TLS13.X509.Certificate) := do
  let pem ← IO.FS.readFile (← resolveFixture s!"Test/Fixtures/Identity/{name}.pem")
  let certs ← get (TLS13.X509.PEM.decodeCertificates pem)
  let der := certs[0]!
  pure (der, ← get (TLS13.X509.Certificate.decode der))

private def key (name : String) : IO ByteArray := do
  let der ← IO.FS.readBinFile (← resolveFixture s!"Test/Fixtures/Identity/{name}-key.der")
  check "test key is an Ed25519 PKCS8 seed" (der.size == 48)
  pure (der.extract 16 48)

private def bytes (value : UInt8) : ByteArray := ByteArray.mk (Array.replicate 32 value)

private def scalar (width : Nat) (value : UInt8) : ByteArray :=
  (ByteArray.mk (Array.replicate (width - 1) 0)).push value

private def rsaKey : IO HaclStar.RSA.Key := do
  let file ← resolveFixture "Test/Fixtures/RSA/rsa2048-pkcs1.key"
  let blocks ← get (TLS13.X509.PEM.decode (← IO.FS.readFile file))
  let outer ← get (TLS13.X509.DER.decode blocks[0]!.der)
  let fields ← get (TLS13.X509.DER.decodeAll outer.contents)
  let unsigned := fun i =>
    let bytes := fields[i]!.contents
    if bytes[0]? == some 0 then bytes.extract 1 bytes.size else bytes
  pure { n := unsigned 1, e := unsigned 2, d := unsigned 3
         crt := some ⟨unsigned 4, unsigned 5, unsigned 6, unsigned 7, unsigned 8⟩ }

open TLS13.X509.RSA in
private def checkRSAIdentity (der : ByteArray) (rsa : HaclStar.RSA.Key) (now : Int) : IO Unit := do
  let create := fun key => Identity.createWithKey #[der] (.rsa key) .clientAuth now
  let some crt := rsa.crt | throw (IO.userError "missing RSA CRT fixture")
  let _ ← get (create rsa)
  let raw := { rsa with crt := none }
  let _ ← get (create raw)
  let period := Nat.lcm (os2ip crt.p - 1) (os2ip crt.q - 1)
  let d := os2ip rsa.d
  let e := os2ip rsa.e
  let n := os2ip rsa.n
  -- This incorrect odd exponent passes public-image tests on both 2 and 4.
  let wrong := d + period / 2
  check "half-period mutation fools individual pairwise checks"
    (wrong % 2 == 1 && wrong < n && (e * wrong) % period != 1 &&
      modPow 2 (e * wrong) n == 2 && modPow 4 (e * wrong) n == 4)
  rejected "RSA half-period exponent" (create {raw with d := ← get (i2osp wrong rsa.d.size)})
  let _ ← get (create {raw with d := ← get (i2osp (d + period) rsa.d.size)})
  for (label, d) in [("zero", ByteArray.mk #[0]), ("one", ByteArray.mk #[1]),
      ("two", ByteArray.mk #[2]), ("inconsistent odd exponent", ByteArray.mk #[3]),
      ("equal to n", rsa.n), ("above n", ByteArray.mk (Array.replicate rsa.n.size 255))] do
    rejected s!"RSA private exponent {label}" (create {raw with d})
    rejected s!"RSA CRT private exponent {label}" (create {rsa with d})
  rejected "different RSA modulus" (create {raw with n := rsa.n.set! 1 (rsa.n[1]! ^^^ 1)})
  for (label, invalid) in [
      ("empty p", {crt with p := .empty}),
      ("noncanonical q", {crt with q := ByteArray.mk #[0] ++ crt.q}),
      ("wrong factor product", {crt with q := crt.q.push 1}),
      ("noncanonical dp", {crt with dp := ByteArray.mk #[0] ++ crt.dp}),
      ("inconsistent dp", {crt with dp := ByteArray.mk #[1]}),
      ("inconsistent dq", {crt with dq := ByteArray.mk #[1]}),
      ("dp equal to p", {crt with dp := crt.p}),
      ("dq equal to q", {crt with dq := crt.q}),
      ("zero dq", {crt with dq := ByteArray.mk #[0]}),
      ("empty qInv", {crt with qInv := .empty}),
      ("qInv = 1", {crt with qInv := ByteArray.mk #[1]}),
      ("qInv equal to p", {crt with qInv := crt.p})] do
    rejected s!"RSA CRT {label}" (create {rsa with crt := some invalid})

open TLS13.X509 in
/-- Reissue the same extension-free leaf as v1, v2 and v3. Each has the
correct issuer signature and key, and no EKU or KeyUsage restriction. -/
private def checkVersions (clientDer seed : ByteArray) (root : TLS13.X509.Certificate)
    (now : Int) (hello : Client.Output) (server : Server.Config) : IO Unit := do
  let file ← resolveFixture "Test/Fixtures/Identity/root-key.pem"
  let .ed25519 signer ← get (PrivateKey.decodePEM (← IO.FS.readFile file))
    | throw (IO.userError "missing Ed25519 root key")
  let fields ← get (DER.decodeAll (← get (DER.decode clientDer)).contents)
  let tbs ← get (DER.decodeAll fields[0]!.contents)
  let body := (tbs.extract 1 7).foldl (fun out field => out ++ field.encoded) ByteArray.empty
  let tlv := fun tag (bytes : ByteArray) => DER.encodeHeader tag bytes.size ++ bytes
  let trust : Chain.TrustStore := { anchors := #[root] }
  let flight ← get (Server.feed (Server.start {server with
    clientAuth := some {trustStore := trust, now, requireExplicitPurpose := false}}) hello.wireBytes)
  for (version, header) in [(Version.v1, ByteArray.empty), (.v2, tbs[0]!.encoded.set! 4 1),
      (.v3, tbs[0]!.encoded)] do
    let signed := tlv .sequence (header ++ body)
    let signature := HaclStar.Signature.ed25519Sign signer signed
    let der := tlv .sequence (signed ++ fields[1]!.encoded ++ tlv .bitString (ByteArray.mk #[0] ++ signature))
    let leaf ← get (Certificate.decode der)
    check s!"standalone decoder preserves {repr version}" (leaf.tbsCertificate.version == version)
    let _ ← get (Chain.checkIssuer #[leaf] root leaf)
    let allowed := version == .v3
    for purpose in [Chain.Purpose.clientAuth, .serverAuth] do
      let validation := Chain.validate now leaf #[] trust 10 128 purpose
      check s!"TLS {repr purpose} version {repr version}"
        (if allowed then validation.isOk else validation matches .error .unsupportedVersion)
      check s!"identity {repr purpose} version {repr version}"
        ((Identity.create #[der] seed purpose now).isOk == allowed)
    let selected := Server.feed (Server.start {server with
      certificateChain := #[der], signingKey := .ed25519 seed, enforceLeafPurpose := false}) hello.wireBytes
    check s!"server credential selection {repr version}"
      (if allowed then selected.isOk else selected matches .error (.invalidConfig _))
    let message ← get (Handshake.encodeCertificate #[der])
    let received := Client.processHandshakeBuffer {hello.state with
      phase := .waitingCertificate, handshakeBuffer := {front := message.encoded}}
    check s!"client peer admission {repr version}"
      (if allowed then received.isOk else received matches .error (.badCertificate _))
    let (_, wire) ← get (Record.«seal» flight.state.readKeys?.get! .handshake message.encoded)
    let received := Server.feed flight.state wire
    check s!"server peer admission {repr version}"
      (if allowed then received.isOk else received matches .error .badClientCertificate)
    if !allowed then
      rejected "non-v3 additional certificate" (Identity.create #[clientDer, der] seed .clientAuth now)
      rejected "non-v3 server chain entry" (Server.feed (Server.start {server with
        certificateChain := server.certificateChain.push der}) hello.wireBytes)

/-- Reframe a genuine protected flight immediately before Finished. A second
version has a bad Finished MAC inside an otherwise valid encrypted record. -/
private def splitFinished (keys : Record.TrafficKeys) (record : Record.RawRecord) :
    IO (ByteArray × ByteArray × ByteArray) := do
  let (_, plain) ← get (Record.«open» keys record)
  let split := plain.fragment.size - keys.suite.hash.length - 4
  let finished := plain.fragment.extract split plain.fragment.size
  check "ends with Finished" (finished[0]? == some Handshake.finishedType)
  let (next, before) ← get (Record.«seal» keys .handshake (plain.fragment.extract 0 split))
  let (_, good) ← get (Record.«seal» next .handshake finished)
  let (_, bad) ← get (Record.«seal» next .handshake (finished.set! 4 (finished[4]! ^^^ 1)))
  pure (before, good, bad)

private def checkPublication (hello : Client.Output) (flight : Server.Output)
    (clientDer serverDer rootDer : ByteArray) : IO Unit := do
  let (_, records) ← get (Record.decodeBuffered flight.wireBytes #[])
  let start ← get (Client.feed hello.state (Record.encodeRawRecords (records.pop)))
  let (proof, good, bad) ← splitFinished start.state.readKeys?.get! records.back!
  let waiting ← get (Client.feed start.state proof)
  check "no verified path before ServerFinished"
    (waiting.state.phase == .waitingServerFinished && waiting.state.verifiedPeerChain?.isNone)
  let .error failed := Client.feedWithFailure waiting.state bad
    | throw (IO.userError "accepted corrupted ServerFinished")
  check "bad ServerFinished cannot publish a path or credentials"
    (failed.state.verifiedPeerChain?.isNone && failed.wireBytes.isEmpty)
  let response ← get (Client.feed waiting.state good)
  let some path := response.state.verifiedPeerChain? | throw (IO.userError "missing verified server path")
  check "server path and selected anchor" (path.leaf.encoded == serverDer &&
    path.anchor.encoded == rootDer && path.path.map (·.encoded) == #[serverDer, rootDer])

  let (_, records) ← get (Record.decodeBuffered response.wireBytes #[])
  let (proof, good, bad) ← splitFinished flight.state.readKeys?.get! records.back!
  let waiting ← get (Server.feed flight.state proof)
  check "client proof is pending before ClientFinished" (waiting.state.clientAuthenticationComplete &&
    waiting.state.pendingVerifiedChain?.isSome && !waiting.state.connected &&
    waiting.state.verifiedPeerChain?.isNone && waiting.state.peerCertificates.isEmpty &&
    !waiting.state.clientCertificateVerified)
  let .error failed := Server.feedWithFailure waiting.state bad
    | throw (IO.userError "accepted corrupted ClientFinished")
  check "bad ClientFinished cannot publish a path" (failed.state.verifiedPeerChain?.isNone &&
    failed.state.peerCertificates.isEmpty && !failed.state.clientCertificateVerified)
  let done ← get (Server.feed waiting.state good)
  let some path := done.state.verifiedPeerChain? | throw (IO.userError "missing verified client path")
  check "client path and selected anchor" (done.state.clientCertificateVerified &&
    done.state.pendingVerifiedChain?.isNone && path.leaf.encoded == clientDer &&
    path.anchor.encoded == rootDer && path.path.map (·.encoded) == #[clientDer, rootDer])

/-- The RSAE and SHA-384-restricted PSS certificates share the same RSA key.
Both signatures verify mathematically. Only the RSAE SPKI is eligible for
the request-only offer, even if the hash matches the PSS parameters. -/
private def checkRequestedRSA (rsae pss : ByteArray) (rsa : HaclStar.RSA.Key)
    (entropy : Signing.Entropy) : IO Unit := do
  let state : Server.State := { Server.start default with
    phase := .waitingClientFinished, requestClientCertificate := true
    clientHandshakeSecret? := some (bytes 1), transcript := "request-only".toUTF8 }
  for (der, allowed) in [(rsae, true), (pss, false)] do
    let presented ← get (Handshake.encodeCertificate #[der])
    let waiting ← get (Server.acceptRequestedCertificate state presented)
    let some leaf := waiting.pendingPeerLeaf | throw (IO.userError "missing requested leaf")
    let spki := leaf.tbsCertificate.subjectPublicKeyInfo
    if !allowed then
      check "SHA-384 PSS fixture" (leaf.tbsCertificate.serialNumber == 45 &&
        TLS13.X509.Signature.certificateVerifySchemeCompatible .rsaPssPssSha384 spki &&
        !TLS13.X509.Signature.certificateVerifySchemeCompatible .rsaPssPssSha256 spki)
    let content ← get (TLS13.X509.Signature.clientCertificateVerifyContent
      (waiting.suite.hash.digest waiting.transcript) waiting.suite.hash)
    let now := leaf.tbsCertificate.validity.notBefore.unixSeconds * 1000000000
    for profile in [CompatProfile.strict, .go124] do
      check "request-only ticket SPKI" (PeerCertificate.restorableWithPolicy
        {certificates := #[der]} true now false 8192 profile == allowed)
      for scheme in [TLS13.X509.Signature.CertificateVerifyScheme.rsaPssRsaeSha256, .rsaPssRsaeSha384] do
        let signature ← get (Signing.sign (.rsa rsa) scheme content entropy)
        check "RSAE proof must verify under the bare RSA key"
          (TLS13.X509.Signature.verify scheme.signatureScheme spki.key content signature)
        let proof ← get (Handshake.encodeCertificateVerify scheme.code signature)
        match Server.acceptRequestedCertificate {waiting with compatProfile := profile} proof with
        | .ok next => check "request-only accepted PSS as RSAE" (allowed && next.requestedCertificateVerified)
        | .error .clientCertificateVerifyFailed => check "request-only rejected RSAE" (!allowed)
        | .error err => throw (IO.userError s!"unexpected request-only error {err}")

private def checkMultiKey (config : Client.Config) (server : Server.Config) (now : Int) : IO Unit := do
  let file ← resolveFixture "Test/Fixtures/PKIX/clients.pem"
  let ders ← get (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile file))
  let rsa ← rsaKey
  let entropy : Signing.Entropy := { nonce := some (scalar 64 3), blind := some (scalar rsa.n.size 2) }
  let cases : Array (Signing.Key × Signing.Entropy × Signing.Scheme) := #[
    (.p256 (scalar 32 1), { nonce := some (scalar 32 2) }, .ecdsaSecp256r1Sha256),
    (.p384 (scalar 48 1), { nonce := some (scalar 48 2) }, .ecdsaSecp384r1Sha384),
    (.p521 (scalar 66 1), { nonce := some (scalar 66 2) }, .ecdsaSecp521r1Sha512),
    (.rsa {rsa with crt := none}, entropy, .rsaPssRsaeSha256),
    (.rsa rsa, entropy, .rsaPssPssSha256),
    (.rsa rsa, entropy, .rsaPssPssSha384),
    (.rsa rsa, entropy, .rsaPssPssSha512)]
  check "complete client fixture set" (ders.size == cases.size)
  checkRSAIdentity ders[3]! rsa now
  checkRequestedRSA ders[3]! ders[5]! rsa entropy
  for (der, (key, supplied, scheme)) in ders.zip cases do
    let identity ← get (Identity.createWithKey #[der] key .clientAuth now true)
    check "non-Ed25519 seed projection" identity.ed25519Seed?.isNone
    let wrongKey := match key with
      | .p256 _ => Signing.Key.p256 (scalar 32 2)
      | .p384 _ => .p384 (scalar 48 2)
      | .p521 _ => .p521 (scalar 66 2)
      | _ => .rsa { rsa with e := ByteArray.mk #[3] }
    rejected "different public key or exponent" (Identity.createWithKey #[der] wrongKey .clientAuth now)
    let cfg := {config with identity := some identity, clientSigningEntropy := supplied}
    let hello ← get (Client.start cfg)
    let choose := fun offers =>
      ({hello.state with certificateRequested := true, clientSignatureAlgorithms := offers}
        : Client.State).clientCredential?.map (·.2)
    check "incompatible or certificate-only offer withholds credential"
      (choose #[Handshake.ed25519, Handshake.rsaPkcs1Sha256] == none)
    if scheme == .rsaPssRsaeSha256 then
      check "client respects server ordering and skips PSS-only schemes for RSAE"
        (choose #[0x080a, 0x0806, 0x0805] == some .rsaPssRsaeSha512 &&
         choose #[0x0805, 0x0806, 0x0804] == some .rsaPssRsaeSha384)
    let flight ← get (Server.feed (Server.start server) hello.wireBytes)
    let noEntropy := Client.feed {hello.state with clientSigningEntropy := {}} flight.wireBytes
    if let .rsa _ := key then
      rejected "missing client RSA signing entropy" noEntropy
    else
      let deterministic ← get noEntropy
      let verified ← get (Server.feed flight.state deterministic.wireBytes)
      check "deterministic client ECDSA signature" verified.state.clientCertificateVerified
    let auth ← get (Client.feed hello.state flight.wireBytes)
    check "signing inputs cleared" (auth.state.identity.isNone && auth.state.clientSigningEntropy.nonce.isNone &&
      auth.state.clientSigningEntropy.blind.isNone && auth.state.verifiedPeerChain?.isSome)
    let (_, records) ← get (Record.decodeBuffered auth.wireBytes #[])
    let (_, plain) ← get (Record.«open» flight.state.readKeys?.get! records.back!)
    let (_, rest) ← get (Handshake.decodeOne plain.fragment)
    let (proof, _) ← get (Handshake.decodeOne rest)
    let verify ← get (Handshake.parseCertificateVerify proof)
    check s!"negotiated {repr scheme}" (verify.algorithm == scheme.code)
    let done ← get (Server.feed flight.state auth.wireBytes)
    let some path := done.state.verifiedPeerChain? | throw (IO.userError "missing mTLS client path")
    check s!"{repr scheme} client mTLS" (done.state.connected && done.state.clientCertificateVerified &&
      done.state.peerCertificates.size == 1 && path.path.size == 2 && path.leaf.encoded == der)
    -- Swap the role of the PSS-restricted certificate to test ClientHello
    -- offers and client-side verification for the same three PSS-OID codes.
    if identity.subjectPublicKeyInfo.algorithm.oid == TLS13.X509.OID.rsassaPss then
      let hello ← get (Client.start config)
      let flight ← get (Server.feed (Server.start {server with
        certificateChain := #[der], signingKey := key, signingEntropy := supplied}) hello.wireBytes)
      let auth ← get (Client.feed hello.state flight.wireBytes)
      let done ← get (Server.feed flight.state auth.wireBytes)
      check "restricted PSS server scheme" (flight.state.signatureSchemeSelected == some scheme &&
        auth.state.verifiedPeerChain?.isSome && done.state.clientCertificateVerified)

def main : IO Unit := do
  let (rootDer, root) ← load "root"
  let (clientDer, clientCert) ← load "client"
  let (rotatedDer, _) ← load "rotated"
  let (serverDer, _) ← load "server"
  let clientKey ← key "client"
  let rotatedKey ← key "rotated"
  let serverKey ← key "server"
  let now := clientCert.tbsCertificate.validity.notBefore.unixSeconds + 3600
  let client ← get (Identity.create #[clientDer, rootDer] clientKey .clientAuth now true)
  let rotated ← get (Identity.create #[rotatedDer, rootDer] rotatedKey .clientAuth now true)
  rejected "wrong identity role" (Identity.create #[clientDer] clientKey .serverAuth now)
  rejected "mismatched private key" (Identity.create #[clientDer] rotatedKey .clientAuth now)
  rejected "expired local identity" (Identity.create #[clientDer] clientKey .clientAuth (now + 400000000))
  rejected "empty identity" (Identity.create #[] clientKey .clientAuth now)
  let trust : TLS13.X509.Chain.TrustStore := { anchors := #[root] }
  let _ ← get (TLS13.X509.Chain.validate now clientCert #[] trust 10 128 .clientAuth true)
  rejected "clientAuth certificate as server" (TLS13.X509.Chain.validate now clientCert #[] trust)
  let store ← IdentityStore.create client
  let old ← store.snapshot
  let generation ← store.rotate rotated
  let fresh ← store.snapshot
  check "rotation generation" (generation == 1 && fresh.generation == 1 && old.generation == 0)
  check "rotation retains coherent old snapshot" (old.identity.certificateChain[0]! == clientDer &&
    old.identity.ed25519Seed? == some clientKey && fresh.identity.certificateChain[0]! == rotatedDer &&
    fresh.identity.ed25519Seed? == some rotatedKey)
  let tasks ← (List.range 16).mapM fun worker => IO.asTask do
    let mut previous := 0
    for index in [:100] do
      let _ ← store.rotate (if (worker + index) % 2 == 0 then client else rotated)
      let snapshot ← store.snapshot
      check "concurrent snapshots never regress" (snapshot.generation ≥ previous)
      previous := snapshot.generation
      check "concurrent rotation never mixes key and certificate"
        ((snapshot.identity.certificateChain[0]! == clientDer && snapshot.identity.ed25519Seed? == some clientKey) ||
         (snapshot.identity.certificateChain[0]! == rotatedDer && snapshot.identity.ed25519Seed? == some rotatedKey))
  for task in tasks do
    match task.get with
    | .ok () => pure ()
    | .error error => throw error
  check "all concurrent rotations retained" ((← store.snapshot).generation == 1601)

  let config : Client.Config := {
    clientRandom := bytes 1
    x25519Private := bytes 2
    identity := some old.identity
    peerAuth := some { trustStore := trust, now, hostname := "localhost" } }
  let server : Server.Config := {
    serverRandom := bytes 3
    x25519Private := bytes 4
    certificateChain := #[serverDer, rootDer]
    signingKey := .ed25519 serverKey
    clientAuth := some { trustStore := trust, now } }
  let hello ← get (Client.start config)
  checkVersions clientDer clientKey root now hello server
  rejected "identity without server verification" (Client.start { config with peerAuth := none })
  let flight ← get (Server.feed (Server.start server) hello.wireBytes)
  checkPublication hello flight clientDer serverDer rootDer
  checkMultiKey config server now
  let untrustedServer ← get (Client.start { config with
    peerAuth := some { trustStore := { anchors := #[] }, now, hostname := "localhost" } })
  rejected "untrusted server before client credential disclosure"
    (Client.feed untrustedServer.state flight.wireBytes)
  let wrongHostname ← get (Client.start { config with
    peerAuth := some { trustStore := trust, now, hostname := "elsewhere.invalid" } })
  rejected "wrong server hostname before credential disclosure"
    (Client.feed wrongHostname.state flight.wireBytes)
  let response ← get (Client.feed hello.state flight.wireBytes)
  check "client connected and cleared credentials" (response.state.connected && response.state.identity.isNone)
  let completed ← get (Server.feed flight.state response.wireBytes)
  check "mutually authenticated server" (completed.state.connected &&
    completed.state.peerCertificates.size == 2 &&
    completed.state.peerCertificates[0]!.encoded == clientDer)
  check "server clears handshake secret/transcript" (completed.state.clientHandshakeSecret?.isNone &&
    completed.state.transcript.isEmpty && completed.state.clientAuth.isNone)
  let request ← get (Client.sealApplication response.state "authenticated request".toUTF8)
  let delivered ← get (Server.feed completed.state request.wireBytes)
  check "application data after mTLS" (delivered.plaintext == "authenticated request".toUTF8)
  -- Transport chunk fragmentation cannot skip or duplicate authentication.
  let mut fragmented := flight.state
  for octet in response.wireBytes do
    fragmented := (← get (Server.feed fragmented (ByteArray.mk #[octet]))).state
  check "one-byte fragmented mTLS" (fragmented.connected && fragmented.peerCertificates.size == 2)

  let noIdentity ← get (Client.start { config with identity := none })
  let required ← get (Server.feed (Server.start server) noIdentity.wireBytes)
  let emptyCertificate ← get (Client.feed noIdentity.state required.wireBytes)
  rejected "required client certificate" (Server.feed required.state emptyCertificate.wireBytes)
  let optional ← get (Server.feed (Server.start { server with
    clientAuth := some { trustStore := trust, now, required := false } }) noIdentity.wireBytes)
  let noCertificate ← get (Client.feed noIdentity.state optional.wireBytes)
  let anonymous ← get (Server.feed optional.state noCertificate.wireBytes)
  check "optional client authentication" (anonymous.state.connected && anonymous.state.peerCertificates.isEmpty &&
    !anonymous.state.clientCertificateVerified && anonymous.state.verifiedPeerChain?.isNone)

  let requestOnly ← get (Server.feed (Server.start {server with
    requestClientCertificate := true, clientAuth := none}) hello.wireBytes)
  let presentation ← get (Client.feed hello.state requestOnly.wireBytes)
  let possession ← get (Server.feed requestOnly.state presentation.wireBytes)
  check "request-only possession never publishes PKIX evidence" (possession.state.connected &&
    possession.state.peerCertificates.isEmpty && !possession.state.clientCertificateVerified &&
    possession.state.verifiedPeerChain?.isNone &&
    possession.state.unverifiedPeerPresentation.certificates == #[clientDer, rootDer] &&
    possession.state.peerIdentity == some possession.state.unverifiedPeerPresentation)
  let raw ← get (Client.start {config with identity := none, peerAuth := none})
  let rawFlight ← get (Server.feed (Server.start {server with clientAuth := none}) raw.wireBytes)
  let rawClient ← get (Client.feed raw.state rawFlight.wireBytes)
  check "missing client trust policy never publishes PKIX evidence" (rawClient.state.connected &&
    rawClient.state.peerCertificates.size == 2 && rawClient.state.verifiedPeerChain?.isNone)

  let untrusted ← get (Server.feed (Server.start { server with
    clientAuth := some { trustStore := { anchors := #[] }, now } }) hello.wireBytes)
  let untrustedResponse ← get (Client.feed hello.state untrusted.wireBytes)
  rejected "untrusted client chain" (Server.feed untrusted.state untrustedResponse.wireBytes)
  let expired ← get (Server.feed (Server.start { server with
    clientAuth := some { trustStore := trust, now := now + 400000000 } }) hello.wireBytes)
  let expiredResponse ← get (Client.feed hello.state expired.wireBytes)
  rejected "expired peer chain" (Server.feed expired.state expiredResponse.wireBytes)

  let skipped ← get (Handshake.encodeFinished (required.state.expectedClientFinished?.getD .empty))
  let (_, skipWire) ← get (Record.«seal» (required.state.readKeys?.getD default) .handshake skipped.encoded)
  rejected "Finished without required client proof" (Server.feed required.state skipWire)
  let requestMessage ← get Handshake.encodeCertificateRequest
  let parsedRequest ← get (Handshake.parseCertificateRequest requestMessage)
  check "CertificateRequest codec" (parsedRequest.signatureAlgorithms ==
    #[0x0807, 0x0403, 0x0503, 0x0603, 0x0804, 0x0805, 0x0806, 0x0809, 0x080a, 0x080b])
  let (_, reader) ← get (({bytes := requestMessage.body} : Handshake.Reader).readVector8)
  let (raw, _) ← get reader.readVector16
  let exts ← get (Handshake.parseExtensions raw)
  let some certSigs := exts.find? (·.extensionType == 50)
    | throw (IO.userError "missing X.509 signature algorithms in CertificateRequest")
  let (codes, _) ← get (({bytes := certSigs.data} : Handshake.Reader).readVector16)
  let offered ← get (Handshake.parseUInt16List codes)
  check "PKCS#1 v1.5 advertised only for X.509"
    (offered == parsedRequest.signatureAlgorithms ++ #[0x0401, 0x0501, 0x0601])
  rejected "duplicate CertificateRequest" (Client.processHandshakeBuffer { hello.state with
    phase := .waitingCertificate, certificateRequested := true
    handshakeBuffer := {front := requestMessage.encoded} })
  let clientContent ← get (TLS13.X509.Signature.clientCertificateVerifyContent (bytes 5))
  let serverContent ← get (TLS13.X509.Signature.serverCertificateVerifyContent (bytes 5))
  check "role-separated CertificateVerify" (clientContent != serverContent)
  let badSignature := HaclStar.Signature.ed25519Sign clientKey serverContent
  check "reject reflected server signature" (!TLS13.X509.Signature.verifyClientCertificateVerify
    clientCert.tbsCertificate.subjectPublicKeyInfo (bytes 5) badSignature)
  IO.println "workload identity: purpose, trust, mTLS, fragmentation, rotation, and negative tests passed"
