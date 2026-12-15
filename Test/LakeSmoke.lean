import HaclStar.Hex
import HaclStar.Pbkdf2
import HaclStar.RSA
import Tls.Client
import Tls.Server

/-! Native linkage and in-memory TLS smoke test. All keys, nonces and entropy
below are deterministic public test data. -/

open HaclStar Tls

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def need (label : String) (value : Option α) : IO α :=
  match value with
  | some v => pure v
  | none => throw (IO.userError label)

private def fill (size : Nat) (byte : UInt8) : ByteArray := ⟨Array.replicate size byte⟩

-- The proof arguments erase to give the probes their native nullary ABI.
@[extern "Hacl_Hash_SHA2_sha256_backend"]
private opaque shaBackend (_ : True) : UInt32

@[extern "tls13_aes_gcm_backend"]
private opaque aesBackend (_ : True) : UInt32

private def checkDispatch : IO Unit := do
  let sha := shaBackend trivial
  let aes := aesBackend trivial
  check "unknown native backend" (sha ≤ 1 && aes ≤ 1)
  check "unexpected hardware feature bits" ((← AesGcm.hardwareFeatures) < 16)
  if (← IO.getEnv "TLS13_FORCE_SCALAR") == some "1" then
    check "forced scalar build still uses Vale" (sha == 0 && aes == 0)
  let backend := fun (id : UInt32) => if id == 0 then "portable" else "Vale"
  IO.println s!"Using {backend sha} SHA-256 and {backend aes} AES-GCM"

private def checkPrimitives : IO Unit := do
  let abc := "abc".toUTF8
  check "SHA-256" (Hex.encode (sha256 abc) ==
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  check "SHA-384" (Hex.encode (sha384 abc) ==
    "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7")
  check "SHA-512" (Hex.encode (sha512 abc) ==
    "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
    "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f")

  -- RFC 5869. Extract is HMAC with the salt as key and the first output
  -- block of Expand is HMAC(PRK, info || 0x01).
  let salt := Hex.decode! "000102030405060708090a0b0c"
  let ikm := fill 22 0x0b
  let info := Hex.decode! "f0f1f2f3f4f5f6f7f8f9"
  for hash in [TLS13.KeySchedule.Hash.sha256, .sha384] do
    let prk := hash.extract salt ikm
    check s!"{repr hash} HMAC and HKDF-Extract" (prk == hash.hmac salt ikm && prk.size == hash.length)
    check s!"{repr hash} HKDF-Expand" (hash.expand prk info hash.length.toUInt32 ==
      hash.hmac prk (info.push 1))
  let dk ← IO.ofExcept (Pbkdf2.hmacSha256 "password".toUTF8 "salt".toUTF8 2 32)
  check "PBKDF2-HMAC-SHA256" (Hex.encode dk ==
    "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43")
  check "ConstantTime" (ConstantTime.bytesEqual dk dk && !ConstantTime.bytesEqual dk (dk.push 0) &&
    !ConstantTime.stringEqual "abc" "abd")

  for suite in CipherSuite.all do
    let key := fill suite.keyLength 1
    let nonce := fill 12 2
    let encrypted := suite.encrypt key nonce abc dk
    check s!"{repr suite} AEAD" (encrypted.size == dk.size + 16 &&
      suite.decrypt key nonce abc encrypted == some dk &&
      (suite.decrypt key nonce (abc.push 0) encrypted).isNone)

  -- RFC 7748 §6.1 and RFC 8032 §7.1.
  let alice := Hex.decode! "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
  let bob := Hex.decode! "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
  check "X25519" (X25519.ecdh alice bob == some
    (Hex.decode! "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"))
  let seed := Hex.decode! "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
  let pub := Hex.decode! "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
  let sig := Signature.ed25519Sign seed .empty
  check "Ed25519" (Signature.ed25519 pub .empty sig && !Signature.ed25519 pub abc sig)

  let pair ← need "ML-KEM-768 key generation" (MLKEM768.keygen (fill 64 3))
  let enc ← need "ML-KEM-768 encapsulation" (MLKEM768.encapsulate pair.publicKey (fill 32 4))
  check "ML-KEM-768 decapsulation"
    (MLKEM768.decapsulate pair.privateKey enc.ciphertext == some enc.sharedSecret)
  -- Toy RSA vector from RsaTest. 7^27 mod 55 = 28.
  let key : RSA.Key := { n := ⟨#[55]⟩, e := ⟨#[3]⟩, d := ⟨#[27]⟩ }
  check "RSA private operation" (RSA.privateOp key ⟨#[7]⟩ ⟨#[2]⟩ == some ⟨#[28]⟩)

private def checkNist (curve : ECDSA.Curve) : IO Unit := do
  let width := curve.scalarBytes
  let scalar := (fill (width - 1) 0).push
  let a ← need s!"{curve.name} public key" (ECDSA.publicKey curve (scalar 2))
  let b ← need s!"{curve.name} peer key" (ECDSA.publicKey curve (scalar 3))
  let shared ← need s!"{curve.name} ECDH" (ECDH.ecdh curve (scalar 2) b)
  check s!"{curve.name} ECDH agreement" (ECDH.ecdh curve (scalar 3) a == some shared)
  let msg := "Lake smoke test".toUTF8
  let digest := curve.signingHash.digest msg
  let signature ← need s!"{curve.name} ECDSA signing" <|
    if curve == .p256 then Signature.ecdsaP256Sha256Sign (scalar 2) msg (scalar 5)
    else ECDSA.signDigest curve (scalar 2) digest (scalar 5)
  let r := signature.extract 0 width
  let s := signature.extract width signature.size
  check s!"{curve.name} ECDSA verification" (ECDSA.verifyDigest curve a digest r s)
  check s!"{curve.name} handshake signer"
    (ECDSA.signHandshakeDigest curve (scalar 2) digest (scalar 5) == some signature)
  if curve == .p256 then
    check "P-256 SHA-256 verification" (Signature.ecdsaP256Sha256 a msg r s)

private def handshake (cert : ByteArray) (suite : CipherSuite) (group : Handshake.NamedGroup) :
    IO Unit := do
  let hybrid := group == .x25519mlkem768
  let hello ← IO.ofExcept (Client.start {
    clientRandom := fill 32 0x11, x25519Private := fill 32 0x22
    mlkemSeed := if hybrid then some (fill 64 0x33) else none
    requestTickets := false
    cipherSuites := #[suite] })
  let server := Server.start {
    serverRandom := fill 32 0x44, x25519Private := fill 32 0x55
    mlkemEntropy := if hybrid then some (fill 32 0x66) else none
    certificateChain := #[cert], cipherSuites := [suite]
    signingKey := .ed25519 (Hex.decode! "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be")
    -- Retain the master secret through ServerFinished for an independent
    -- exporter calculation. This client does not request a ticket.
    requestClientCertificate := true, ticketConfig := some default }
  let flight ← IO.ofExcept (Server.feed server hello.wireBytes)
  check s!"{repr group} selection" (flight.state.groupSelected == some group)
  let finished ← IO.ofExcept (Client.feed hello.state flight.wireBytes)
  let connected ← IO.ofExcept (Server.feed flight.state finished.wireBytes)
  check s!"{repr suite} handshake" (connected.state.connected && finished.state.connected &&
    connected.state.suite == suite && finished.state.suite == suite)

  -- Derive RFC 8446 §7.5 output independently of both exporter APIs.
  let ticket ← need "server master secret" flight.state.pendingRequestedTicket
  let hash := suite.hash
  let secret := TLS13.KeySchedule.deriveSecretFor hash ticket.master "exp master"
    (hash.digest flight.state.transcript)
  let label := "EXPORTER-lake-smoke"
  let ctx := "context".toUTF8
  let expected ← IO.ofExcept (TLS13.KeySchedule.exporterFor hash secret label
    (hash.digest .empty) (hash.digest ctx) 32)
  let actual ← IO.ofExcept (Client.exportKeyingMaterial finished.state label 32 ctx)
  let peer ← IO.ofExcept (Server.exportKeyingMaterial connected.state label 32 ctx)
  check "TLS exporter agreement" (actual.size == 32 && actual == expected && peer == expected)

  let request ← IO.ofExcept (Client.sealApplication finished.state "request".toUTF8)
  let received ← IO.ofExcept (Server.feed connected.state request.wireBytes)
  check "client application data" (received.plaintext == "request".toUTF8)
  let reply ← IO.ofExcept (Server.sealApplication received.state "reply".toUTF8)
  let delivered ← IO.ofExcept (Client.feed request.state reply.wireBytes)
  check "server application data" (delivered.plaintext == "reply".toUTF8)
  let bye ← IO.ofExcept (Client.closeNotify delivered.state)
  let peer ← IO.ofExcept (Server.feed reply.state bye.wireBytes)
  let response ← IO.ofExcept (Server.closeNotify peer.state)
  let closed ← IO.ofExcept (Client.feed bye.state response.wireBytes)
  check "close_notify" (response.state.closed && closed.state.closed)

def main : IO Unit := do
  check s!"expected 3 cipher suites, found {CipherSuite.all.length}" (CipherSuite.all.length == 3)
  checkDispatch
  checkPrimitives
  for curve in [ECDSA.Curve.p256, .p384, .p521] do checkNist curve
  let pem := include_str "Fixtures/Tls/server_cert.pem"
  let chain ← IO.ofExcept (TLS13.X509.PEM.decodeCertificates pem)
  let cert ← need "server certificate" chain[0]?
  let groups := [Handshake.NamedGroup.x25519, .x25519mlkem768]
  let mut count := 0
  for suite in CipherSuite.all do
    for group in groups do
      handshake cert suite group
      count := count + 1
  check s!"expected 6 successful TLS 1.3 handshakes, completed {count}" (count == 6)
  IO.println s!"Lake native smoke passed for all primitives and {count} TLS 1.3 handshakes"
