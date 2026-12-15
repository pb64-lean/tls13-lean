module

public import HaclStar.ConstantTime
public import HaclStar.Curve25519
public import HaclStar.Hmac
public import HaclStar.P256
public import HaclStar.ECDH
public import Tls.Hybrid
public import HaclStar.Sha256
public import Tls.Handshake
public import Tls.Identity
public import Tls.Record
public import TLS13.KeySchedule
public import TLS13.X509

set_option backward.do.legacy true

public section

namespace Tls
namespace Client

/-!
A minimal, pure TLS 1.3 client handshake and record machine.

The engine deliberately performs no I/O and obtains no entropy itself. A
caller supplies the ClientHello random, legacy session id, and ephemeral
private scalars to `start`, writes the returned `wireBytes`, and subsequently
passes transport chunks to `feed`. Every server CertificateVerify is checked
cryptographically against the leaf certificate before the handshake can
complete. Certificate-chain and hostname validation remain separate policy
steps for verification modes.
-/

/-- Fresh values and policy used to construct a TLS connection. The X25519
and optional NIST-curve scalars must be independently generated for this connection
and must never be reused across connections; the pure API cannot enforce that
RFC 9846 §4.3.8 caller obligation. -/
structure PeerAuthPolicy where
  trustStore : TLS13.X509.Chain.TrustStore
  now : Int
  hostname : String
  requireExplicitPurpose : Bool := false
  deriving Inhabited

structure Config where
  clientRandom : ByteArray
  x25519Private : ByteArray
  /-- Each configured NIST scalar contributes a first-flight share alongside X25519. -/
  p256Private : Option ByteArray := none
  p384Private : Option ByteArray := none
  p521Private : Option ByteArray := none
  mlkemSeed : Option ByteArray := none
  legacySessionId : ByteArray := ByteArray.empty
  serverName : Option String := none
  /-- ALPN protocols to offer, in preference order (empty omits ALPN). -/
  alpnProtocols : Array String := #[]
  cipherSuites : Array CipherSuite := CipherSuite.all.toArray
  /-- Configured groups to advertise in supported_groups without a first-flight
  key share. A server that selects one answers with a HelloRetryRequest, and the
  second ClientHello carries only that group's share (RFC 8446 §4.1.4). -/
  deferredGroups : Array Handshake.NamedGroup := #[]
  /-- Optional immutable client credentials; sent only after CertificateRequest.
  Capture an IdentityStore snapshot once before `start` to support rotation. -/
  identity : Option Identity := none
  /-- Required with client credentials: verify the server before disclosing a
  client certificate. Also usable without mTLS for in-engine verification. -/
  peerAuth : Option PeerAuthPolicy := none
  deriving Inhabited

/-- Strict server-handshake ordering; CertificateRequest is consumed at the
start of waitingCertificate without introducing an additional record epoch. -/
inductive Phase where
  | waitingServerHello
  | waitingEncryptedExtensions
  | waitingCertificate
  | waitingCertificateVerify
  | waitingServerFinished
  | connected
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Phase

def render : Phase → String
  | .waitingServerHello => "ServerHello"
  | .waitingEncryptedExtensions => "EncryptedExtensions"
  | .waitingCertificate => "Certificate"
  | .waitingCertificateVerify => "CertificateVerify"
  | .waitingServerFinished => "Finished"
  | .connected => "post-handshake message"

end Phase

/-- Protocol and handshake errors are fatal: the caller must discard the state
supplied to the operation that returned the error (after optionally sealing a
fatal alert from `Failure.state`). Local read-only exporter query errors from
`exportKeyingMaterial` (`invalidExporterRequest`, `notConnected`,
`connectionClosed`) do not mutate or invalidate an open connection. -/
inductive Error where
  | invalidEntropy (field : String) (expected actual : Nat)
  | invalidPrivateKey (group : Handshake.NamedGroup)
  | handshakeCodec (message : String)
  | recordLayer (error : Record.Error)
  | keyExchangeFailed
  | unexpectedRecord (phase : Phase) (contentType : Record.ContentType)
  | unexpectedHandshake (phase : Phase) (actual : UInt8)
  | invalidCompatibilityChangeCipherSpec
  | interleavedHandshake
  | invalidAlertLength (actual : Nat)
  | invalidAlertLevel (actual : UInt8)
  | peerAlert (level description : UInt8)
  | peerClosedDuringHandshake
  | badCertificate (message : String)
  | illegalParameter (message : String)
  | certificateVerifySchemeMismatch (algorithm : UInt16)
  | certificateVerifyFailed
  | finishedMismatch
  | trailingHandshakeAfterFinished
  | notConnected (phase : Phase)
  | connectionClosed
  | invalidExporterRequest (message : String)
  | internalState (message : String)
  deriving Repr, Inhabited

private def contentTypeName : Record.ContentType → String
  | .changeCipherSpec => "change_cipher_spec"
  | .alert => "alert"
  | .handshake => "handshake"
  | .applicationData => "application_data"

namespace Error

def render : Error → String
  | .invalidEntropy field expected actual =>
      s!"TLS {field} must be {expected} bytes, got {actual}"
  | .invalidPrivateKey group =>
      s!"TLS {repr group} private scalar is outside the valid group order"
  | .handshakeCodec message => s!"TLS handshake codec: {message}"
  | .recordLayer error => s!"TLS record layer: {error}"
  | .keyExchangeFailed => "TLS key exchange rejected the server public key"
  | .unexpectedRecord phase contentType =>
      s!"unexpected TLS {contentTypeName contentType} record while waiting for {phase.render}"
  | .unexpectedHandshake phase actual =>
      s!"unexpected TLS handshake message {actual} while waiting for {phase.render}"
  | .invalidCompatibilityChangeCipherSpec =>
      "invalid TLS 1.3 compatibility ChangeCipherSpec"
  | .interleavedHandshake =>
      "TLS handshake fragments were interleaved with another content type"
  | .invalidAlertLength actual =>
      s!"TLS alert payload must be exactly two bytes, got {actual}"
  | .invalidAlertLevel actual => s!"invalid TLS alert level {actual}"
  | .peerAlert level description =>
      s!"TLS peer sent alert level {level}, description {description}"
  | .peerClosedDuringHandshake => "TLS peer sent close_notify during the handshake"
  | .badCertificate message => s!"TLS bad_certificate: {message}"
  | .illegalParameter message => s!"TLS illegal_parameter: {message}"
  | .certificateVerifySchemeMismatch algorithm =>
      s!"TLS illegal_parameter: CertificateVerify scheme {algorithm} \
        is inconsistent with the leaf public key"
  | .certificateVerifyFailed =>
      "TLS decrypt_error: server CertificateVerify signature verification failed"
  | .finishedMismatch => "TLS server Finished verification failed"
  | .trailingHandshakeAfterFinished =>
      "TLS server Finished shared a record with data protected under different keys"
  | .notConnected phase =>
      s!"TLS connection is not ready for application data (waiting for {phase.render})"
  | .connectionClosed => "TLS connection is closed"
  | .invalidExporterRequest message => s!"invalid TLS exporter request: {message}"
  | .internalState message => s!"invalid internal TLS client state: {message}"

/-- Fatal TLS alert description associated with a locally detected handshake
failure. The I/O shell seals and sends this alert before discarding the
connection when handshake write keys are available. -/
def fatalAlertDescription? : Error → Option UInt8
  | .badCertificate _ => some 42
  | .illegalParameter _ => some 47
  | .certificateVerifySchemeMismatch _ => some 47
  | .certificateVerifyFailed => some 51
  | .finishedMismatch => some 51
  | .handshakeCodec _ => some 50
  | .unexpectedHandshake _ _ => some 10
  | .unexpectedRecord _ _ => some 10
  | .interleavedHandshake => some 10
  | .trailingHandshakeAfterFinished => some 10
  | .invalidAlertLength 0 => some 10
  | .invalidAlertLength _ => some 50
  | .keyExchangeFailed => some 47
  | _ => none

end Error

instance : ToString Error := ⟨Error.render⟩

/-- RFC 9846 §4.7.3's upper bound on sending traffic-secret generations.
Once this many KeyUpdates have been sent, requests for another reciprocal
update are still honored on the read side but no response is emitted. -/
def maxSendingKeyUpdates : Nat := (2 ^ 48) - 1

/--
Pure connection state. Traffic keys and ephemeral private values are kept
inside the state but the structure intentionally has no `Repr` instance, so
ordinary debugging cannot accidentally print them.
-/
structure State where
  phase : Phase
  decoder : Record.Decoder := {}
  handshakeBuffered : ByteArray := ByteArray.empty
  transcript : ByteArray := ByteArray.empty
  x25519Private : ByteArray
  p256Private : Option ByteArray := none
  p384Private : Option ByteArray := none
  p521Private : Option ByteArray := none
  mlkemKeys : Option HaclStar.MLKEM768.KeyPair := none
  legacySessionId : ByteArray
  /-- Exact cipher suites advertised by this connection's ClientHello. The
  ServerHello selection is checked against this list rather than against a
  hard-coded singleton, so adding suites does not weaken negotiation checks. -/
  offeredCipherSuites : Array UInt16 := #[]
  /-- Set only after validating the ServerHello selection against the offer. -/
  suite : CipherSuite := .chacha20Poly1305Sha256
  /-- Key-share groups actually sent in this connection's ClientHello. -/
  offeredKeyShareGroups : Array Handshake.NamedGroup := #[]
  /-- The ClientHello inputs with every configured share, before `start`
  withholds the deferred ones. A HelloRetryRequest's second ClientHello is
  built from these, so its random, offer and extensions match the first. -/
  helloConfig : Handshake.ClientHelloConfig := default
  /-- Whether the server sent a HelloRetryRequest (at most one is accepted). -/
  helloRetried : Bool := false
  /-- ALPN protocol IDs advertised by this connection's ClientHello. -/
  offeredAlpnProtocols : Array String := #[]
  identity : Option Identity := none
  peerAuth : Option PeerAuthPolicy := none
  certificateRequested : Bool := false
  clientSignaturePermitted : Bool := false
  handshakeSecret? : Option ByteArray := none
  clientHandshakeTrafficSecret? : Option ByteArray := none
  serverHandshakeTrafficSecret? : Option ByteArray := none
  readKeys? : Option Record.TrafficKeys := none
  writeKeys? : Option Record.TrafficKeys := none
  /-- RFC 8446 §7.1 `exporter_master_secret`, installed when the connection is
  established and kept for `exportKeyingMaterial`. -/
  exporterMasterSecret? : Option ByteArray := none
  /-- Number of application write-key generations installed by KeyUpdate.
  The initial application traffic secret is generation zero. -/
  sendingKeyUpdates : Nat := 0
  leafCertificate? : Option ByteArray := none
  /-- The peer's Certificate-list entries, strict-parsed once from the exact
  handshake bytes and retained in wire order (leaf first). Post-handshake
  verification policy consumes these values without decoding DER again. -/
  peerCertificates : Array TLS13.X509.Certificate := #[]
  leafPublicKey? : Option TLS13.X509.SubjectPublicKeyInfo := none
  /-- The ALPN protocol the server selected, once EncryptedExtensions is seen. -/
  alpnSelected : Option String := none
  localClosed : Bool := false
  peerClosed : Bool := false
  deriving Inhabited

namespace State

def connected (state : State) : Bool :=
  state.phase == .connected

/-- Both TLS write directions have exchanged `close_notify`. -/
def closed (state : State) : Bool :=
  state.localClosed && state.peerClosed

end State

/-- Bytes and state produced by every engine operation. -/
structure Output where
  state : State
  wireBytes : ByteArray := ByteArray.empty
  plaintext : ByteArray := ByteArray.empty
  deriving Inhabited

/-- A failed incremental feed together with the latest state completed before
the failing record. Keeping the state lets an I/O shell use the correct write
traffic epoch for a fatal alert, even when one transport chunk coalesces
ServerHello with the encrypted server flight. The decoder may already have
consumed the failing record, so this state is only for sealing an alert and
must not be resumed. -/
structure Failure where
  state : State
  error : Error

private def liftHandshake {α : Type} (result : Except String α) : Except Error α :=
  match result with
  | .ok value => .ok value
  | .error message => .error (.handshakeCodec message)

private def liftRecord {α : Type} (result : Except Record.Error α) : Except Error α :=
  match result with
  | .ok value => .ok value
  | .error error => .error (.recordLayer error)

private def requireReadKeys (state : State) : Except Error Record.TrafficKeys :=
  match state.readKeys? with
  | some keys => pure keys
  | none => throw (.internalState "missing read traffic keys")

private def requireWriteKeys (state : State) : Except Error Record.TrafficKeys :=
  match state.writeKeys? with
  | some keys => pure keys
  | none => throw (.internalState "missing write traffic keys")

private def requireHandshakeSecret (state : State) : Except Error ByteArray :=
  match state.handshakeSecret? with
  | some secret => pure secret
  | none => throw (.internalState "missing handshake secret")

private def requireClientHandshakeTrafficSecret (state : State) : Except Error ByteArray :=
  match state.clientHandshakeTrafficSecret? with
  | some secret => pure secret
  | none => throw (.internalState "missing client handshake traffic secret")

private def requireServerHandshakeTrafficSecret (state : State) : Except Error ByteArray :=
  match state.serverHandshakeTrafficSecret? with
  | some secret => pure secret
  | none => throw (.internalState "missing server handshake traffic secret")

private def requireLeafPublicKey (state : State) :
    Except Error TLS13.X509.SubjectPublicKeyInfo :=
  match state.leafPublicKey? with
  | some publicKey => pure publicKey
  | none => throw (.internalState "missing parsed leaf public key")

private def decodeCertificate (der : ByteArray) :
    Except Error TLS13.X509.Certificate :=
  match TLS13.X509.Certificate.decode der with
  | .ok certificate => pure certificate
  | .error message => throw (.badCertificate message)

private def certificateVerifyScheme? (algorithm : UInt16) :
    Option TLS13.X509.Signature.CertificateVerifyScheme :=
  if algorithm == Handshake.ecdsaSecp256r1Sha256 then
    some .ecdsaSecp256r1Sha256
  else if algorithm == Handshake.ecdsaSecp384r1Sha384 then
    some .ecdsaSecp384r1Sha384
  else if algorithm == Handshake.ecdsaSecp521r1Sha512 then
    some .ecdsaSecp521r1Sha512
  else if algorithm == Handshake.ed25519 then
    some .ed25519
  else if algorithm == Handshake.rsaPssRsaeSha256 then
    some .rsaPssRsaeSha256
  else if algorithm == Handshake.rsaPssRsaeSha384 then
    some .rsaPssRsaeSha384
  else if algorithm == Handshake.rsaPssRsaeSha512 then
    some .rsaPssRsaeSha512
  else if algorithm == Handshake.rsaPssPssSha256 then
    some .rsaPssPssSha256
  else
    none

private theorem liftHandshake_ok {α : Type} {result : Except String α}
    {value : α} (h : liftHandshake result = .ok value) : result = .ok value := by
  unfold liftHandshake at h
  cases result with
  | error e => simp at h
  | ok b => simpa [Except.mapError] using h

/-- Return one complete framed handshake message without treating an
incomplete prefix as a codec error. The reassembly itself, and its laws, live
in `Tls.Handshake`; this only adapts the error type. -/
private def takeHandshake? (buffered : ByteArray) :
    Except Error (Option (Handshake.Message × ByteArray)) :=
  liftHandshake (Handshake.takeMessage? buffered)

/-- A successful `takeHandshake?` consumes the four-byte message header plus
the body, strictly shrinking the buffer. -/
private theorem takeHandshake?_size {buffered rest : ByteArray}
    {message : Handshake.Message}
    (h : takeHandshake? buffered = .ok (some (message, rest))) :
    rest.size < buffered.size :=
  Handshake.takeMessage?_size (liftHandshake_ok h)

/-- A successful `takeHandshake?` conserves bytes: the decoded message's
retained exact encoding followed by the returned remainder is the input
buffer — the handshake-layer mirror of the record-framing conservation law
(`Tls.Record.Laws.decodeStep_conservation`). -/
private theorem takeHandshake?_conservation {buffered rest : ByteArray}
    {message : Handshake.Message}
    (h : takeHandshake? buffered = .ok (some (message, rest))) :
    message.encoded ++ rest = buffered :=
  Handshake.takeMessage?_conservation (liftHandshake_ok h)

def constantTimeEq (left right : ByteArray) : Bool :=
  HaclStar.ConstantTime.bytesEqual left right

def finishedVerifyData (trafficSecret transcriptHash : ByteArray)
    (hash : TLS13.KeySchedule.Hash := .sha256) : ByteArray :=
  let finishedKey := TLS13.KeySchedule.expandLabelFor hash trafficSecret "finished"
    ByteArray.empty hash.length
  hash.hmac finishedKey transcriptHash

private def emptyTranscriptHash (hash : TLS13.KeySchedule.Hash) : ByteArray :=
  hash.digest ByteArray.empty

private def checkIdentity (config : Config) : Except Error Unit := do
  if let some identity := config.identity then
    unless identity.purpose == .clientAuth do
      throw (.badCertificate "client identity has the wrong certificate purpose")
    unless config.peerAuth.isSome do
      throw (.badCertificate "client identity requires pre-disclosure server verification")

private def largerPublicKey (curve : HaclStar.ECDSA.Curve) (group : Handshake.NamedGroup)
    (privateKey : Option ByteArray) : Except Error (Option ByteArray) := do
  match privateKey with
  | none => pure none
  | some scalar =>
    let some publicKey := HaclStar.ECDSA.publicKey curve scalar
      | throw (.invalidPrivateKey group)
    pure (some publicKey)

private def hybridKeygen (seed : Option ByteArray) : Except Error (Option HaclStar.MLKEM768.KeyPair) := do
  match seed with
  | none => pure none
  | some entropy =>
    let some keys := HaclStar.MLKEM768.keygen entropy | throw (.invalidPrivateKey .x25519mlkem768)
    pure (some keys)

/-- Create ClientHello and initial state from fresh caller-provided entropy.
Credentials require an explicit server-verification policy. -/
def start (config : Config) : Except Error Output := do
  checkIdentity config
  unless config.clientRandom.size == 32 do
    throw (.invalidEntropy "ClientHello random" 32 config.clientRandom.size)
  unless config.x25519Private.size == 32 do
    throw (.invalidEntropy "X25519 private key" 32 config.x25519Private.size)
  if let some privateKey := config.p256Private then
    unless privateKey.size == 32 do
      throw (.invalidEntropy "P-256 private key" 32 privateKey.size)
  if config.legacySessionId.size > 32 then
    throw (.invalidEntropy "legacy session id (maximum)" 32 config.legacySessionId.size)

  let publicKey := HaclStar.X25519.base config.x25519Private
  unless publicKey.size == 32 do
    throw (.internalState s!"X25519 returned a {publicKey.size}-byte public key")
  let p256PublicKey ← match config.p256Private with
    | none => pure none
    | some privateKey =>
      let some publicKey := HaclStar.P256.publicKey privateKey
        | throw (.invalidPrivateKey .secp256r1)
      unless publicKey.size == 65 && publicKey.get! 0 == 4 do
        throw (.internalState "P-256 returned a malformed public key")
      pure (some publicKey)
  let p384PublicKey ← largerPublicKey .p384 .secp384r1 config.p384Private
  let p521PublicKey ← largerPublicKey .p521 .secp521r1 config.p521Private
  let mlkemKeys ← hybridKeygen config.mlkemSeed
  let helloConfig : Handshake.ClientHelloConfig := {
    random := config.clientRandom
    x25519PublicKey := publicKey
    p256PublicKey
    p384PublicKey
    p521PublicKey
    hybridPublicKey := mlkemKeys.map (Hybrid.clientShare .native config.x25519Private)
    serverName := config.serverName
    legacySessionId := config.legacySessionId
    alpnProtocols := config.alpnProtocols
    cipherSuites := config.cipherSuites
  }
  let hello ← liftHandshake <| Handshake.encodeClientHello
    (helloConfig.withhold config.deferredGroups.toList none)
  let wireBytes ← liftRecord <| Record.encodePlaintext .handshake hello.encoded
  let state : State := {
    phase := .waitingServerHello
    transcript := hello.encoded
    x25519Private := config.x25519Private
    p256Private := config.p256Private
    p384Private := config.p384Private
    p521Private := config.p521Private
    mlkemKeys
    legacySessionId := config.legacySessionId
    offeredCipherSuites := config.cipherSuites.map CipherSuite.code
    offeredKeyShareGroups := Array.filter (!config.deferredGroups.contains ·) <|
      (if mlkemKeys.isSome then #[.x25519mlkem768] else #[]) ++
      (if config.p256Private.isSome then
        #[.x25519, .secp256r1]
      else
        #[.x25519]) ++
      (if config.p384Private.isSome then #[.secp384r1] else #[]) ++
      (if config.p521Private.isSome then #[.secp521r1] else #[])
    helloConfig
    offeredAlpnProtocols := config.alpnProtocols
    identity := config.identity
    peerAuth := config.peerAuth
  }
  pure { state, wireBytes }

/-- The ServerHello checks that touch no key state: the session-id echo, and the
requirement that the selected cipher suite and key-share group are ones this
connection's ClientHello actually offered. Factored out of `acceptServerHello`
so that function stays a short chain of binds the engine laws can walk. -/
private def checkServerHello (state : State) (hello : Handshake.ServerHello) :
    Except Error Unit := do
  unless hello.legacySessionIdEcho == state.legacySessionId do
    throw (.illegalParameter
      "ServerHello legacy_session_id_echo does not match ClientHello")
  unless state.offeredCipherSuites.contains hello.cipherSuite do
    throw (.illegalParameter
      s!"server selected cipher suite {hello.cipherSuite} that the client did not offer")
  unless state.offeredKeyShareGroups.contains hello.selectedGroup do
    throw (.illegalParameter
      s!"server selected key-share group {hello.selectedGroup.toUInt16} \
        that the client did not offer")

def keyExchange (state : State) (hello : Handshake.ServerHello) : Except Error ByteArray := do
  match hello.selectedGroup with
    | .x25519 =>
      let some sharedSecret :=
          HaclStar.X25519.ecdh state.x25519Private hello.keyExchange
        | throw .keyExchangeFailed
      pure sharedSecret
    | .secp256r1 =>
      let some privateKey := state.p256Private
        | throw (.illegalParameter "server selected P-256 without a client key share")
      let some sharedSecret := HaclStar.P256.ecdh privateKey hello.keyExchange
        | throw .keyExchangeFailed
      pure sharedSecret
    | .secp384r1 =>
      let some privateKey := state.p384Private
        | throw (.illegalParameter "server selected P-384 without a client key share")
      let some sharedSecret := HaclStar.ECDH.ecdh .p384 privateKey hello.keyExchange
        | throw .keyExchangeFailed
      pure sharedSecret
    | .secp521r1 =>
      let some privateKey := state.p521Private
        | throw (.illegalParameter "server selected P-521 without a client key share")
      let some sharedSecret := HaclStar.ECDH.ecdh .p521 privateKey hello.keyExchange
        | throw .keyExchangeFailed
      pure sharedSecret

    | .x25519mlkem768 =>
      let some keys := state.mlkemKeys
        | throw (.illegalParameter "server selected hybrid group without a client key share")
      let some shared := Hybrid.decapsulate .native state.x25519Private keys.privateKey hello.keyExchange
        | throw .keyExchangeFailed
      pure shared

/-- Accept the ServerHello, complete the selected exchange, and derive the
handshake epochs over its exact transcript. -/
def acceptServerHello (state : State) (message : Handshake.Message) :
    Except Error State := do
  unless state.phase == .waitingServerHello do
    throw (.unexpectedHandshake state.phase message.msgType)
  let hello ← liftHandshake (Handshake.parseServerHello message)
  checkServerHello state hello
  let some suite := CipherSuite.ofCode? hello.cipherSuite
    | throw (.illegalParameter "server selected an unsupported TLS 1.3 cipher suite")
  let hash := suite.hash
  let sharedSecret ← keyExchange state hello
  unless sharedSecret.size == hello.selectedGroup.sharedBytes do
    throw (.internalState
      s!"ECDHE returned a {sharedSecret.size}-byte shared secret")

  let earlySecret := TLS13.KeySchedule.earlySecretFor hash
  let handshakeSecret :=
    TLS13.KeySchedule.handshakeSecretFor hash earlySecret sharedSecret (emptyTranscriptHash hash)
  let transcript := state.transcript ++ message.encoded
  let transcriptHash := hash.digest transcript
  let clientTrafficSecret :=
    TLS13.KeySchedule.deriveSecretFor hash handshakeSecret "c hs traffic" transcriptHash
  let serverTrafficSecret :=
    TLS13.KeySchedule.deriveSecretFor hash handshakeSecret "s hs traffic" transcriptHash
  let writeKeys ← liftRecord (Record.deriveTrafficKeys clientTrafficSecret suite)
  let readKeys ← liftRecord (Record.deriveTrafficKeys serverTrafficSecret suite)
  pure {
    state with
    phase := .waitingEncryptedExtensions
    handshakeBuffered := ByteArray.empty
    transcript
    suite
    handshakeSecret? := some handshakeSecret
    clientHandshakeTrafficSecret? := some clientTrafficSecret
    serverHandshakeTrafficSecret? := some serverTrafficSecret
    readKeys? := some readKeys
    writeKeys? := some writeKeys
  }

/-- The checks RFC 8446 §4.1.4 puts on a HelloRetryRequest: it is the first
one, echoes the session id, selects an offered cipher suite and, when it names
a group, one the ClientHello advertised without a share. A retry that would not
change the ClientHello (no group and no cookie) is refused. -/
private def checkHelloRetryRequest (state : State) (hrr : Handshake.ClientRetryRequest) :
    Except Error Unit := do
  if state.helloRetried then
    throw (.unexpectedHandshake .waitingServerHello Handshake.serverHelloType)
  unless hrr.legacySessionIdEcho == state.legacySessionId do
    throw (.illegalParameter
      "HelloRetryRequest legacy_session_id_echo does not match ClientHello")
  unless state.offeredCipherSuites.contains hrr.cipherSuite do
    throw (.illegalParameter
      s!"HelloRetryRequest selected cipher suite {hrr.cipherSuite} that the client did not offer")
  match hrr.selectedGroup with
  | some group =>
    unless (state.helloConfig.share? group).isSome do
      throw (.illegalParameter
        s!"HelloRetryRequest selected group {group.toUInt16} that the client did not offer")
    if state.offeredKeyShareGroups.contains group then
      throw (.illegalParameter
        s!"HelloRetryRequest selected group {group.toUInt16}, which already had a key share")
  | none =>
    if hrr.cookie.isNone then
      throw (.illegalParameter "HelloRetryRequest requests no change to the ClientHello")

/-- The key-share groups of the second ClientHello: the requested one, or the
first ClientHello's for a cookie-only retry. -/
private def retryKeyShareGroups (state : State) (hrr : Handshake.ClientRetryRequest) :
    Array Handshake.NamedGroup :=
  match hrr.selectedGroup with
  | some group => #[group]
  | none => state.offeredKeyShareGroups

private def allGroups : List Handshake.NamedGroup :=
  [.x25519mlkem768, .x25519, .secp256r1, .secp384r1, .secp521r1]

/-- The second ClientHello's inputs: the first one's, with every share but the
retry's key-share groups withheld and the cookie echoed (RFC 8446 §4.1.2). -/
def retryHelloConfig (state : State) (hrr : Handshake.ClientRetryRequest) :
    Handshake.ClientHelloConfig :=
  state.helloConfig.withhold
    (allGroups.filter fun group => !(retryKeyShareGroups state hrr).contains group) hrr.cookie

/-- Accept a HelloRetryRequest and answer with the second ClientHello. The
transcript becomes `message_hash(ClientHello1) ‖ HelloRetryRequest ‖
ClientHello2` (RFC 8446 §4.4.1), hashed with the retry's cipher suite, and the
ServerHello that follows must select that suite and, when the retry named one,
its group: `checkServerHello` enforces both through the narrowed offer. -/
def acceptHelloRetryRequest (state : State) (message : Handshake.Message) :
    Except Error (State × ByteArray) := do
  unless state.phase == .waitingServerHello do
    throw (.unexpectedHandshake state.phase message.msgType)
  let hrr ← liftHandshake (Handshake.parseClientRetryRequest message)
  checkHelloRetryRequest state hrr
  let some suite := CipherSuite.ofCode? hrr.cipherSuite
    | throw (.illegalParameter "HelloRetryRequest selected an unsupported TLS 1.3 cipher suite")
  let retry ← liftHandshake (Handshake.encodeClientHello (retryHelloConfig state hrr))
  let messageHash ← liftHandshake
    (Handshake.frame Handshake.messageHashType (suite.hash.digest state.transcript))
  let wireBytes ← liftRecord (Record.encodePlaintext .handshake retry.encoded)
  pure ({ state with
    handshakeBuffered := ByteArray.empty
    transcript := messageHash.encoded ++ message.encoded ++ retry.encoded
    offeredCipherSuites := #[hrr.cipherSuite]
    offeredKeyShareGroups := retryKeyShareGroups state hrr
    helloRetried := true }, wireBytes)

private def feedPlaintextHandshake (state : State) (fragment : ByteArray) :
    Except Error (State × ByteArray) := do
  if fragment.isEmpty then
    throw (.unexpectedRecord state.phase .handshake)
  let buffered := state.handshakeBuffered ++ fragment
  let some (message, rest) ← takeHandshake? buffered
    | pure ({ state with handshakeBuffered := buffered }, ByteArray.empty)
  unless rest.isEmpty do
    throw (.unexpectedHandshake .waitingServerHello (rest.get! 0))
  if Handshake.isHelloRetryRequest message then
    acceptHelloRetryRequest { state with handshakeBuffered := ByteArray.empty } message
  else
    let next ← acceptServerHello { state with handshakeBuffered := ByteArray.empty } message
    pure (next, ByteArray.empty)

private def appendTranscript (state : State) (message : Handshake.Message) : State :=
  { state with transcript := state.transcript ++ message.encoded }

/-- Client authentication is signed only after the server Finished verifies.
The returned bytes are part of the client Finished transcript, never the
application-secret transcript (which ends at the server Finished). -/
private def clientAuthentication (state : State) (transcript : ByteArray) :
    Except Error ByteArray := do
  if !state.certificateRequested then
    return ByteArray.empty
  let identity := if state.clientSignaturePermitted then state.identity else none
  let certificate ← liftHandshake (Handshake.encodeClientCertificate
    (identity.map (·.certificateChain) |>.getD #[]))
  match identity with
  | none => pure certificate.encoded
  | some identity =>
    let content ← liftHandshake (TLS13.X509.Signature.clientCertificateVerifyContent
      (state.suite.hash.digest (transcript ++ certificate.encoded)) state.suite.hash)
    let signature := HaclStar.Signature.ed25519Sign identity.signingKey content
    let verify ← liftHandshake (Handshake.encodeCertificateVerify Handshake.ed25519 signature)
    pure (certificate.encoded ++ verify.encoded)

private def verifyServerIdentity (state : State) : Except Error Unit := do
  if let some policy := state.peerAuth then
    let some leaf := state.peerCertificates[0]?
      | throw (.badCertificate "missing peer certificate")
    let verified ← match TLS13.X509.Chain.validate policy.now leaf
        (state.peerCertificates.extract 1 state.peerCertificates.size) policy.trustStore
        10 128 .serverAuth policy.requireExplicitPurpose with
      | .ok verified => pure verified
      | .error _ => throw (.badCertificate "server trust or purpose verification failed")
    match TLS13.X509.Hostname.verifyHostname policy.hostname verified.leaf with
    | .ok () => pure ()
    | .error _ => throw (.badCertificate "server hostname verification failed")

private def sealClientFlight (keys : Record.TrafficKeys) (flight : ByteArray)
    (offset : Nat := 0) (wire : ByteArray := ByteArray.empty) :
    Except Error (Record.TrafficKeys × ByteArray) :=
  if flight.size ≤ offset then .ok (keys, wire)
  else
    let stop := min flight.size (offset + 16384)
    match liftRecord (Record.«seal» keys .handshake (flight.extract offset stop)) with
    | .error e => .error e
    | .ok (keys, bytes) => sealClientFlight keys flight stop (wire ++ bytes)
  termination_by flight.size - offset
  decreasing_by omega

def completeServerHandshake (state : State) (message : Handshake.Message) :
    Except Error (State × ByteArray) := do
  let hash := state.suite.hash
  let finished ← liftHandshake (Handshake.parseFinished message hash)
  let serverTrafficSecret ← requireServerHandshakeTrafficSecret state
  let expected := finishedVerifyData serverTrafficSecret (hash.digest state.transcript) hash
  unless constantTimeEq expected finished.verifyData do
    throw .finishedMismatch

  let transcriptThroughServerFinished := state.transcript ++ message.encoded
  let transcriptHash := hash.digest transcriptThroughServerFinished
  let handshakeSecret ← requireHandshakeSecret state
  let masterSecret := TLS13.KeySchedule.masterSecretFor hash handshakeSecret (emptyTranscriptHash hash)
  let clientApplicationSecret :=
    TLS13.KeySchedule.deriveSecretFor hash masterSecret "c ap traffic" transcriptHash
  let serverApplicationSecret :=
    TLS13.KeySchedule.deriveSecretFor hash masterSecret "s ap traffic" transcriptHash
  let exporterMasterSecret :=
    TLS13.KeySchedule.deriveSecretFor hash masterSecret "exp master" transcriptHash
  let clientApplicationKeys ← liftRecord (Record.deriveTrafficKeys clientApplicationSecret state.suite)
  let serverApplicationKeys ← liftRecord (Record.deriveTrafficKeys serverApplicationSecret state.suite)

  let clientHandshakeSecret ← requireClientHandshakeTrafficSecret state
  verifyServerIdentity state
  let authentication ← clientAuthentication state transcriptThroughServerFinished
  let clientVerifyData := finishedVerifyData clientHandshakeSecret
    (hash.digest (transcriptThroughServerFinished ++ authentication)) hash
  let clientFinished ← liftHandshake (Handshake.encodeFinished clientVerifyData hash)
  let handshakeWriteKeys ← requireWriteKeys state
  let (_, finishedWireBytes) ← sealClientFlight handshakeWriteKeys
    (authentication ++ clientFinished.encoded)
  -- A nonempty legacy session id opts into RFC 8446 appendix D.4's
  -- middlebox-compatibility mode.  The dummy CCS is deliberately plaintext
  -- and immediately precedes the client's encrypted second flight.
  let compatibilityWireBytes ←
    if state.legacySessionId.isEmpty then
      pure ByteArray.empty
    else
      liftRecord (Record.encodePlaintext .changeCipherSpec (ByteArray.empty.push 1))
  let wireBytes := compatibilityWireBytes ++ finishedWireBytes
  pure ({
    state with
    phase := .connected
    handshakeBuffered := ByteArray.empty
    -- The application traffic secrets are now independent of these handshake
    -- inputs. Do not retain obsolete private scalars, handshake traffic
    -- secrets, or a potentially large certificate transcript for the life of
    -- the PostgreSQL connection.
    transcript := ByteArray.empty
    x25519Private := ByteArray.empty
    p256Private := none
    p384Private := none
    p521Private := none
    mlkemKeys := none
    legacySessionId := ByteArray.empty
    offeredCipherSuites := #[]
    offeredKeyShareGroups := #[]
    offeredAlpnProtocols := #[]
    handshakeSecret? := none
    clientHandshakeTrafficSecret? := none
    serverHandshakeTrafficSecret? := none
    identity := none
    peerAuth := none
    certificateRequested := false
    clientSignaturePermitted := false
    readKeys? := some serverApplicationKeys
    writeKeys? := some clientApplicationKeys
    exporterMasterSecret? := some exporterMasterSecret
    sendingKeyUpdates := 0
  }, wireBytes)

/-- RFC 8446 §7.5 / RFC 9846 §7.5 exporter: `length` bytes of
`TLS-Exporter(label, context, length)` for an established connection, under the
hash of the negotiated cipher suite. With the default empty `context` this
equals OpenSSL's
`SSL_export_keying_material(ssl, out, length, label, strlen(label), NULL, 0, 0)`.

`label` must be 1..249 printable ASCII bytes (so `"tls13 " ++ label` satisfies
RFC 8446 §7.1 `opaque label<7..255>` and contains no NUL bytes), `context` at
most `2^32 - 1` bytes (the native SHA-2 length bound), and `length` at most
`255 * Hash.length` (HKDF-Expand's RFC 5869 limit). Available while established
(including across `KeyUpdate` and half-close); unavailable once both directions
have closed or after `sealFatalAlert`. Note that exporting does not imply peer
trust when `Config.peerAuth` was `none`. -/
def exportKeyingMaterial (state : State) (label : String) (length : Nat)
    (context : ByteArray := ByteArray.empty) : Except Error ByteArray := do
  unless state.connected do
    throw (.notConnected state.phase)
  if state.closed then
    throw .connectionClosed
  let some exporterMasterSecret := state.exporterMasterSecret?
    | if state.localClosed then
        throw .connectionClosed
      else
        throw (.internalState "established connection has no exporter master secret")
  let hash := state.suite.hash
  unless context.size ≤ UInt32.size - 1 do
    throw (.invalidExporterRequest
      s!"context is {context.size} bytes (maximum {UInt32.size - 1})")
  unless TLS13.KeySchedule.validExporterLabel label do
    throw (.invalidExporterRequest
      s!"label must be 1..{TLS13.KeySchedule.maxExporterLabelBytes} printable ASCII bytes")
  unless length ≤ TLS13.KeySchedule.maxExporterLength hash do
    throw (.invalidExporterRequest
      s!"length {length} exceeds HKDF-Expand's {TLS13.KeySchedule.maxExporterLength hash} bytes")
  match TLS13.KeySchedule.exporterFor hash exporterMasterSecret label
      (emptyTranscriptHash hash) (hash.digest context) length with
  | .ok out => pure out
  | .error message => throw (.internalState message)

/-- Seal a fatal, level-2 TLS alert under the current write traffic keys.
Callers must discard the connection after sending the returned bytes; the
retained exporter master secret is cleared immediately. -/
def sealFatalAlert (state : State) (description : UInt8) :
    Except Error Output := do
  if state.localClosed then
    throw .connectionClosed
  let writeKeys ← requireWriteKeys state
  let fragment := ByteArray.mk #[2, description]
  let (writeKeys, wireBytes) ←
    liftRecord (Record.«seal» writeKeys .alert fragment)
  pure {
    state := {
      state with
      writeKeys? := some writeKeys
      exporterMasterSecret? := none
      localClosed := true
    }
    wireBytes
  }

private def sendKeyUpdateResponse (state : State) : Except Error (State × ByteArray) := do
  if state.sendingKeyUpdates < maxSendingKeyUpdates then
    let message ← liftHandshake <|
      Handshake.encodeKeyUpdate .updateNotRequested
    let writeKeys ← requireWriteKeys state
    let (advancedKeys, wireBytes) ←
      liftRecord (Record.«seal» writeKeys .handshake message.encoded)
    let updatedKeys ← liftRecord advancedKeys.update
    pure ({ state with
      writeKeys? := some updatedKeys
      sendingKeyUpdates := state.sendingKeyUpdates + 1
    }, wireBytes)
  else
    pure (state, ByteArray.empty)

private def parseKeyUpdateForClient (message : Handshake.Message) :
    Except Error Handshake.KeyUpdate :=
  if message.msgType == Handshake.keyUpdateType && message.body.size == 1 then
    match Handshake.KeyUpdateRequest.ofUInt8? (message.body.get! 0) with
    | none => .error (.illegalParameter
        s!"invalid KeyUpdate request value {message.body.get! 0}")
    | some _ => liftHandshake (Handshake.parseKeyUpdate message)
  else
    -- Wrong type or body length is a handshake syntax/decode error. Only a
    -- well-framed one-byte request with an unknown value is illegal_parameter.
    liftHandshake (Handshake.parseKeyUpdate message)

def acceptKeyUpdate (state : State) (message : Handshake.Message) :
    Except Error (State × ByteArray) := do
  let update ← parseKeyUpdateForClient message
  let readKeys ← requireReadKeys state
  let updatedReadKeys ← liftRecord readKeys.update
  let state := { state with readKeys? := some updatedReadKeys }
  match update.request with
  | .updateNotRequested => pure (state, ByteArray.empty)
  | .updateRequested =>
      if state.localClosed then
        -- A crossing request advances the read epoch above, but close_notify
        -- promised that this write direction sends no more.
        pure (state, ByteArray.empty)
      else
        sendKeyUpdateResponse state

/-! Reduction lemmas used to prove that key updates and transcript appends
leave the handshake buffer untouched, which bounds the
`processHandshakeBuffer` recursion. -/

private theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl
private theorem except_bind_error {ε α β : Type} (e : ε)
    (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = Except.error e := rfl
private theorem except_pure {ε α : Type} (a : α) :
    (pure a : Except ε α) = Except.ok a := rfl

private theorem appendTranscript_buffered (state : State)
    (message : Handshake.Message) :
    (appendTranscript state message).handshakeBuffered =
      state.handshakeBuffered := rfl

private theorem sendKeyUpdateResponse_buffered {state next : State}
    {wireBytes : ByteArray}
    (h : sendKeyUpdateResponse state = .ok (next, wireBytes)) :
  next.handshakeBuffered = state.handshakeBuffered := by
  unfold sendKeyUpdateResponse at h
  split at h
  case isFalse =>
    cases h
    rfl
  case isTrue =>
    cases h1 : liftHandshake (Handshake.encodeKeyUpdate .updateNotRequested) with
    | error e => rw [h1, except_bind_error] at h; cases h
    | ok message =>
        rw [h1, except_bind_ok] at h
        cases h2 : requireWriteKeys state with
        | error e => rw [h2, except_bind_error] at h; cases h
        | ok writeKeys =>
            rw [h2, except_bind_ok] at h
            cases h3 : liftRecord
                (Record.«seal» writeKeys .handshake message.encoded) with
            | error e => rw [h3, except_bind_error] at h; cases h
            | ok sealed =>
                obtain ⟨advancedKeys, sealedBytes⟩ := sealed
                rw [h3, except_bind_ok] at h
                cases h4 : liftRecord advancedKeys.update with
                | error e =>
                    simp only [h4, except_bind_error] at h
                    cases h
                | ok updatedKeys =>
                    simp only [h4, except_bind_ok, except_pure,
                      Except.ok.injEq, Prod.mk.injEq] at h
                    rw [← h.1]

private theorem acceptKeyUpdate_buffered {state next : State}
    {message : Handshake.Message} {wireBytes : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wireBytes)) :
  next.handshakeBuffered = state.handshakeBuffered := by
  unfold acceptKeyUpdate at h
  cases h1 : parseKeyUpdateForClient message with
  | error e => rw [h1, except_bind_error] at h; cases h
  | ok update =>
      rw [h1, except_bind_ok] at h
      cases h2 : requireReadKeys state with
      | error e => rw [h2, except_bind_error] at h; cases h
      | ok readKeys =>
          rw [h2, except_bind_ok] at h
          cases h3 : liftRecord readKeys.update with
          | error e => rw [h3, except_bind_error] at h; cases h
          | ok updatedReadKeys =>
              rw [h3, except_bind_ok] at h
              cases hreq : update.request with
              | updateNotRequested =>
                  simp only [hreq, except_pure, Except.ok.injEq,
                    Prod.mk.injEq] at h
                  rw [← h.1]
              | updateRequested =>
                  simp only [hreq] at h
                  split at h
                  · cases h
                    rfl
                  · rw [sendKeyUpdateResponse_buffered h]

/-- Consume every complete handshake message the buffer holds, in phase order:
EncryptedExtensions, Certificate, CertificateVerify, then the server Finished
that establishes the connection. Public (but not `@[expose]`d) so
`Tls.Client.Laws` can state its key-schedule law as a public theorem. -/
def processHandshakeBuffer (state : State) :
    Except Error (State × ByteArray) :=
  match htake : takeHandshake? state.handshakeBuffered with
  | .error e => .error e
  | .ok none => .ok (state, ByteArray.empty)
  | .ok (some (message, rest)) =>
    have hrest : rest.size < state.handshakeBuffered.size :=
      takeHandshake?_size htake
    let state' := { state with handshakeBuffered := rest }
    match state'.phase with
    | .waitingServerHello =>
        .error (.unexpectedHandshake state'.phase message.msgType)
    | .waitingEncryptedExtensions => do
        unless message.msgType == Handshake.encryptedExtensionsType do
          throw (.unexpectedHandshake state'.phase message.msgType)
        let encryptedExtensions ← liftHandshake (Handshake.parseEncryptedExtensions message)
        let alpnSelected ← liftHandshake (Handshake.selectedAlpnProtocol encryptedExtensions)
        if let some protocol := alpnSelected then
          unless state'.offeredAlpnProtocols.contains protocol do
            throw (.illegalParameter
              s!"server selected ALPN protocol {protocol} that the client did not offer")
        processHandshakeBuffer (appendTranscript
          { state' with phase := .waitingCertificate, alpnSelected } message)
    | .waitingCertificate => do
        if message.msgType == Handshake.certificateRequestType then
          if state'.certificateRequested then
            throw (.unexpectedHandshake state'.phase message.msgType)
          let request ← liftHandshake (Handshake.parseCertificateRequest message)
          processHandshakeBuffer (appendTranscript { state' with
            phase := .waitingCertificate
            certificateRequested := true
            clientSignaturePermitted := request.signatureAlgorithms.contains Handshake.ed25519
          } message)
        else
          unless message.msgType == Handshake.certificateType do
            throw (.unexpectedHandshake state'.phase message.msgType)
          let certificate ← liftHandshake (Handshake.parseCertificate message)
          let parsedCertificates ← certificate.entries.mapM fun entry =>
            decodeCertificate entry.der
          let parsedLeaf := parsedCertificates[0]!
          processHandshakeBuffer (appendTranscript {
            state' with
            phase := .waitingCertificateVerify
            leafCertificate? := some certificate.leafDer
            peerCertificates := parsedCertificates
            leafPublicKey? := some parsedLeaf.tbsCertificate.subjectPublicKeyInfo
          } message)
    | .waitingCertificateVerify => do
        unless message.msgType == Handshake.certificateVerifyType do
          throw (.unexpectedHandshake state'.phase message.msgType)
        let certificateVerify ←
          liftHandshake (Handshake.parseCertificateVerify message)
        let some scheme := certificateVerifyScheme? certificateVerify.algorithm
          | throw (.certificateVerifySchemeMismatch certificateVerify.algorithm)
        let publicKey ← requireLeafPublicKey state'
        unless TLS13.X509.Signature.certificateVerifySchemeCompatible
            scheme publicKey do
          throw (.certificateVerifySchemeMismatch certificateVerify.algorithm)
        let transcriptHash := state'.suite.hash.digest state'.transcript
        unless TLS13.X509.Signature.verifyServerCertificateVerify
            scheme publicKey transcriptHash certificateVerify.signature state'.suite.hash do
          throw .certificateVerifyFailed
        processHandshakeBuffer (appendTranscript {
          state' with
          phase := .waitingServerFinished
          leafPublicKey? := none
        } message)
    | .waitingServerFinished => do
        unless message.msgType == Handshake.finishedType do
          throw (.unexpectedHandshake state'.phase message.msgType)
        unless rest.isEmpty do
          throw .trailingHandshakeAfterFinished
        completeServerHandshake state' message
    | .connected =>
        if message.msgType == Handshake.newSessionTicketType then
          -- This profile does not implement resumption. RFC 9846 §4.7.1
          -- requires such a client to silently ignore NewSessionTicket.
          processHandshakeBuffer state'
        else if message.msgType == Handshake.keyUpdateType then do
          unless rest.isEmpty do
            -- A KeyUpdate changes the record-protection epoch, so it must end
            -- the protected record in which it appears (RFC 9846 §5.1).
            throw .interleavedHandshake
          match hacc : acceptKeyUpdate state' message with
          | .error e => .error e
          | .ok (stateK, wireBytes) =>
            have hbuf : stateK.handshakeBuffered.size <
                state.handshakeBuffered.size := by
              rw [acceptKeyUpdate_buffered hacc]
              exact hrest
            match processHandshakeBuffer stateK with
            | .error e => .error e
            | .ok (stateF, moreWireBytes) =>
                .ok (stateF, wireBytes ++ moreWireBytes)
        else
          .error (.unexpectedHandshake state'.phase message.msgType)
  termination_by state.handshakeBuffered.size
  decreasing_by
    all_goals first
      | exact hbuf
      | exact hrest
      | (simp only [appendTranscript_buffered]
         exact hrest)

private def validCompatibilityChangeCipherSpec (fragment : ByteArray) : Bool :=
  fragment.size == 1 && fragment.get! 0 == 1

private def emitCloseNotify (state : State) : Except Error (State × ByteArray) := do
  if state.localClosed then
    pure (state, ByteArray.empty)
  else
    let writeKeys ← requireWriteKeys state
    let alert := (ByteArray.empty.push 1).push 0
    let (writeKeys, wireBytes) ← liftRecord (Record.«seal» writeKeys .alert alert)
    pure ({
      state with
      writeKeys? := some writeKeys
      exporterMasterSecret? := if state.peerClosed then none else state.exporterMasterSecret?
      localClosed := true
    }, wireBytes)

private def processAlert (state : State) (fragment : ByteArray) (duringHandshake : Bool) :
    Except Error (State × ByteArray) := do
  unless fragment.size == 2 do
    throw (.invalidAlertLength fragment.size)
  let level := fragment.get! 0
  let description := fragment.get! 1
  if description == 0 then
    if duringHandshake then
      throw .peerClosedDuringHandshake
    else
      -- close_notify closes only the peer's write direction; it does not
      -- require an immediate reciprocal close in TLS 1.3. Once both
      -- directions are closed, drop the exporter master secret.
      pure ({
        state with
        exporterMasterSecret? := if state.localClosed then none else state.exporterMasterSecret?
        peerClosed := true
      }, ByteArray.empty)
  else if description == 90 then
    -- user_canceled is informational and must be followed by close_notify.
    pure (state, ByteArray.empty)
  else
    throw (.peerAlert level description)

private def processProtectedRecord (state : State) (record : Record.RawRecord) :
    Except Error (State × ByteArray × ByteArray) := do
  let readKeys ← requireReadKeys state
  let (readKeys, plaintext) ← liftRecord (Record.«open» readKeys record)
  let state := { state with readKeys? := some readKeys }
  if state.phase == .connected then
    if state.peerClosed then
      -- RFC 9846 §6.1: data received after close_notify is ignored.
      pure (state, ByteArray.empty, ByteArray.empty)
    else
      match plaintext.contentType with
      | .applicationData =>
          unless state.handshakeBuffered.isEmpty do
            throw .interleavedHandshake
          pure (state, plaintext.fragment, ByteArray.empty)
      | .handshake =>
          if plaintext.fragment.isEmpty then
            throw (.unexpectedRecord state.phase .handshake)
          let state := {
            state with handshakeBuffered := state.handshakeBuffered ++ plaintext.fragment
          }
          let (state, wireBytes) ← processHandshakeBuffer state
          pure (state, ByteArray.empty, wireBytes)
      | .alert =>
          unless state.handshakeBuffered.isEmpty do
            throw .interleavedHandshake
          let (state, wireBytes) ← processAlert state plaintext.fragment false
          pure (state, ByteArray.empty, wireBytes)
      | .changeCipherSpec =>
          throw (.unexpectedRecord state.phase plaintext.contentType)
  else
    match plaintext.contentType with
    | .handshake =>
        if plaintext.fragment.isEmpty then
          throw (.unexpectedRecord state.phase .handshake)
        let state := {
          state with handshakeBuffered := state.handshakeBuffered ++ plaintext.fragment
        }
        let (state, wireBytes) ← processHandshakeBuffer state
        pure (state, ByteArray.empty, wireBytes)
    | .alert =>
        unless state.handshakeBuffered.isEmpty do
          throw .interleavedHandshake
        let (state, wireBytes) ← processAlert state plaintext.fragment true
        pure (state, ByteArray.empty, wireBytes)
    | contentType =>
        throw (.unexpectedRecord state.phase contentType)

private def processRecord (state : State) (record : Record.RawRecord) :
    Except Error (State × ByteArray × ByteArray) := do
  match state.phase with
  | .waitingServerHello =>
      match record.contentType with
      | .handshake =>
          let (state, wireBytes) ← feedPlaintextHandshake state record.fragment
          pure (state, ByteArray.empty, wireBytes)
      | .changeCipherSpec =>
          unless validCompatibilityChangeCipherSpec record.fragment do
            throw .invalidCompatibilityChangeCipherSpec
          pure (state, ByteArray.empty, ByteArray.empty)
      | .alert =>
          unless state.handshakeBuffered.isEmpty do
            throw .interleavedHandshake
          let (state, wireBytes) ← processAlert state record.fragment true
          pure (state, ByteArray.empty, wireBytes)
      | contentType =>
          throw (.unexpectedRecord state.phase contentType)
  | .waitingEncryptedExtensions
  | .waitingCertificate
  | .waitingCertificateVerify
  | .waitingServerFinished =>
      match record.contentType with
      | .changeCipherSpec =>
          unless validCompatibilityChangeCipherSpec record.fragment do
            throw .invalidCompatibilityChangeCipherSpec
          pure (state, ByteArray.empty, ByteArray.empty)
      | .applicationData => processProtectedRecord state record
      | contentType => throw (.unexpectedRecord state.phase contentType)
  | .connected =>
      match record.contentType with
      | .applicationData => processProtectedRecord state record
      | contentType => throw (.unexpectedRecord state.phase contentType)

/-- Drive `processRecord` over framed records in wire order, accumulating the
decrypted plaintext and the outbound bytes. Written as explicit list recursion
rather than a `for` loop so the engine laws can induct over a whole feed (a
`for` elaborates to `forIn` join points that `split`/`cases` cannot enter). -/
private def processRecords (state : State) (records : List Record.RawRecord)
    (plaintext wireBytes : ByteArray) : Except Failure Output :=
  match records with
  | [] => .ok { state, wireBytes, plaintext }
  | record :: rest =>
    if state.peerClosed then
      .ok { state, wireBytes, plaintext }
    else
      match processRecord state record with
      | .error error => .error { state, error }
      | .ok (next, cleartext, outbound) =>
          processRecords next rest (plaintext ++ cleartext) (wireBytes ++ outbound)

/-- Incrementally consume arbitrary transport bytes, retaining the latest
successfully advanced state on failure for fatal-alert emission. -/
def feedWithFailure (initial : State) (chunk : ByteArray) :
    Except Failure Output :=
  if initial.peerClosed then
    .ok { state := initial }
  else
    match liftRecord (initial.decoder.feed chunk) with
    | .error error => .error { state := initial, error }
    | .ok (decoder, records) =>
        processRecords { initial with decoder } records.toList ByteArray.empty
          ByteArray.empty

/--
Incrementally consume arbitrary transport bytes. The returned plaintext is
the concatenation of application-data records in wire order; `wireBytes`
contains any generated client Finished or reciprocal KeyUpdate. Receiving
`close_notify` only closes the peer's write direction; call `closeNotify`
explicitly when the local write direction should close. Use `feedWithFailure`
when the caller can emit protocol-fatal alerts.
-/
def feed (state : State) (chunk : ByteArray) : Except Error Output :=
  match feedWithFailure state chunk with
  | .ok output => pure output
  | .error failure => throw failure.error

private def concatByteArrays (parts : Array ByteArray) : ByteArray := Id.run do
  let total := parts.foldl (fun size part => size + part.size) 0
  let mut out := ByteArray.mk (Array.replicate total 0)
  let mut offset := 0
  for part in parts do
    out := part.copySlice 0 out offset part.size
    offset := offset + part.size
  return out

private def sealChunks (keys : Record.TrafficKeys) (plaintext : ByteArray)
    (offset : Nat) (records : Array ByteArray) :
    Except Error (Record.TrafficKeys × Array ByteArray) :=
  if plaintext.size ≤ offset then
    .ok (keys, records)
  else
    let stop := min plaintext.size (offset + Record.maxPlaintextLength)
    let chunk := plaintext.extract offset stop
    match liftRecord (Record.«seal» keys .applicationData chunk) with
    | .error e => .error e
    | .ok (keys, wire) => sealChunks keys plaintext stop (records.push wire)
  termination_by plaintext.size - offset
  decreasing_by
    have : 0 < Record.maxPlaintextLength := by decide
    omega

/-- Protect application bytes, splitting them at TLS's 2^14-byte limit. -/
def sealApplication (state : State) (plaintext : ByteArray) : Except Error Output := do
  unless state.phase == .connected do
    throw (.notConnected state.phase)
  if state.localClosed then
    throw .connectionClosed
  if plaintext.isEmpty then
    pure { state }
  else
    let writeKeys ← requireWriteKeys state
    let (writeKeys, records) ← sealChunks writeKeys plaintext 0 #[]
    let wireBytes := concatByteArrays records
    pure { state := { state with writeKeys? := some writeKeys }, wireBytes }

/--
Send `close_notify` under the current application keys.  Repeated calls are a
no-op and return the same state with empty `wireBytes`.
-/
def closeNotify (state : State) : Except Error Output := do
  unless state.phase == .connected do
    throw (.notConnected state.phase)
  let (state, wireBytes) ← emitCloseNotify state
  pure { state, wireBytes }

/-! ## Runs

A connection is driven by a sequence of caller operations. `run` folds them
purely, which gives the state-machine laws in `Tls.Client.Laws` a single object
to quantify over — in particular the nonce non-reuse theorem, which is about
everything one run of the engine protects. -/

/-- One caller-driven step of a client connection. -/
inductive Op where
  /-- Transport bytes arrived. -/
  | feed (chunk : ByteArray)
  /-- Application bytes to protect and send. -/
  | send (plaintext : ByteArray)
  /-- Send `close_notify`. -/
  | close
  /-- Seal a fatal alert; the caller discards the connection afterwards. -/
  | fatalAlert (description : UInt8)
  deriving Inhabited

def step (state : State) (op : Op) : Except Error Output :=
  match op with
  | .feed chunk => feed state chunk
  | .send plaintext => sealApplication state plaintext
  | .close => closeNotify state
  | .fatalAlert description => sealFatalAlert state description

/-- Drive a sequence of operations from `state`, concatenating produced wire
bytes and plaintext in order. -/
def run (state : State) (ops : List Op) : Except Error Output :=
  match ops with
  | [] => .ok { state }
  | op :: rest =>
    match step state op with
    | .error e => .error e
    | .ok out =>
      match run out.state rest with
      | .error e => .error e
      | .ok final =>
        .ok { final with
          wireBytes := out.wireBytes ++ final.wireBytes
          plaintext := out.plaintext ++ final.plaintext }

end Client
end Tls
