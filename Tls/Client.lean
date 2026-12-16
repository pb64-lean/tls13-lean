module

public import HaclStar.ConstantTime
public import HaclStar.Curve25519
public import HaclStar.Hmac
public import HaclStar.P256
public import HaclStar.ECDH
public import Tls.Hybrid
public import HaclStar.Sha256
public import Tls.Handshake
public import Tls.SessionTicket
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

/-- Server identity and trust policy for in-engine certificate verification. -/
structure PeerAuthPolicy where
  trustStore : TLS13.X509.Chain.TrustStore
  now : Int
  hostname : String
  requireExplicitPurpose : Bool := false
  deriving Inhabited

/-- A cached PSK is a credential. Store it with the original verified
certificates and scope it to the same server and authentication policy. -/
structure ResumptionTicket where
  ticket : ByteArray
  psk : ByteArray
  suite : CipherSuite
  ticketAgeAdd : UInt32
  receivedAtNanos : Int
  lifetimeSeconds : UInt32
  peerCertificates : Array TLS13.X509.Certificate := #[]
  deriving Inhabited

/-- Fresh values and policy used to construct a TLS connection. The X25519
and optional NIST-curve scalars must be independently generated for this connection
and must never be reused across connections (RFC 9846 §4.3.8). -/
structure Config where
  clientRandom : ByteArray
  x25519Private : ByteArray
  /-- Advertise standalone X25519. The scalar is also used for hybrid shares. -/
  offerX25519 : Bool := true
  /-- Each configured scalar enables its group in supported_groups. -/
  p256Private : Option ByteArray := none
  p384Private : Option ByteArray := none
  p521Private : Option ByteArray := none
  mlkemSeed : Option ByteArray := none
  legacySessionId : ByteArray := ByteArray.empty
  /-- Optional ASCII DNS hostname for SNI. One trailing root dot is removed.
  This routing name is independent of the authenticated peer identity. -/
  serverName : Option String := none
  /-- ALPN protocols to offer, in preference order (empty omits ALPN). -/
  alpnProtocols : Array String := #[]
  /-- Require a selection in EncryptedExtensions before disclosing client credentials. -/
  requireAlpn : Bool := false
  cipherSuites : Array CipherSuite := CipherSuite.all.toArray
  /-- Send only this ordered subset of the configured groups in the first
  key_share. The default sends all shares. An empty array invites a retry. -/
  initialKeyShareGroups : Option (Array Handshake.NamedGroup) := none
  /-- Optional immutable client credentials; sent only after CertificateRequest.
  Capture an IdentityStore snapshot once before `start` to support rotation. -/
  identity : Option Identity := none
  /-- Per-connection signing inputs, independent of the ECDHE private key.
  ECDSA defaults to RFC 6979. RSA requires salt and blinding. -/
  clientSigningEntropy : Signing.Entropy := {}
  /-- Required with client credentials: verify the server before disclosing a
  client certificate. Also usable without mTLS for in-engine verification. -/
  peerAuth : Option PeerAuthPolicy := none
  requestTickets : Bool := true
  resumptionTicket : Option ResumptionTicket := none
  /-- Ticket clock at ClientHello1. Refresh with `State.withTicketTime` before
  feeding a potential HelloRetryRequest. -/
  nowNanos : Int := 0
  deriving Inhabited

/-- Strict server-handshake ordering; CertificateRequest is consumed at the
start of waitingCertificate without introducing an additional record epoch. -/
inductive Phase where
  | waitingServerHello
  | waitingRetryServerHello
  | waitingEncryptedExtensions
  | waitingCertificate
  | waitingCertificateVerify
  | waitingServerFinished
  | connected
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Phase

def render : Phase → String
  | .waitingServerHello => "ServerHello"
  | .waitingRetryServerHello => "ServerHello (after HelloRetryRequest)"
  | .waitingEncryptedExtensions => "EncryptedExtensions"
  | .waitingCertificate => "Certificate"
  | .waitingCertificateVerify => "CertificateVerify"
  | .waitingServerFinished => "Finished"
  | .connected => "post-handshake message"

/-- Neither plaintext ServerHello phase has installed traffic keys. -/
@[expose] def awaitingHello : Phase → Bool
  | .waitingServerHello | .waitingRetryServerHello => true
  | _ => false

end Phase

/-- Protocol and handshake errors are fatal: the caller must discard the state
supplied to the operation that returned the error (after optionally sealing a
fatal alert from `Failure.state`). A locally rejected duplicate request for a
peer KeyUpdate leaves the connection usable. Local read-only exporter query errors from
`exportKeyingMaterial` (`invalidExporterRequest`, `notConnected`,
`connectionClosed`) do not mutate or invalidate an open connection. -/
inductive Error where
  | unexpectedEOF
  | handshakeTooLarge (actual limit : Nat)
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
  | peerChainVerification (failure : TLS13.X509.Chain.Failure)
  | peerHostnameVerification (failure : TLS13.X509.Hostname.Failure)
  | protocolVersion (message : String)
  | illegalParameter (message : String)
  | noApplicationProtocol
  | missingRequiredExtension (extType : UInt16)
  | unsupportedExtension (extType : UInt16)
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
  | .unexpectedEOF => "TLS unexpectedEOF before close_notify"
  | .handshakeTooLarge actual limit => s!"TLS handshake body exceeds {limit} bytes (got {actual})"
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
  | .peerChainVerification failure =>
      s!"TLS bad_certificate: server trust verification failed: {failure}"
  | .peerHostnameVerification failure =>
      s!"TLS bad_certificate: server hostname verification failed: {failure}"
  | .protocolVersion message => s!"TLS protocol_version: {message}"
  | .illegalParameter message => s!"TLS illegal_parameter: {message}"
  | .noApplicationProtocol =>
      "TLS no_application_protocol: server did not negotiate a required ALPN protocol"
  | .missingRequiredExtension extType => s!"TLS missing_extension: {extType}"
  | .unsupportedExtension extType => s!"TLS unsupported_extension: {extType}"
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

/-- Fatal alert for a locally detected protocol failure. Send any committed
records in `Failure.wireBytes` before the alert sealed from `Failure.state`. -/
def fatalAlertDescription? : Error → Option UInt8
  | .recordLayer error => some error.fatalAlertDescription
  | .invalidCompatibilityChangeCipherSpec => some 10
  | .invalidAlertLevel _ => some 47
  | .badCertificate _ | .peerChainVerification _ | .peerHostnameVerification _ => some 42
  | .protocolVersion _ => some 70
  | .illegalParameter _ => some 47
  | .noApplicationProtocol => some 120
  | .missingRequiredExtension _ => some 109
  | .unsupportedExtension _ => some 110
  | .certificateVerifySchemeMismatch _ => some 47
  | .certificateVerifyFailed => some 51
  | .finishedMismatch => some 51
  | .handshakeCodec _ | .handshakeTooLarge .. => some 50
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

def maxConsecutiveKeyUpdates : Nat := 16
def maxCompatibilityCCS : Nat := Record.maxHandshakeControlRecords
def maxUserCanceledAlerts : Nat := 4
def maxConsecutiveEmptyRecords : Nat := 32

/--
Pure connection state. Traffic keys and ephemeral private values are kept
inside the state but the structure intentionally has no `Repr` instance, so
ordinary debugging cannot accidentally print them.
-/
structure State where
  phase : Phase
  decoder : Record.Decoder := {}
  handshakeBuffer : Handshake.Buffer := {}
  transcript : ByteArray := ByteArray.empty
  x25519Private : ByteArray
  p256Private : Option ByteArray := none
  p384Private : Option ByteArray := none
  p521Private : Option ByteArray := none
  mlkemKeys : Option HaclStar.MLKEM768.KeyPair := none
  legacySessionId : ByteArray
  /-- Preserve the original public keys and offer for byte-exact retry.
  No private scalars or key-generation seeds are duplicated here. -/
  initialHello? : Option Handshake.ClientHelloConfig := none
  hrrCipherSuite? : Option CipherSuite := none
  hrrSelectedGroup? : Option Handshake.NamedGroup := none
  /-- Exact cipher suites advertised by this connection's ClientHello. The
  ServerHello selection is checked against this list rather than against a
  hard-coded singleton, so adding suites does not weaken negotiation checks. -/
  offeredCipherSuites : Array UInt16 := #[]
  /-- Set only after validating the ServerHello selection against the offer. -/
  suite : CipherSuite := .chacha20Poly1305Sha256
  /-- Key-share groups actually sent in this connection's ClientHello. -/
  offeredKeyShareGroups : Array Handshake.NamedGroup := #[]
  /-- ALPN protocol IDs advertised by this connection's ClientHello. -/
  offeredAlpnProtocols : Array String := #[]
  requireAlpn : Bool := false
  identity : Option Identity := none
  clientSigningEntropy : Signing.Entropy := {}
  peerAuth : Option PeerAuthPolicy := none
  certificateRequested : Bool := false
  clientSignatureAlgorithms : Array UInt16 := #[]
  handshakeSecret? : Option ByteArray := none
  clientHandshakeTrafficSecret? : Option ByteArray := none
  serverHandshakeTrafficSecret? : Option ByteArray := none
  readKeys? : Option Record.TrafficKeys := none
  writeKeys? : Option Record.TrafficKeys := none
  /-- RFC 8446 §7.1 `exporter_master_secret`, installed when the connection is
  established and kept for `exportKeyingMaterial`. -/
  exporterMasterSecret? : Option ByteArray := none
  resumptionMasterSecret? : Option ByteArray := none
  receivedTickets : Array Handshake.NewSessionTicket := #[]
  offeredTicket? : Option ResumptionTicket := none
  nowNanos : Int := 0
  resumed : Bool := false
  /-- Number of application write-key generations installed by KeyUpdate.
  The initial application traffic secret is generation zero. -/
  sendingKeyUpdates : Nat := 0
  /-- Sending another update_requested requires an intervening peer KeyUpdate. -/
  peerKeyUpdatePending : Bool := false
  leafCertificate? : Option ByteArray := none
  /-- The peer's Certificate-list entries, strict-parsed once from the exact
  handshake bytes and retained in wire order (leaf first). Post-handshake
  verification policy consumes these values without decoding DER again. -/
  peerCertificates : Array TLS13.X509.Certificate := #[]
  /-- The path selected by the configured trust and hostname checks. Available
  only after authenticating the server Finished. -/
  verifiedPeerChain? : Option TLS13.X509.Chain.VerifiedChain := none
  leafPublicKey? : Option TLS13.X509.SubjectPublicKeyInfo := none
  /-- The ALPN protocol the server selected, once EncryptedExtensions is seen. -/
  alpnSelected : Option String := none
  localClosed : Bool := false
  peerClosed : Bool := false
  fatalClosed : Bool := false
  consecutiveKeyUpdates : Nat := 0
  compatibilityCCS : Nat := 0
  userCanceledAlerts : Nat := 0
  consecutiveEmptyRecords : Nat := 0
  deriving Inhabited

namespace State

/-- All retained handshake bytes in wire order. The incremental framer reads
only the contiguous front until the next complete message arrives. -/
def handshakeBuffered (state : State) : ByteArray := state.handshakeBuffer.bytes

/-- Supply the receipt time of a server flight before feeding a possible
HelloRetryRequest. The retry binder uses this sample to recheck the ticket
lifetime and recompute obfuscated_ticket_age for ClientHello2. -/
def withTicketTime (state : State) (nowNanos : Int) : State :=
  { state with nowNanos }

def offeredSupportedGroups (state : State) : Array Handshake.NamedGroup :=
  (state.initialHello?.map Handshake.ClientHelloConfig.supportedGroups).getD #[]

def connected (state : State) : Bool :=
  state.phase == .connected

/-- Both TLS write directions have exchanged `close_notify`. -/
def closed (state : State) : Bool :=
  state.localClosed && state.peerClosed

/-- A fatal shutdown has no half-open direction and retains no traffic keys. -/
def terminate (state : State) : State :=
  { state with
    localClosed := true, peerClosed := true, fatalClosed := true
    decoder := {}, handshakeBuffer := {}, transcript := .empty
    readKeys? := none, writeKeys? := none
    exporterMasterSecret? := none, resumptionMasterSecret? := none
    handshakeSecret? := none, clientHandshakeTrafficSecret? := none
    serverHandshakeTrafficSecret? := none, receivedTickets := #[], offeredTicket? := none
    initialHello? := none
    x25519Private := .empty, p256Private := none, p384Private := none, p521Private := none
    mlkemKeys := none, identity := none, clientSigningEntropy := {} }

end State

/-- Bare transport EOF is a truncation unless the peer sent close_notify. -/
def receiveEOF (state : State) : Except Error Unit :=
  if state.peerClosed && !state.fatalClosed then .ok () else .error .unexpectedEOF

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
  /-- Records already committed by earlier steps in this feed, in wire order. -/
  wireBytes : ByteArray := ByteArray.empty

private def liftHandshake {α : Type} (result : Except String α) : Except Error α :=
  match result with
  | .ok value => .ok value
  | .error message => .error (.handshakeCodec message)

private def liftServerHandshake {α : Type} (phase : Phase)
    (result : Except Handshake.ServerHandshakeError α) : Except Error α :=
  result.mapError fun
    | .malformed reason => .handshakeCodec reason
    | .protocolVersion reason => .protocolVersion reason
    | .illegalParameter reason => .illegalParameter reason
    | .missingRequiredExtension extType => .missingRequiredExtension extType
    | .unsupportedExtension extType => .unsupportedExtension extType
    | .unexpectedHandshake actual => .unexpectedHandshake phase actual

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
  match Identity.decodeCertificate der with
  | .ok certificate => pure certificate
  | .error message => throw (.badCertificate message)

private def certificateVerifyScheme? (algorithm : UInt16) :
    Option TLS13.X509.Signature.CertificateVerifyScheme :=
  Signing.schemeOfCode? algorithm

private theorem liftHandshake_ok {α : Type} {result : Except String α}
    {value : α} (h : liftHandshake result = .ok value) : result = .ok value := by
  unfold liftHandshake at h
  cases result with
  | error e => simp at h
  | ok b => simpa [Except.mapError] using h

/-- Apply the phase and body budgets as soon as the four-byte header is
available, including every subsequent header in a coalesced flight. -/
def checkHandshakeMessageBound (phase : Phase) (buffer : ByteArray) : Except Error Unit := do
  if buffer.size < 4 then return ()
  let ty := buffer.get! 0
  let allowed := match phase with
    | .waitingServerHello | .waitingRetryServerHello => ty == Handshake.serverHelloType
    | .waitingEncryptedExtensions => ty == Handshake.encryptedExtensionsType
    | .waitingCertificate => ty == Handshake.certificateType || ty == Handshake.certificateRequestType
    | .waitingCertificateVerify => ty == Handshake.certificateVerifyType
    | .waitingServerFinished => ty == Handshake.finishedType
    | .connected => ty == Handshake.keyUpdateType || ty == Handshake.newSessionTicketType
  unless allowed do throw (.unexpectedHandshake phase ty)
  let limit := if ty == Handshake.certificateType then 1048576
    else if ty == Handshake.keyUpdateType then 1
    else if ty == Handshake.finishedType then 64
    else 65536
  let actual := Handshake.uint24AtOne buffer
  if actual > limit then throw (.handshakeTooLarge actual limit)

private def takeHandshake? (phase : Phase) (buffered : ByteArray) :
    Except Error (Option (Handshake.Message × ByteArray)) := do
  checkHandshakeMessageBound phase buffered
  liftHandshake (Handshake.takeMessage? buffered)

private theorem takeHandshake?_ok {phase : Phase} {buffered : ByteArray}
    {value : Option (Handshake.Message × ByteArray)}
    (h : takeHandshake? phase buffered = .ok value) :
    Handshake.takeMessage? buffered = .ok value := by
  unfold takeHandshake? at h
  cases checked : checkHandshakeMessageBound phase buffered <;> rw [checked] at h
  · cases h
  · exact liftHandshake_ok h

/-- A successful `takeHandshake?` consumes the four-byte message header plus
the body, strictly shrinking the buffer. -/
private theorem takeHandshake?_size {phase : Phase} {buffered rest : ByteArray}
    {message : Handshake.Message}
    (h : takeHandshake? phase buffered = .ok (some (message, rest))) :
    rest.size < buffered.size :=
  Handshake.takeMessage?_size (takeHandshake?_ok h)

/-- A successful `takeHandshake?` conserves bytes: the decoded message's
retained exact encoding followed by the returned remainder is the input
buffer — the handshake-layer mirror of the record-framing conservation law
(`Tls.Record.Laws.decodeStep_conservation`). -/
private theorem takeHandshake?_conservation {phase : Phase} {buffered rest : ByteArray}
    {message : Handshake.Message}
    (h : takeHandshake? phase buffered = .ok (some (message, rest))) :
    message.encoded ++ rest = buffered :=
  Handshake.takeMessage?_conservation (takeHandshake?_ok h)

def constantTimeEq (left right : ByteArray) : Bool :=
  HaclStar.ConstantTime.bytesEqual left right

def finishedVerifyData (trafficSecret transcriptHash : ByteArray)
    (hash : TLS13.KeySchedule.Hash := .sha256) : ByteArray :=
  let finishedKey := TLS13.KeySchedule.expandLabelFor hash trafficSecret "finished"
    ByteArray.empty hash.length
  hash.hmac finishedKey transcriptHash

private def emptyTranscriptHash (hash : TLS13.KeySchedule.Hash) : ByteArray :=
  hash.digest ByteArray.empty

private def checkConfig (config : Config) : Except Error Unit := do
  if config.requireAlpn && config.alpnProtocols.isEmpty then
    throw (.illegalParameter "requireAlpn requires at least one offered ALPN protocol")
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

/-- Include all enclosing lengths in Truncate(ClientHello). The placeholder
binder has exactly the final width, including its uint8 length prefix. -/
private def bindTicket (offer : Handshake.ClientHelloConfig) (ticket : ResumptionTicket)
    (now : Int) (prior : ByteArray) : Option ByteArray := do
  let hash := ticket.suite.hash
  let elapsed := now - ticket.receivedAtNanos
  guard (elapsed >= 0 && elapsed < Int.ofNat ticket.lifetimeSeconds.toNat * 1000000000)
  guard (ticket.lifetimeSeconds <= 604800 && ticket.psk.size == hash.length)
  guard (offer.cipherSuites.any (·.hash == hash))
  let age := ticket.ticketAgeAdd + UInt32.ofNat (elapsed.toNat / 1000000)
  let placeholder ← (Handshake.encodePskIdentity ticket.ticket age
    (TLS13.KeySchedule.zerosFor hash)).toOption
  let hello ← (Handshake.encodeClientHello { offer with pskOffer := .identity placeholder }).toOption
  let truncated := hello.encoded.extract 0 (hello.encoded.size - (hash.length + 3))
  let value := SessionTicket.binder hash ticket.psk (prior ++ truncated)
  guard (value.size == hash.length)
  (Handshake.encodePskIdentity ticket.ticket age value).toOption

/-- Recheck cached credentials because a resumed handshake omits
CertificateVerify. For authenticated connections the cached leaf must cover
both the reference identity and the actual SNI sent on the wire (RFC 9846 §4.7.1). -/
private def Config.ticketMatchesPeer (config : Config) (ticket : ResumptionTicket) : Bool :=
  ticket.peerCertificates.all (·.tbsCertificate.version == .v3) &&
  match ticket.peerCertificates[0]? with
  | none => config.peerAuth.isNone
  | some leaf =>
    (match leaf.tbsCertificate.subjectPublicKeyInfo.key with
    | .ed25519 key => HaclStar.Signature.admissibleEd25519Key key
    | _ => true) &&
    config.peerAuth.all fun policy =>
      (TLS13.X509.Hostname.verifyHostname policy.hostname leaf).isOk &&
        config.serverName.all fun sni =>
          sni == policy.hostname || (TLS13.X509.Hostname.verifyHostname sni leaf).isOk

def Config.initialPsk (config : Config) (offer : Handshake.ClientHelloConfig) :
    Handshake.PskOffer :=
  let eligible := config.resumptionTicket.filter config.ticketMatchesPeer
  match eligible.bind (fun t => bindTicket offer t config.nowNanos .empty) with
  | some data => .identity data
  | none => if config.requestTickets then .modes else .disabled

/-- Recompute the binder over message_hash(CH1) || HRR || Truncate(CH2).
Drop an incompatible identity while preserving the original PSK modes. -/
def retryPsk (state : State) (offer : Handshake.ClientHelloConfig)
    (suite : CipherSuite) (prior : ByteArray) : Handshake.PskOffer :=
  match state.offeredTicket? with
  | none => offer.pskOffer
  | some ticket =>
    if ticket.suite.hash != suite.hash then .modes
    else ((bindTicket offer ticket state.nowNanos prior).map Handshake.PskOffer.identity).getD .modes

/-- Snapshot the received tickets at their receipt time. The nonce is the
server's NewSessionTicket nonce, independent of the ticket AEAD nonce. -/
def exportResumptionTickets (state : State) (nowNanos : Int) : Array ResumptionTicket := Id.run do
  let some master := state.resumptionMasterSecret? | return #[]
  if !state.connected || state.closed then return #[]
  let hash := state.suite.hash
  return state.receivedTickets.filterMap fun msg =>
    if msg.ticketLifetime == 0 then none else some {
      ticket := msg.ticket
      psk := TLS13.KeySchedule.expandLabelFor hash master "resumption" msg.ticketNonce hash.length
      suite := state.suite
      ticketAgeAdd := msg.ticketAgeAdd
      receivedAtNanos := nowNanos
      lifetimeSeconds := msg.ticketLifetime
      peerCertificates := state.peerCertificates }

/-- Create ClientHello and initial state from fresh caller-provided entropy.
Credentials require an explicit server-verification policy. -/
def start (config : Config) : Except Error Output := do
  checkConfig config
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
  let offer : Handshake.ClientHelloConfig := {
    random := config.clientRandom
    x25519PublicKey := publicKey
    offerX25519 := config.offerX25519
    p256PublicKey
    p384PublicKey
    p521PublicKey
    hybridPublicKey := mlkemKeys.map (Hybrid.clientShare .native config.x25519Private)
    serverName := config.serverName
    legacySessionId := config.legacySessionId
    alpnProtocols := config.alpnProtocols
    cipherSuites := config.cipherSuites
    offeredKeyShareGroups := config.initialKeyShareGroups
  }
  let offer := { offer with pskOffer := config.initialPsk offer }
  let hello ← liftHandshake (Handshake.encodeClientHello offer)
  let wireBytes ← liftRecord <| Record.encodeInitialClientHello hello.encoded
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
    initialHello? := some offer
    offeredTicket? := match offer.pskOffer with
      | .identity _ => config.resumptionTicket
      | _ => none
    nowNanos := config.nowNanos
    offeredKeyShareGroups := config.initialKeyShareGroups.getD offer.supportedGroups
    offeredAlpnProtocols := config.alpnProtocols
    requireAlpn := config.requireAlpn
    identity := config.identity
    clientSigningEntropy := config.clientSigningEntropy
    peerAuth := config.peerAuth
  }
  pure { state, wireBytes }

/-- Start with server verification enabled. Use the verified DNS name as SNI
unless the caller supplied a name. IP literals are verified without implicit SNI. -/
def startAuthenticated (config : Config) (peerAuth : PeerAuthPolicy) : Except Error Output :=
  let serverName := config.serverName.orElse fun _ =>
    if (TLS13.X509.Hostname.parseIPLiteral peerAuth.hostname).isSome then none
    else some peerAuth.hostname
  start { config with peerAuth := some peerAuth, serverName }

private def selectedTicket (state : State) (hello : Handshake.ServerHello) :
    Option ResumptionTicket :=
  if hello.extensions.any (·.extensionType == Handshake.preSharedKeyExtension) then
    state.offeredTicket?
  else none

def State.selectedPSK (state : State) (hello : Handshake.ServerHello) : Option ByteArray :=
  (selectedTicket state hello).map (·.psk)

private def checkSelectedIdentity (state : State) (hello : Handshake.ServerHello) :
    Except Error Unit := do
  let some ext := hello.extensions.find? (·.extensionType == Handshake.preSharedKeyExtension)
    | return ()
  let some ticket := state.offeredTicket? | throw (.unsupportedExtension ext.extensionType)
  unless ext.data == ByteArray.mk #[0, 0] do
    throw (.illegalParameter "invalid PSK selected_identity")
  unless (CipherSuite.ofCode? hello.cipherSuite).any (·.hash == ticket.suite.hash) do
    throw (.illegalParameter "selected cipher suite is incompatible with the offered PSK")

/-- The ServerHello checks that touch no key state: the session-id echo, and the
requirement that the selected cipher suite and key-share group are ones this
connection's ClientHello actually offered. Factored out of `acceptServerHello`
so that function stays a short chain of binds the engine laws can walk. -/
private def checkServerHello (state : State) (hello : Handshake.ServerHello) :
    Except Error Unit := do
  checkSelectedIdentity state hello
  unless hello.legacySessionIdEcho == state.legacySessionId do
    throw (.illegalParameter
      "ServerHello legacy_session_id_echo does not match ClientHello")
  unless state.offeredCipherSuites.contains hello.cipherSuite do
    throw (.illegalParameter
      s!"server selected cipher suite {hello.cipherSuite} that the client did not offer")
  if state.phase == .waitingRetryServerHello then
    unless state.hrrCipherSuite? = CipherSuite.ofCode? hello.cipherSuite do
      throw (.illegalParameter "ServerHello changed the HelloRetryRequest cipher suite")
    unless state.hrrSelectedGroup? = none ∨ state.hrrSelectedGroup? = some hello.selectedGroup do
      throw (.illegalParameter "ServerHello changed the HelloRetryRequest key-share group")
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
  unless state.phase.awaitingHello do
    throw (.unexpectedHandshake state.phase message.msgType)
  let hello ← liftServerHandshake state.phase (Handshake.parseServerHelloDetailed message)
  checkServerHello state hello
  let some suite := CipherSuite.ofCode? hello.cipherSuite
    | throw (.illegalParameter "server selected an unsupported TLS 1.3 cipher suite")
  let hash := suite.hash
  let sharedSecret ← keyExchange state hello
  unless sharedSecret.size == hello.selectedGroup.sharedBytes do
    throw (.internalState
      s!"ECDHE returned a {sharedSecret.size}-byte shared secret")

  let psk := state.selectedPSK hello
  let earlySecret := TLS13.KeySchedule.earlySecretFor hash (psk.getD (TLS13.KeySchedule.zerosFor hash))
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
    resumed := psk.isSome
    peerCertificates := ((selectedTicket state hello).map (·.peerCertificates)).getD #[]
    offeredTicket? := none
    handshakeBuffer := {}
    transcript
    suite
    handshakeSecret? := some handshakeSecret
    clientHandshakeTrafficSecret? := some clientTrafficSecret
    serverHandshakeTrafficSecret? := some serverTrafficSecret
    readKeys? := some readKeys
    writeKeys? := some writeKeys
  }

private def hasPrivateKey (state : State) : Handshake.NamedGroup → Bool
  | .x25519 => state.x25519Private.size == 32
  | .secp256r1 => state.p256Private.isSome
  | .secp384r1 => state.p384Private.isSome
  | .secp521r1 => state.p521Private.isSome
  | .x25519mlkem768 => state.mlkemKeys.isSome && state.x25519Private.size == 32

private def checkRetry (state : State) (hrr : Handshake.HelloRetryRequest) :
    Except Error Unit := do
  unless hrr.legacySessionIdEcho == state.legacySessionId do
    throw (.illegalParameter "HelloRetryRequest legacy_session_id_echo does not match ClientHello")
  unless state.offeredCipherSuites.contains hrr.cipherSuite do
    throw (.illegalParameter "HelloRetryRequest selected an unoffered cipher suite")
  unless hrr.selectedGroup.isSome || hrr.cookie.isSome do
    throw (.illegalParameter "HelloRetryRequest must request a change")
  if let some group := hrr.selectedGroup then
    unless state.offeredSupportedGroups.contains group && hasPrivateKey state group do
      throw (.illegalParameter "HelloRetryRequest requested an unsupported group")
    if state.offeredKeyShareGroups.contains group then
      throw (.illegalParameter "HelloRetryRequest requested a share already sent in ClientHello")

def retryOffer (state : State) (offer : Handshake.ClientHelloConfig)
    (hrr : Handshake.HelloRetryRequest) (suite : CipherSuite) (prior : ByteArray) :
    Handshake.ClientHelloConfig :=
  let groups := hrr.selectedGroup.map (fun g => #[g]) |>.getD state.offeredKeyShareGroups
  let retry := { offer with offeredKeyShareGroups := some groups, cookie := hrr.cookie }
  { retry with pskOffer := retryPsk state retry suite prior }

/-- RFC 8446 §4.1.4 permits one retry. A cookie alone leaves every share
unchanged. A group request replaces the entire key_share vector. -/
def acceptHelloRetryRequest (state : State) (message : Handshake.Message) :
    Except Error (State × ByteArray) := do
  unless state.phase == .waitingServerHello do
    throw (.unexpectedHandshake state.phase Handshake.serverHelloType)
  if state.fatalClosed then throw .connectionClosed
  unless state.writeKeys?.isNone && state.readKeys?.isNone do
    throw (.internalState "retry after traffic key installation")
  let hrr ← liftServerHandshake state.phase (Handshake.parseHelloRetryRequestDetailed message)
  checkRetry state hrr
  let some suite := CipherSuite.ofCode? hrr.cipherSuite
    | throw (.illegalParameter "HelloRetryRequest selected an unsupported cipher suite")
  let some offer := state.initialHello?
    | throw (.internalState "missing original ClientHello")
  let groups := hrr.selectedGroup.map (fun g => #[g]) |>.getD state.offeredKeyShareGroups
  let synthetic ← liftHandshake (Handshake.checkedMessageHash suite.hash state.transcript)
  let retry := retryOffer state offer hrr suite (synthetic ++ message.encoded)
  let ch2 ← liftHandshake (Handshake.encodeClientHello retry)
  let helloWire ← liftRecord (Record.encodePlaintextHandshake ch2.encoded)
  let compatibility ←
    if state.legacySessionId.isEmpty then pure ByteArray.empty
    else liftRecord (Record.encodePlaintext .changeCipherSpec (ByteArray.mk #[1]))
  pure ({ state with
    phase := .waitingRetryServerHello
    handshakeBuffer := {}
    transcript := synthetic ++ message.encoded ++ ch2.encoded
    offeredKeyShareGroups := groups
    hrrCipherSuite? := some suite
    hrrSelectedGroup? := hrr.selectedGroup
    offeredTicket? := match retry.pskOffer with
      | .identity _ => state.offeredTicket?
      | _ => none
  }, compatibility ++ helloWire)

/-- Dispatch a complete plaintext hello before installing any traffic keys. -/
def acceptPlaintextHello (state : State) (message : Handshake.Message) :
    Except Error (State × ByteArray) := do
  if Handshake.isHelloRetryRequest message then
    acceptHelloRetryRequest state message
  else
    let next ← acceptServerHello state message
    pure (next, ByteArray.empty)

private def feedPlaintextHandshake (state : State) (fragment : ByteArray) :
    Except Error (State × ByteArray) := do
  if fragment.isEmpty then
    throw (.unexpectedRecord state.phase .handshake)
  let buffered := state.handshakeBuffer.push fragment
  let some (message, rest) ← takeHandshake? state.phase buffered.front
    | pure ({ state with handshakeBuffer := buffered }, ByteArray.empty)
  unless rest.isEmpty do
    throw (.unexpectedHandshake state.phase (rest.get! 0))
  acceptPlaintextHello state message

private def appendTranscript (state : State) (message : Handshake.Message) : State :=
  { state with transcript := state.transcript ++ message.encoded }

/-- An unsatisfied certificate filter causes an empty Certificate response.
The leaf came from the validated local identity, never from the peer. -/
def requestedAlgorithms (state : State) (request : Handshake.CertificateRequest) :
    Array UInt16 := Id.run do
  let some identity := state.identity | return #[]
  let .ok chain := identity.certificateChain.mapM Identity.decodeCertificate | return #[]
  let some leaf := chain[0]? | return #[]
  let offers := request.signatureAlgorithmsCert.getD request.signatureAlgorithms
  if request.matchesExtensions leaf.tbsCertificate.extensions &&
      Identity.chainSignaturesOffered chain offers then
    return request.signatureAlgorithms
  return #[]

/-- Only send a certificate if its SPKI and key support a requested scheme. -/
def State.clientCredential? (state : State) : Option (Identity × Signing.Scheme) := do
  let identity ← state.identity
  let offers := Signing.compatibleOffers identity.subjectPublicKeyInfo state.clientSignatureAlgorithms
  let scheme ← Signing.selectScheme identity.signingKey offers
  pure (identity, scheme)

/-- Client authentication is signed only after the server Finished verifies.
The returned bytes are part of the client Finished transcript, never the
application-secret transcript (which ends at the server Finished). -/
private def clientAuthentication (state : State) (transcript : ByteArray) :
    Except Error ByteArray := do
  if !state.certificateRequested then
    return ByteArray.empty
  let credential := state.clientCredential?
  let certificate ← liftHandshake (Handshake.encodeClientCertificate
    (credential.map (·.1.certificateChain) |>.getD #[]))
  match credential with
  | none => pure certificate.encoded
  | some (identity, scheme) =>
    let content ← liftHandshake (TLS13.X509.Signature.clientCertificateVerifyContent
      (state.suite.hash.digest (transcript ++ certificate.encoded)) state.suite.hash)
    let signature ← liftHandshake (Signing.sign identity.signingKey scheme content state.clientSigningEntropy)
    let verify ← liftHandshake (Handshake.encodeCertificateVerify scheme.code signature)
    pure (certificate.encoded ++ verify.encoded)

private def verifyServerIdentity (state : State) :
    Except Error (Option TLS13.X509.Chain.VerifiedChain) := do
  match state.peerAuth with
  | none => pure none
  | some policy =>
    let some leaf := state.peerCertificates[0]?
      | throw (.badCertificate "missing peer certificate")
    let verified ← match TLS13.X509.Chain.validate policy.now leaf
        (state.peerCertificates.extract 1 state.peerCertificates.size) policy.trustStore
        10 128 .serverAuth policy.requireExplicitPurpose with
      | .ok verified => pure verified
      | .error failure => throw (.peerChainVerification failure)
    match TLS13.X509.Hostname.verifyHostname policy.hostname verified.leaf with
    | .ok () => pure (some verified)
    | .error failure => throw (.peerHostnameVerification failure)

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
  let verifiedPeerChain? ← verifyServerIdentity state
  let authentication ← clientAuthentication state transcriptThroughServerFinished
  let clientVerifyData := finishedVerifyData clientHandshakeSecret
    (hash.digest (transcriptThroughServerFinished ++ authentication)) hash
  let clientFinished ← liftHandshake (Handshake.encodeFinished clientVerifyData hash)
  let handshakeWriteKeys ← requireWriteKeys state
  let (_, finishedWireBytes) ← sealClientFlight handshakeWriteKeys
    (authentication ++ clientFinished.encoded)
  -- A nonempty legacy session id opts into RFC 8446 appendix D.4's
  -- middlebox-compatibility mode. After a retry we already sent CCS before CH2.
  let compatibilityWireBytes ←
    if state.legacySessionId.isEmpty || state.hrrCipherSuite?.isSome then
      pure ByteArray.empty
    else
      liftRecord (Record.encodePlaintext .changeCipherSpec (ByteArray.empty.push 1))
  let wireBytes := compatibilityWireBytes ++ finishedWireBytes
  pure ({
    state with
    phase := .connected
    handshakeBuffer := {}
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
    initialHello? := none
    hrrCipherSuite? := none
    hrrSelectedGroup? := none
    offeredCipherSuites := #[]
    offeredKeyShareGroups := #[]
    offeredAlpnProtocols := #[]
    handshakeSecret? := none
    clientHandshakeTrafficSecret? := none
    serverHandshakeTrafficSecret? := none
    identity := none
    clientSigningEntropy := {}
    peerAuth := none
    verifiedPeerChain?
    certificateRequested := false
    offeredTicket? := none
    clientSignatureAlgorithms := #[]
    readKeys? := some serverApplicationKeys
    writeKeys? := some clientApplicationKeys
    exporterMasterSecret? := some exporterMasterSecret
    resumptionMasterSecret? := some (TLS13.KeySchedule.deriveSecretFor hash masterSecret "res master"
      (hash.digest (transcriptThroughServerFinished ++ authentication ++ clientFinished.encoded)))
    sendingKeyUpdates := 0
    peerKeyUpdatePending := false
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
  if state.closed || state.fatalClosed then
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

/-- Emit at most one final record, using the old epoch. Erasure is the
last step even when the alert had to be sent before key installation. -/
def sealFatalAlert (state : State) (description : UInt8) :
    Except Error Output := do
  if state.localClosed || state.fatalClosed then throw .connectionClosed
  let fragment := ByteArray.mk #[2, description]
  match state.writeKeys? with
  | some keys =>
      let (_, wireBytes) ← liftRecord (Record.«seal» keys .alert fragment)
      pure { state := state.terminate, wireBytes }
  | none =>
      unless state.phase.awaitingHello do
        throw (.internalState "missing write traffic keys")
      let wireBytes ← liftRecord (Record.encodePlaintext .alert fragment)
      pure { state := state.terminate, wireBytes }

private def sendKeyUpdateResponse (state : State)
    (request : Handshake.KeyUpdateRequest := .updateNotRequested) : Except Error (State × ByteArray) := do
  if state.sendingKeyUpdates < maxSendingKeyUpdates then
    let message ← liftHandshake <|
      Handshake.encodeKeyUpdate request
    let writeKeys ← requireWriteKeys state
    let (advancedKeys, wireBytes) ←
      liftRecord (Record.«seal» writeKeys .handshake message.encoded)
    let updatedKeys ← liftRecord advancedKeys.update
    pure ({ state with
      writeKeys? := some updatedKeys
      sendingKeyUpdates := state.sendingKeyUpdates + 1
      peerKeyUpdatePending := (request matches .updateRequested) || state.peerKeyUpdatePending
    }, wireBytes)
  else
    pure (state, ByteArray.empty)

private def parseKeyUpdateForClient (state : State) (message : Handshake.Message) :
    Except Error Handshake.KeyUpdate :=
  if message.msgType == Handshake.keyUpdateType && message.body.size == 1 then
    match Handshake.KeyUpdateRequest.ofUInt8? (message.body.get! 0) with
    | none => .error (.illegalParameter
        s!"invalid KeyUpdate request value {message.body.get! 0}")
    | some _ =>
      if state.consecutiveKeyUpdates ≥ maxConsecutiveKeyUpdates then
        .error (.unexpectedHandshake state.phase message.msgType)
      else liftHandshake (Handshake.parseKeyUpdate message)
  else
    -- Wrong type or body length is a handshake syntax/decode error. Only a
    -- well-framed one-byte request with an unknown value is illegal_parameter.
    liftHandshake (Handshake.parseKeyUpdate message)

def acceptKeyUpdate (state : State) (message : Handshake.Message) :
    Except Error (State × ByteArray) := do
  let update ← parseKeyUpdateForClient state message
  let readKeys ← requireReadKeys state
  let updatedReadKeys ← liftRecord readKeys.update
  let state := { state with readKeys? := some updatedReadKeys, peerKeyUpdatePending := false
                            consecutiveKeyUpdates := state.consecutiveKeyUpdates + 1 }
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
    (appendTranscript state message).handshakeBuffer.front =
      state.handshakeBuffer.front := rfl

private theorem sendKeyUpdateResponse_buffered {state next : State}
    {wireBytes : ByteArray}
    (h : sendKeyUpdateResponse state = .ok (next, wireBytes)) :
  next.handshakeBuffer.front = state.handshakeBuffer.front := by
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
  next.handshakeBuffer.front = state.handshakeBuffer.front := by
  unfold acceptKeyUpdate at h
  cases h1 : parseKeyUpdateForClient state message with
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

/-- Compare opaque wire IDs against the exact bytes offered in ClientHello. -/
private def checkSelectedAlpn (state : State) (ee : Handshake.EncryptedExtensions) :
    Except Error (Option String) := do
  match ← liftHandshake (Handshake.selectedAlpnProtocolBytes ee) with
  | none =>
      if state.requireAlpn then throw .noApplicationProtocol
      pure none
  | some selectedBytes =>
      match state.offeredAlpnProtocols.find? (·.toUTF8 == selectedBytes) with
      | some matched => pure (some matched)
      | none => throw (.illegalParameter "server selected an ALPN protocol that the client did not offer")

private def postExtensionsPhase (resumed : Bool) : Phase :=
  if resumed then .waitingServerFinished else .waitingCertificate

/-- Bound retained credentials even when the peer sends tickets indefinitely. -/
private def retainTicket (tickets : Array Handshake.NewSessionTicket)
    (ticket : Handshake.NewSessionTicket) : Array Handshake.NewSessionTicket :=
  (tickets.extract (tickets.size - 7) tickets.size).push ticket

/-- Consume every complete handshake message the buffer holds, in phase order:
EncryptedExtensions, Certificate, CertificateVerify, then the server Finished
that establishes the connection. Public (but not `@[expose]`d) so
`Tls.Client.Laws` can state its key-schedule law as a public theorem. -/
def processHandshakeBuffer (state : State) :
    Except Error (State × ByteArray) :=
  match htake : takeHandshake? state.phase state.handshakeBuffer.front with
  | .error e => .error e
  | .ok none => .ok (state, ByteArray.empty)
  | .ok (some (message, rest)) =>
    have hrest : rest.size < state.handshakeBuffer.front.size :=
      takeHandshake?_size htake
    let state' := { state with handshakeBuffer := {front := rest} }
    match state'.phase with
    | .waitingServerHello | .waitingRetryServerHello =>
        .error (.unexpectedHandshake state'.phase message.msgType)
    | .waitingEncryptedExtensions => do
        unless message.msgType == Handshake.encryptedExtensionsType do
          throw (.unexpectedHandshake state'.phase message.msgType)
        let encryptedExtensions ← liftServerHandshake state'.phase
          (Handshake.parseEncryptedExtensionsForOffer message
            (state'.initialHello?.any (·.serverName.isSome)) (!state'.offeredAlpnProtocols.isEmpty))
        let alpnSelected ← checkSelectedAlpn state' encryptedExtensions
        processHandshakeBuffer (appendTranscript
          { state' with phase := postExtensionsPhase state'.resumed, alpnSelected } message)
    | .waitingCertificate => do
        if message.msgType == Handshake.certificateRequestType then
          if state'.certificateRequested then
            throw (.unexpectedHandshake state'.phase message.msgType)
          let request ← liftServerHandshake state'.phase (Handshake.parseCertificateRequestDetailed message)
          processHandshakeBuffer (appendTranscript { state' with
            phase := .waitingCertificate
            certificateRequested := true
            clientSignatureAlgorithms := requestedAlgorithms state' request
          } message)
        else
          unless message.msgType == Handshake.certificateType do
            throw (.unexpectedHandshake state'.phase message.msgType)
          let certificate ← liftServerHandshake state'.phase (Handshake.parseServerCertificateBounded message)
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
        if message.msgType == Handshake.newSessionTicketType then do
          let ticket ← liftServerHandshake state'.phase (Handshake.parseNewSessionTicketDetailed message)
          processHandshakeBuffer { state' with receivedTickets := retainTicket state'.receivedTickets ticket }
        else if message.msgType == Handshake.keyUpdateType then do
          unless rest.isEmpty do
            -- A KeyUpdate changes the record-protection epoch, so it must end
            -- the protected record in which it appears (RFC 9846 §5.1).
            throw .interleavedHandshake
          match hacc : acceptKeyUpdate state' message with
          | .error e => .error e
          | .ok (stateK, wireBytes) =>
            have hbuf : stateK.handshakeBuffer.front.size <
                state.handshakeBuffer.front.size := by
              rw [acceptKeyUpdate_buffered hacc]
              exact hrest
            match processHandshakeBuffer stateK with
            | .error e => .error e
            | .ok (stateF, moreWireBytes) =>
                .ok (stateF, wireBytes ++ moreWireBytes)
        else
          .error (.unexpectedHandshake state'.phase message.msgType)
  termination_by state.handshakeBuffer.front.size
  decreasing_by
    all_goals first
      | exact hbuf
      | exact hrest
      | (simp only [appendTranscript_buffered]
         exact hrest)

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
      resumptionMasterSecret? := if state.peerClosed then none else state.resumptionMasterSecret?
      localClosed := true
    }, wireBytes)

private def processAlert (state : State) (fragment : ByteArray) (duringHandshake : Bool) :
    Except Error (State × ByteArray) := do
  unless fragment.size == 2 do
    throw (.invalidAlertLength fragment.size)
  let level := fragment.get! 0
  let description := fragment.get! 1
  if level != 2 && description == 0 then
    if duringHandshake then
      throw .peerClosedDuringHandshake
    else
      -- close_notify closes only the peer's write direction; it does not
      -- require an immediate reciprocal close in TLS 1.3. Once both
      -- directions are closed, drop the exporter master secret.
      pure ({
        state with
        decoder := {}
        exporterMasterSecret? := if state.localClosed then none else state.exporterMasterSecret?
        resumptionMasterSecret? := if state.localClosed then none else state.resumptionMasterSecret?
        peerClosed := true
      }, ByteArray.empty)
  else if level != 2 && description == 90 then
    -- user_canceled is informational and must be followed by close_notify.
    if state.userCanceledAlerts ≥ maxUserCanceledAlerts ||
        (duringHandshake && Record.handshakeControlLimitReached state.compatibilityCCS state.userCanceledAlerts) then
      throw (.unexpectedRecord state.phase .alert)
    pure ({ state with userCanceledAlerts := state.userCanceledAlerts + 1 }, ByteArray.empty)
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
          unless state.handshakeBuffer.isEmpty do
            throw .interleavedHandshake
          if plaintext.fragment.isEmpty && state.consecutiveEmptyRecords ≥ maxConsecutiveEmptyRecords then
            throw (.unexpectedRecord state.phase .applicationData)
          pure ({ state with
            consecutiveEmptyRecords := if plaintext.fragment.isEmpty then state.consecutiveEmptyRecords + 1 else 0
            consecutiveKeyUpdates := if plaintext.fragment.isEmpty then state.consecutiveKeyUpdates else 0
          }, plaintext.fragment, ByteArray.empty)
      | .handshake =>
          if plaintext.fragment.isEmpty then
            throw (.unexpectedRecord state.phase .handshake)
          let state := {
            state with handshakeBuffer := state.handshakeBuffer.push plaintext.fragment
          }
          let (state, wireBytes) ← processHandshakeBuffer state
          pure (state, ByteArray.empty, wireBytes)
      | .alert =>
          unless state.handshakeBuffer.isEmpty || Record.isFatalAlert plaintext.fragment do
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
          state with handshakeBuffer := state.handshakeBuffer.push plaintext.fragment
        }
        let (state, wireBytes) ← processHandshakeBuffer state
        pure (state, ByteArray.empty, wireBytes)
    | .alert =>
        unless state.handshakeBuffer.isEmpty || Record.isFatalAlert plaintext.fragment do
          throw .interleavedHandshake
        let (state, wireBytes) ← processAlert state plaintext.fragment true
        pure (state, ByteArray.empty, wireBytes)
    | contentType =>
        throw (.unexpectedRecord state.phase contentType)

private def processRecord (state : State) (record : Record.RawRecord) :
    Except Error (State × ByteArray × ByteArray) := do
  match state.phase with
  | .waitingServerHello | .waitingRetryServerHello =>
      match record.contentType with
      | .handshake =>
          let (state, wireBytes) ← feedPlaintextHandshake state record.fragment
          pure (state, ByteArray.empty, wireBytes)
      | .changeCipherSpec =>
          let valid := Record.validCompatibilityChangeCipherSpec record.fragment
          unless valid && !Record.handshakeControlLimitReached state.compatibilityCCS state.userCanceledAlerts do
            throw (if valid then .unexpectedRecord state.phase .changeCipherSpec
              else .invalidCompatibilityChangeCipherSpec)
          pure ({ state with compatibilityCCS := state.compatibilityCCS + 1 }, ByteArray.empty, ByteArray.empty)
      | .alert =>
          unless state.handshakeBuffer.isEmpty || Record.isFatalAlert record.fragment do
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
          let valid := Record.validCompatibilityChangeCipherSpec record.fragment
          unless valid && !Record.handshakeControlLimitReached state.compatibilityCCS state.userCanceledAlerts do
            throw (if valid then .unexpectedRecord state.phase .changeCipherSpec
              else .invalidCompatibilityChangeCipherSpec)
          pure ({ state with compatibilityCCS := state.compatibilityCCS + 1 }, ByteArray.empty, ByteArray.empty)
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
      | .error error =>
        let failed := if error matches .peerAlert .. then state.terminate else state
        .error { state := failed, error, wireBytes }
      | .ok (next, cleartext, outbound) =>
          processRecords next rest (plaintext ++ cleartext) (wireBytes ++ outbound)

/-- Process the complete prefix before acting on a malformed header. An
earlier protocol failure takes precedence, and after close_notify the rest
of the input is ignored (RFC 9846 §6.1). -/
def feedWithFailure (initial : State) (chunk : ByteArray) :
    Except Failure Output :=
  if initial.fatalClosed then .error { state := initial, error := .connectionClosed }
  else if initial.peerClosed then
    .ok { state := initial }
  else
    let (decoder, records, trailingError) := initial.decoder.feedIncremental chunk
    match processRecords { initial with decoder } records.toList .empty .empty with
    | .error failure => .error failure
    | .ok out =>
        match trailingError with
        | none => .ok out
        | some error =>
            if out.state.peerClosed then .ok out
            else .error { state := out.state, error := .recordLayer error, wireBytes := out.wireBytes }

/--
Incrementally consume arbitrary transport bytes. The returned plaintext is
the concatenation of application-data records in wire order; `wireBytes`
contains any generated retry ClientHello, client Finished or reciprocal KeyUpdate. Receiving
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
  if state.fatalClosed then throw .connectionClosed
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
    pure { state := { state with writeKeys? := some writeKeys
                                 consecutiveKeyUpdates := 0, consecutiveEmptyRecords := 0 }, wireBytes }

/--
Send `close_notify` under the current application keys.  Repeated calls are a
no-op and return the same state with empty `wireBytes`.
-/
def closeNotify (state : State) : Except Error Output := do
  if state.fatalClosed then throw .connectionClosed
  unless state.phase == .connected do
    throw (.notConnected state.phase)
  let (state, wireBytes) ← emitCloseNotify state
  pure { state, wireBytes }

/-! ## Runs

A connection is driven by a sequence of caller operations. `run` folds them
purely, which gives the state-machine laws in `Tls.Client.Laws` a single object
to quantify over — in particular the nonce non-reuse theorem, which is about
everything one run of the engine protects. -/

/-- Initiate a write-key update. The request is protected by the old keys.
Until the peer sends any valid KeyUpdate, a second request for a response
is rejected without changing the state. Local-only updates remain available. -/
def requestKeyUpdate (state : State) (requestPeerUpdate : Bool := false) :
    Except Error Output := do
  if state.fatalClosed then throw .connectionClosed
  unless state.phase == .connected do throw (.notConnected state.phase)
  if state.localClosed then throw .connectionClosed
  if requestPeerUpdate && state.peerKeyUpdatePending then
    throw (.illegalParameter "a peer KeyUpdate response is already pending")
  unless state.sendingKeyUpdates < maxSendingKeyUpdates do
    throw (.recordLayer .sequenceExhausted)
  let (next, wireBytes) ← sendKeyUpdateResponse state
    (if requestPeerUpdate then .updateRequested else .updateNotRequested)
  pure { state := next, wireBytes }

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
  | requestKeyUpdate (requestPeerUpdate : Bool := false)
  deriving Inhabited

def step (state : State) (op : Op) : Except Error Output :=
  match op with
  | .feed chunk => feed state chunk
  | .send plaintext => sealApplication state plaintext
  | .close => closeNotify state
  | .fatalAlert description => sealFatalAlert state description
  | .requestKeyUpdate peer => requestKeyUpdate state peer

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
