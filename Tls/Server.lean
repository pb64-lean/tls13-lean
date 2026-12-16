module

public import HaclStar.ConstantTime
public import HaclStar.Curve25519
public import HaclStar.Hmac
public import HaclStar.P256
public import HaclStar.ECDH
public import Tls.Hybrid
public import HaclStar.Sha256
public import HaclStar.Signature
public import Tls.Handshake
public import Tls.Identity
public import Tls.Record
public import Tls.Signing
public import Tls.PeerCertificate
public import Tls.SessionTicket
public import TLS13.KeySchedule
public import TLS13.X509

set_option backward.do.legacy true

public section

namespace Tls
namespace Server

/-!
A pure, sans-I/O TLS 1.3 *server* handshake and record machine — the mirror of
`Tls.Client`. It performs no I/O and obtains no entropy itself: the caller
supplies the ServerHello random and ephemeral private scalar(s), the DER
certificate chain, signing key, and signing entropy in `Config`, then feeds transport
bytes to `feed` and writes the returned `wireBytes`.

The three TLS 1.3 suites use ChaCha20-Poly1305/SHA-256, AES-128-GCM/SHA-256,
and AES-256-GCM/SHA-384. The server selects a mutual suite using the configured
hardware capability and the first recognized client cipher preference. By default
a mutual X25519MLKEM768 group takes precedence, even if it requires a retry.
Classical group preference is X25519, P-256, P-384, P-521, preferring an existing mutual
share before requesting a missing one. A configured cookie forces a single retry,
requesting a fresh share only when there is no mutual share. Both forms of retry
use the RFC 8446 synthetic message_hash transcript. Both roles support Ed25519, NIST ECDSA
and RSA-PSS certificate authentication. Client authentication is optional or
required by policy. Anonymous PSK-DHE resumption and first-flight tickets use a supplied
authenticated ticket capability. ALPN is negotiated and the selected
protocol is surfaced in `State.alpnSelected` so the caller can route h2 (gRPC)
versus http/1.1 (REST).
-/

/-- Trust and resource limits for optional or required client authentication. -/
structure ClientAuthPolicy where
  trustStore : TLS13.X509.Chain.TrustStore
  /-- Current Unix time captured for this handshake, not process startup. -/
  now : Int
  required : Bool := true
  requireExplicitPurpose : Bool := true
  maximumCertificateBytes : Nat := 1048576
  maximumCertificates : Nat := 10
  deriving Inhabited

/-- Server certificate, key, and policy. The caller supplies independently
generated ephemeral scalars that are never reused across connections. -/
structure Config where
  serverRandom : ByteArray
  compatProfile : CompatProfile := .strict
  x25519Private : ByteArray
  /-- Optional independently generated P-256 ephemeral. -/
  p256Private : Option ByteArray := none
  p384Private : Option ByteArray := none
  p521Private : Option ByteArray := none
  mlkemEntropy : Option ByteArray := none
  /-- DER certificates, leaf first. -/
  certificateChain : Array ByteArray
  /-- Typed private material matching the leaf certificate's public key. -/
  signingKey : Signing.Key
  signingEntropy : Signing.Entropy := {}
  /-- Legacy compatibility for signing, peer CertificateVerify and ticket restoration. This
  relaxes the 2048-bit RSA minimum while retaining the maximum. -/
  allowWeakRSA : Bool := false
  /-- Enforce local leaf KeyUsage/EKU admission. Disabling this leaves peer
  certificate validation unchanged and matches servers that load any matching
  X.509 key pair without imposing local certificate purpose restrictions. -/
  enforceLeafPurpose : Bool := true
  /-- ALPN protocols the server supports, in server preference order. The first
  one the client also offers is selected. -/
  alpnProtocols : List String := []
  /-- Require a match before any server flight. An empty list always fails
  negotiation with no_application_protocol when this flag is set. -/
  requireAlpn : Bool := false
  clientAuth : Option ClientAuthPolicy := none
  requestClientCertificate : Bool := false
  maximumPeerRSABits : Nat := TLS13.X509.RSA.maxRSABits
  ticketConfig : Option SessionTicket.Config := none
  cipherSuites : List CipherSuite := CipherSuite.all
  /-- Caller-supplied cipher preference hint. AES-GCM acceleration requires
  the x86_64 Vale backend. ARM64 uses portable BearSSL even if
  `HaclStar.AesGcm.hardwareFeatures` reports AES and PMULL. -/
  hasAesGcmHardware : Bool := false
  /-- Optional nonempty challenge. The echo and any requested share must fit
  in the second ClientHello's 65,536-byte body limit. -/
  retryCookie : Option ByteArray := none
  deriving Inhabited

inductive Phase where
  | waitingClientHello
  | waitingSecondClientHello
  | waitingClientFinished
  | connected
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Phase

def render : Phase → String
  | .waitingClientHello => "ClientHello"
  | .waitingSecondClientHello => "second ClientHello after HelloRetryRequest"
  | .waitingClientFinished => "client Finished"
  | .connected => "post-handshake message"

end Phase

/-- An already-protected pre-signature flight. This is error-path state, not a
resumable handshake; debug rendering deliberately excludes traffic secrets. -/
structure SigningFailurePrefix where
  writeKeys : Record.TrafficKeys
  wireBytes : ByteArray
  scheme : Signing.Scheme
  smallRSA : Bool

instance : Repr SigningFailurePrefix where
  reprPrec _ _ := "<protected signing-failure prefix>"

inductive Error where
  | invalidConfig (message : String)
  | handshakeCodec (message : String)
  | handshakeTooLarge (announced maximum : Nat)
  | requestedCertificateCodec (message : String)
  | invalidClientHelloEncoding (message : String)
  | recordLayer (error : Record.Error)
  | missingRequiredExtension (extensionType : UInt16)
  | unsupportedExtension (extensionType : UInt16)
  | noSupportedCipherSuite
  | noSupportedGroup
  | noSupportedSignatureScheme
  | invalidClientKeyShare (group : Handshake.NamedGroup) (message : String)
  | invalidRetryClientHello (message : String)
  | keyExchangeFailed
  | clientDidNotOfferTls13
  | signingFailed
  | rsaSigningKeyTooSmall
  | signingFlightFailed (flight : SigningFailurePrefix)
  | clientFinishedMismatch
  | pskBinderMismatch
  | unexpectedEarlyData
  | initialRenegotiation
  | noApplicationProtocol
  | ticketFailure
  | badClientCertificate
  | unsupportedClientCertificate
  | clientCertificateRequired
  | clientCertificateVerifyFailed
  | unexpectedRecord (phase : Phase) (contentType : Record.ContentType)
  | unexpectedHandshake (phase : Phase) (actual : UInt8)
  | invalidCompatibilityChangeCipherSpec
  | interleavedHandshake
  | invalidAlertLength (actual : Nat)
  | invalidAlertLevel (actual : UInt8)
  | illegalParameter (message : String)
  | peerAlert (level description : UInt8)
  | peerClosedDuringHandshake
  | notConnected (phase : Phase)
  | connectionClosed
  | unexpectedEOF
  | controlRecordLimit
  | invalidExporterRequest (message : String)
  | internalState (message : String)
  deriving Repr, Inhabited

namespace Error

def render : Error → String
  | .unsupportedClientCertificate => "TLS client certificate has an unsupported public key"
  | .badClientCertificate => "TLS client certificate validation failed"
  | .clientCertificateRequired => "TLS client certificate is required"
  | .clientCertificateVerifyFailed => "TLS client CertificateVerify failed"
  | .invalidConfig message => s!"invalid TLS server config: {message}"
  | .handshakeCodec message => s!"TLS handshake codec: {message}"
  | .requestedCertificateCodec message => s!"TLS requested certificate codec: {message}"
  | .handshakeTooLarge announced maximum =>
      s!"TLS handshake message of {announced} bytes exceeds maximum {maximum}"
  | .invalidClientHelloEncoding message => s!"TLS ClientHello encoding: {message}"
  | .recordLayer error => s!"TLS record layer: {error}"
  | .missingRequiredExtension extensionType =>
      s!"TLS 1.3 ClientHello is missing required extension {extensionType}"
  | .unsupportedExtension extensionType => s!"TLS unsolicited extension {extensionType}"
  | .noSupportedCipherSuite =>
      "client offered no supported TLS 1.3 cipher suite"
  | .noSupportedGroup =>
      "client offered no mutually supported group (need X25519 or configured P-256/P-384/P-521)"
  | .noSupportedSignatureScheme =>
      "client offered no signature scheme usable with the server certificate chain and key"
  | .invalidClientKeyShare group message =>
      s!"invalid client {repr group} key share: {message}"
  | .invalidRetryClientHello message =>
      s!"invalid second ClientHello after HelloRetryRequest: {message}"
  | .keyExchangeFailed => "TLS key exchange rejected the client public key"
  | .clientDidNotOfferTls13 => "client did not offer TLS 1.3 in supported_versions"
  | .signingFailed => "server CertificateVerify signing failed"
  | .rsaSigningKeyTooSmall => "server RSA key is too small for CertificateVerify"
  | .signingFlightFailed flight => if flight.smallRSA then
      "server RSA key is too small for CertificateVerify"
    else "server CertificateVerify signing failed"
  | .clientFinishedMismatch => "client Finished verification failed"
  | .pskBinderMismatch => "client PSK binder verification failed"
  | .unexpectedEarlyData => "TCP TLS does not accept early data"
  | .initialRenegotiation => "initial TLS handshake had nonempty renegotiation info"
  | .noApplicationProtocol => "no supported application protocol"
  | .ticketFailure => "TLS session ticket creation failed"
  | .unexpectedRecord phase contentType =>
      s!"unexpected TLS {repr contentType} record while waiting for {phase.render}"
  | .unexpectedHandshake phase actual =>
      s!"unexpected TLS handshake message {actual} while waiting for {phase.render}"
  | .invalidCompatibilityChangeCipherSpec => "invalid TLS 1.3 compatibility ChangeCipherSpec"
  | .interleavedHandshake => "TLS handshake fragments were interleaved with another content type"
  | .invalidAlertLength actual => s!"TLS alert payload must be two bytes, got {actual}"
  | .invalidAlertLevel actual => s!"invalid TLS alert level {actual}"
  | .illegalParameter message => s!"illegal TLS parameter: {message}"
  | .peerAlert level description => s!"TLS peer alert level {level}, description {description}"
  | .peerClosedDuringHandshake => "TLS peer sent close_notify during the handshake"
  | .notConnected phase => s!"TLS connection not ready for application data (waiting for {phase.render})"
  | .unexpectedEOF => "TLS transport ended without close_notify"
  | .controlRecordLimit => "TLS control record limit exceeded"
  | .connectionClosed => "TLS connection is closed"
  | .invalidExporterRequest message => s!"invalid TLS exporter request: {message}"
  | .internalState message => s!"invalid internal TLS server state: {message}"

/-- Fatal alert to seal (when write keys exist) before discarding the connection. -/
def fatalAlertDescription? : Error → Option UInt8
  | .unsupportedClientCertificate => some 43
  | .badClientCertificate => some 42
  | .clientCertificateRequired => some 116
  | .clientCertificateVerifyFailed => some 51
  | .requestedCertificateCodec _ => some 10
  | .handshakeTooLarge _ _ => some 80
  | .handshakeCodec _ => some 50            -- decode_error
  | .invalidClientHelloEncoding _ => some 10 -- unexpected_message before version selection
  | .recordLayer error => some error.fatalAlertDescription
  | .unexpectedHandshake _ _ => some 10     -- unexpected_message
  | .unexpectedRecord _ _ => some 10
  | .invalidCompatibilityChangeCipherSpec => some 10
  | .interleavedHandshake | .controlRecordLimit => some 10
  | .invalidAlertLength 0 => some 10
  | .invalidAlertLength _ => some 50
  | .pskBinderMismatch => some 51
  | .unexpectedEarlyData => some 110
  | .initialRenegotiation => some 40
  | .noApplicationProtocol => some 120
  | .clientFinishedMismatch => some 51      -- decrypt_error
  | .missingRequiredExtension _ => some 109 -- missing_extension
  | .unsupportedExtension _ => some 110     -- unsupported_extension
  | .noSupportedCipherSuite => some 40      -- handshake_failure
  | .noSupportedGroup => some 40            -- handshake_failure
  | .noSupportedSignatureScheme => some 40  -- handshake_failure
  | .invalidClientKeyShare _ _ => some 47   -- illegal_parameter
  | .invalidRetryClientHello _ => some 47   -- illegal_parameter
  | .keyExchangeFailed => some 47        -- illegal_parameter
  | .illegalParameter _ => some 47       -- illegal_parameter
  | .signingFailed => some 80            -- internal_error
  | .rsaSigningKeyTooSmall => some 40
  | .signingFlightFailed flight => some (if flight.smallRSA then 40 else 80)
  | .clientDidNotOfferTls13 => some 70      -- protocol_version
  | _ => none

end Error

instance : ToString Error := ⟨Error.render⟩

/-- Owned until the client Finished authenticates the complete transcript. -/
structure PendingRequestedTicket where
  config : SessionTicket.Config
  hello : Handshake.ClientHello
  master : ByteArray
  originalCreatedAt? : Option UInt64 := none
  deriving Inhabited

/-- Pure server connection state. No `Repr` instance: secrets never print. -/
structure State where
  phase : Phase
  decoder : Record.Decoder := {}
  handshakeBuffer : Handshake.Buffer := {}
  transcript : ByteArray := ByteArray.empty
  -- Config carried through the handshake, cleared once connected.
  serverRandom : ByteArray
  compatProfile : CompatProfile := .strict
  x25519Private : ByteArray
  p256Private : Option ByteArray := none
  p384Private : Option ByteArray := none
  p521Private : Option ByteArray := none
  mlkemEntropy : Option ByteArray := none
  certificateChain : Array ByteArray := #[]
  signingKey : Option Signing.Key := none
  signingEntropy : Signing.Entropy := {}
  allowWeakRSA : Bool := false
  signatureSchemeSelected : Option Signing.Scheme := none
  enforceLeafPurpose : Bool := true
  alpnProtocols : List String := []
  requireAlpn : Bool := false
  clientAuth : Option ClientAuthPolicy := none
  requestClientCertificate : Bool := false
  maximumPeerRSABits : Nat := TLS13.X509.RSA.maxRSABits
  ticketConfig : Option SessionTicket.Config := none
  cipherSuites : List CipherSuite := CipherSuite.all
  hasAesGcmHardware : Bool := false
  resumed : Bool := false
  selectedIdentity : Option UInt16 := none
  clientCertificateReceived : Bool := false
  /-- The client-auth messages are complete, including an optional empty list. -/
  clientAuthenticationComplete : Bool := false
  pendingClientCertificates : Array TLS13.X509.Certificate := #[]
  pendingVerifiedChain? : Option TLS13.X509.Chain.VerifiedChain := none
  /-- True only after an authenticated client has also passed Finished. -/
  clientCertificateVerified : Bool := false
  /-- The client's original wire list after PKIX, proof of possession and Finished. -/
  peerCertificates : Array TLS13.X509.Certificate := #[]
  /-- The corresponding validated path, including its selected trust anchor. -/
  verifiedPeerChain? : Option TLS13.X509.Chain.VerifiedChain := none
  clientHandshakeSecret? : Option ByteArray := none
  requestedCertificateReceived : Bool := false
  requestedCertificateVerified : Bool := false
  pendingPeerIdentity : Option PeerCertificate.Identity := none
  pendingPeerLeaf : Option TLS13.X509.Certificate := none
  /-- Optional parsed/possession identity; published only after actual Finished. -/
  peerIdentity : Option PeerCertificate.Identity := none
  pendingRequestedTicket : Option PendingRequestedTicket := none
  -- Negotiated results, surfaced to the caller.
  alpnSelected : Option String := none
  peerServerName : Option String := none
  cipherSuiteSelected : Option UInt16 := none
  suite : CipherSuite := .chacha20Poly1305Sha256
  groupSelected : Option Handshake.NamedGroup := none
  -- HelloRetryRequest state. `transcript` is message_hash(CH1) || HRR while
  -- waiting for CH2, and is cleared once the final server flight is built.
  retryCookie : Option ByteArray := none
  expectedCookie? : Option ByteArray := none
  retryGroup? : Option Handshake.NamedGroup := none
  /-- The first ClientHello, exactly as parsed. The second one is compared
  against it field by field (`checkRetryClientHello`); by
  `Handshake.parseClientHello_canonical` those fields *are* the message bytes,
  which is what `checkRetryClientHello_body_eq` makes precise. -/
  retryHello? : Option Handshake.ClientHello := none
  compatibilityCcsSent : Bool := false
  -- Traffic keys.
  readKeys? : Option Record.TrafficKeys := none
  writeKeys? : Option Record.TrafficKeys := none
  clientApplicationKeys? : Option Record.TrafficKeys := none
  expectedClientFinished? : Option ByteArray := none
  /-- Derived over the transcript through ServerFinished, usable only after ClientFinished. -/
  exporterMasterSecret? : Option ByteArray := none
  /-- Number of local and reciprocal KeyUpdate messages emitted in the application
  sending epoch chain. RFC 9846 §4.7.3 caps this at `2^48 - 1`. -/
  sendingKeyUpdates : Nat := 0
  /-- A requested peer update remains outstanding until any valid peer
  KeyUpdate is received (RFC 9846 §4.7.3). -/
  peerKeyUpdatePending : Bool := false
  localClosed : Bool := false
  peerClosed : Bool := false
  fatalClosed : Bool := false
  consecutiveKeyUpdates : Nat := 0
  compatibilityCCS : Nat := 0
  userCanceledAlerts : Nat := 0
  consecutiveEmptyRecords : Nat := 0
  /-- Remaining wire bytes of rejected 0-RTT records, only before the
  first authenticated client handshake record or the start of CH2. -/
  rejectedEarlyDataBudget : Nat := 0
  deriving Inhabited

namespace State

/-- All retained handshake bytes in wire order. The incremental framer reads
only the contiguous front until the next complete message arrives. -/
def handshakeBuffered (state : State) : ByteArray := state.handshakeBuffer.bytes

/-- Request-only peer presentation. No chain, EKU, validity time or trust
assertions follow from this value. Empty if no presentation was published. -/
def unverifiedPeerPresentation (state : State) : PeerCertificate.Identity :=
  state.peerIdentity.getD {}

def connected (state : State) : Bool :=
  state.phase == .connected

def closed (state : State) : Bool :=
  state.localClosed && state.peerClosed

/-- Release the connection's traffic secrets and uncommitted ticket capability.
This is erasure from the returned state, not physical memory zeroization. -/
def terminate (state : State) : State :=
  { state with
    fatalClosed := true, localClosed := true, peerClosed := true,
    decoder := {}, handshakeBuffer := {}, transcript := .empty,
    readKeys? := none, writeKeys? := none, exporterMasterSecret? := none,
    clientHandshakeSecret? := none, clientApplicationKeys? := none,
    expectedClientFinished? := none, pendingRequestedTicket := none,
    pendingPeerIdentity := none, pendingPeerLeaf := none, ticketConfig := none,
    x25519Private := .empty, p256Private := none, p384Private := none,
    p521Private := none, mlkemEntropy := none, signingKey := none, signingEntropy := {} }

end State

def receiveEOF (state : State) : Except Error Unit :=
  if state.peerClosed && !state.fatalClosed then .ok () else .error .unexpectedEOF

def maxConsecutiveKeyUpdates : Nat := 16
def maxCompatibilityCCS : Nat := Record.maxHandshakeControlRecords
def maxUserCanceledAlerts : Nat := 4
def maxConsecutiveEmptyRecords : Nat := 32

/-- Hard bound on discarded wire bytes, including the per-record overhead. -/
def maxRejectedEarlyDataBytes : Nat := 65536

private def earlyDataBudget (hello : Handshake.ClientHello) : Nat :=
  if hello.extensions.any (·.extensionType == Handshake.earlyDataExtension) then
    maxRejectedEarlyDataBytes else 0

/-- RFC 9846 §4.7.3's maximum number of KeyUpdate messages that one side
may send on a connection. -/
def maxSendingKeyUpdates : Nat := (2 ^ 48) - 1

/-- Bytes and state produced by every engine operation. -/
structure Output where
  state : State
  wireBytes : ByteArray := ByteArray.empty
  plaintext : ByteArray := ByteArray.empty
  deriving Inhabited

structure Failure where
  state : State
  error : Error
  wireBytes : ByteArray := ByteArray.empty

/-! ## Shared helpers (mirror of the client engine). -/

private def liftHandshake {α : Type} (result : Except String α) : Except Error α :=
  result.mapError Error.handshakeCodec

private def liftRequestedHandshake {α : Type} (result : Except String α) : Except Error α :=
  result.mapError Error.requestedCertificateCodec

private def liftCertificate {α : Type} (requested : Bool)
    (result : Except Handshake.CertificateError α) : Except Error α :=
  result.mapError fun
    | .malformed reason =>
        if requested then .requestedCertificateCodec reason else .handshakeCodec reason
    | .tooManyEntries => .badClientCertificate
    | .illegalParameter reason => .illegalParameter reason
    | .unsupportedExtension t => .unsupportedExtension t

/-- Finished length mismatch is a failed authenticator, matching the
reference's permissive Finished decoding followed by MAC comparison. -/
private def liftFinishedHandshake {α : Type} (result : Except String α) : Except Error α :=
  result.mapError (fun _ => Error.clientFinishedMismatch)

private theorem liftFinishedHandshake_ok {α : Type} {result : Except String α}
    {value : α} (success : liftFinishedHandshake result = .ok value) : result = .ok value := by
  cases result with
  | error _ => cases success
  | ok _ => cases success; rfl

private def liftRecord {α : Type} (result : Except Record.Error α) : Except Error α :=
  result.mapError Error.recordLayer

/-- Protect a server handshake flight, splitting it at TLS's 2^14-byte record
limit and returning the advanced traffic state alongside the wire bytes.
Explicit well-founded recursion (not a `while` loop, whose `Loop.forIn` is
opaque to proofs) so the nonce laws can account for
every record it protects. -/
private def sealHandshakeFlight (keys : Record.TrafficKeys) (flight : ByteArray)
    (offset : Nat) (wireBytes : ByteArray) :
    Except Error (Record.TrafficKeys × ByteArray) :=
  if flight.size ≤ offset then
    .ok (keys, wireBytes)
  else
    let stop := min flight.size (offset + Record.maxPlaintextLength)
    match liftRecord (Record.«seal» keys .handshake (flight.extract offset stop)) with
    | .error e => .error e
    | .ok (keys, record) => sealHandshakeFlight keys flight stop (wireBytes ++ record)
  termination_by flight.size - offset
  decreasing_by
    have : 0 < Record.maxPlaintextLength := by decide
    omega

private def requireReadKeys (state : State) : Except Error Record.TrafficKeys :=
  match state.readKeys? with
  | some keys => pure keys
  | none => throw (.internalState "missing read traffic keys")

private def requireWriteKeys (state : State) : Except Error Record.TrafficKeys :=
  match state.writeKeys? with
  | some keys => pure keys
  | none => throw (.internalState "missing write traffic keys")

private def emptyTranscriptHash (hash : TLS13.KeySchedule.Hash) : ByteArray :=
  hash.digest ByteArray.empty

private theorem liftHandshake_ok {α : Type} {result : Except String α}
    {value : α} (h : liftHandshake result = .ok value) : result = .ok value := by
  unfold liftHandshake at h
  cases result with
  | error e => simp [Except.mapError] at h
  | ok b => simpa [Except.mapError] using h

private abbrev maxHandshakeBodySize : Nat := 65536

/-- Reject an oversized announced handshake before retaining its body. -/
def checkHandshakeMessageBound (negotiated : Bool) (buffer : ByteArray)
    (certificateLimit : Nat := 262144) : Except Error Unit := do
  if buffer.size ≥ 4 then
    let length := buffer[1]!.toNat * 65536 + buffer[2]!.toNat * 256 + buffer[3]!.toNat
    let maximum := if negotiated && buffer[0]! == Handshake.certificateType then
      min certificateLimit 1048576 else maxHandshakeBodySize
    if length > maximum then throw (.handshakeTooLarge length maximum)

def checkRequestedMessageBound (buffer : ByteArray) : Except Error Unit :=
  checkHandshakeMessageBound true buffer

/-- Return one complete framed handshake message without treating an
incomplete prefix as a codec error. The reassembly itself, and its laws, live
in `Tls.Handshake`; this only adapts the error type. -/
private def takeHandshake? (buffered : ByteArray) (certificateLimit : Nat := 262144) :
    Except Error (Option (Handshake.Message × ByteArray)) :=
  match checkHandshakeMessageBound true buffered certificateLimit with
  | .error error => .error error
  | .ok _ => liftHandshake (Handshake.takeMessage? buffered)

private theorem takeHandshake?_source {certificateLimit : Nat} {buffered : ByteArray}
    {result : Option (Handshake.Message × ByteArray)}
    (h : takeHandshake? buffered certificateLimit = .ok result) : Handshake.takeMessage? buffered = .ok result := by
  unfold takeHandshake? at h
  split at h
  · cases h
  · exact liftHandshake_ok h

/-- A successful `takeHandshake?` consumes the four-byte message header plus
the body, strictly shrinking the buffer. -/
private theorem takeHandshake?_size {certificateLimit : Nat} {buffered rest : ByteArray}
    {message : Handshake.Message}
    (h : takeHandshake? buffered certificateLimit = .ok (some (message, rest))) :
    rest.size < buffered.size :=
  Handshake.takeMessage?_size (takeHandshake?_source h)

/-- A successful `takeHandshake?` conserves bytes: the decoded message's
retained exact encoding followed by the returned remainder is the input
buffer — the handshake-layer mirror of the record-framing conservation law
(`Tls.Record.Laws.decodeStep_conservation`). -/
private theorem takeHandshake?_conservation {certificateLimit : Nat} {buffered rest : ByteArray}
    {message : Handshake.Message}
    (h : takeHandshake? buffered certificateLimit = .ok (some (message, rest))) :
    message.encoded ++ rest = buffered :=
  Handshake.takeMessage?_conservation (takeHandshake?_source h)

def constantTimeEq (left right : ByteArray) : Bool :=
  HaclStar.ConstantTime.bytesEqual left right

def finishedVerifyData (trafficSecret transcriptHash : ByteArray)
    (hash : TLS13.KeySchedule.Hash := .sha256) : ByteArray :=
  let finishedKey := TLS13.KeySchedule.expandLabelFor hash trafficSecret "finished"
    ByteArray.empty hash.length
  hash.hmac finishedKey transcriptHash

private def compatibilityLimitReached (state : State) : Bool :=
  match state.compatProfile with
  | .strict => Record.handshakeControlLimitReached state.compatibilityCCS state.userCanceledAlerts
  | .go124 => state.compatibilityCCS ≥ 2

/-! ## Handshake construction. -/

def sessionPeerIdentity (session : SessionTicket.Session) : PeerCertificate.Identity := {
  certificates := session.peerCertificates
  ocspResponse := session.ocspResponse
  signedCertificateTimestamps := session.signedCertificateTimestamps }

/-- Filter authenticated tickets by the current request mode, time and RSA
policy before testing their binders. -/
def requestedTicketConfig (requested : Bool) (config : SessionTicket.Config)
    (maximumPeerRSABits : Nat := TLS13.X509.RSA.maxRSABits)
    (profile : CompatProfile := .strict) : SessionTicket.Config :=
  { config with «open» := fun ticket => do
      let session ← config.open ticket
      if PeerCertificate.restorableWithPolicy (sessionPeerIdentity session) requested
          config.timeNanoseconds config.allowWeakRSA maximumPeerRSABits profile then some session else none }

/-- Retain the provider's authenticated ticket while adding the identity whose
possession was established on this connection or restored by its accepted PSK. -/
def ticketStateWithIdentity (state : State) (identity : PeerCertificate.Identity)
    (originalCreatedAt? : Option UInt64 := none) : State :=
  let ticketConfig := state.ticketConfig.map fun config =>
    let providerSeal := fun session => config.seal { session with
      originalCreatedAt := originalCreatedAt?.getD session.originalCreatedAt
      peerCertificates := identity.certificates
      ocspResponse := identity.ocspResponse
      signedCertificateTimestamps := identity.signedCertificateTimestamps }
    { config with «seal» := providerSeal }
  { state with ticketConfig }

/-- Build the initial state; the server sends nothing until it sees a ClientHello. -/
def start (config : Config) : State :=
  {
    phase := .waitingClientHello
    serverRandom := config.serverRandom
    compatProfile := config.compatProfile
    x25519Private := config.x25519Private
    p256Private := config.p256Private
    p384Private := config.p384Private
    p521Private := config.p521Private
    mlkemEntropy := config.mlkemEntropy
    certificateChain := config.certificateChain
    signingKey := some config.signingKey
    signingEntropy := config.signingEntropy
    allowWeakRSA := config.allowWeakRSA
    enforceLeafPurpose := config.enforceLeafPurpose
    alpnProtocols := config.alpnProtocols
    requireAlpn := config.requireAlpn
    clientAuth := config.clientAuth
    requestClientCertificate := config.requestClientCertificate
    maximumPeerRSABits := config.maximumPeerRSABits
    ticketConfig := config.ticketConfig.map fun tickets => {tickets with allowWeakRSA := config.allowWeakRSA}
    cipherSuites := config.cipherSuites
    hasAesGcmHardware := config.hasAesGcmHardware
    retryCookie := config.retryCookie
  }

def clientShare? (hello : Handshake.ClientHello) (group : Handshake.NamedGroup) :
    Option ByteArray :=
  (hello.keyShares.find? (fun share => share.group == group)).map (·.keyExchange)

/-- Groups in Go's fixed preference order. Caller-owned KEM entropy controls
hybrid availability; configuration does not reorder the preference list. -/
def availableGroups (state : State) : List Handshake.NamedGroup :=
  (if state.mlkemEntropy.isSome then [.x25519mlkem768] else []) ++ [.x25519] ++ (if state.p256Private.isSome then [.secp256r1] else []) ++
    (if state.p384Private.isSome then [.secp384r1] else []) ++
    (if state.p521Private.isSome then [.secp521r1] else [])

def mutualGroups (state : State) (hello : Handshake.ClientHello) : List Handshake.NamedGroup :=
  (availableGroups state).filter hello.supportedGroups.contains

/-- A mutual hybrid group takes priority, including a retry over a present
classical share. Otherwise prefer an existing classical share before requesting
a new one. A selected malformed share fails without falling back. -/
def selectGroup (state : State) (hello : Handshake.ClientHello) :
    Except Error Handshake.NamedGroup := do
  let choices := mutualGroups state hello
  if choices.contains .x25519mlkem768 then return .x25519mlkem768
  match choices.find? (fun group => (clientShare? hello group).isSome) with
  | some group => pure group
  | none => match choices.head? with
    | some group => pure group
    | none => throw .noSupportedGroup

/-- If a cookie challenge is configured, reuse the best available mutual
share. Only request a group change if the two peers have no share in common. -/
def selectInitialGroup (state : State) (hello : Handshake.ClientHello) :
    Except Error Handshake.NamedGroup :=
  if state.retryCookie.isSome then
    match (mutualGroups state hello).find? (fun group => (clientShare? hello group).isSome) with
    | some group => .ok group
    | none => selectGroup state hello
  else selectGroup state hello

/-- Client key_exchange widths used both for retry admission and for the
selected share. The hybrid client sends its encapsulation key here. -/
private def clientKeyShareSize : Handshake.NamedGroup → Nat
  | .x25519 => 32
  | .secp256r1 => 65
  | .secp384r1 => 97
  | .secp521r1 => 133
  | .x25519mlkem768 => 1216

/-- Compute the ECDHE result for an already negotiated group. Returns
`(serverPublicValue, sharedSecret)`. -/
private def keyExchange (state : State) (hello : Handshake.ClientHello)
    (group : Handshake.NamedGroup) : Except Error (ByteArray × ByteArray) := do
  let some clientPublic := clientShare? hello group
    | throw (.invalidClientKeyShare group "missing requested key share")
  match group with
  | .x25519 =>
      unless clientPublic.size == clientKeyShareSize .x25519 do
        throw (.invalidClientKeyShare group
          s!"X25519 public value must be 32 bytes, got {clientPublic.size}")
      let some shared := HaclStar.X25519.ecdh state.x25519Private clientPublic
        | throw .keyExchangeFailed
      pure (HaclStar.X25519.base state.x25519Private, shared)
  | .secp256r1 =>
      let some p256Private := state.p256Private
        | throw (.internalState "P-256 was selected without a configured ephemeral")
      unless clientPublic.size == clientKeyShareSize .secp256r1 && clientPublic.get! 0 == 4 do
        throw (.invalidClientKeyShare group
          "P-256 public value must be a 65-byte uncompressed point")
      let some serverPublic := HaclStar.P256.publicKey p256Private
        | throw (.internalState "server P-256 ephemeral produced no public key")
      let some shared := HaclStar.P256.ecdh p256Private clientPublic
        | throw .keyExchangeFailed
      pure (serverPublic, shared)
  | .secp384r1 =>
      let some privateKey := state.p384Private
        | throw (.internalState "P-384 was selected without a configured ephemeral")
      unless clientPublic.size == clientKeyShareSize .secp384r1 && clientPublic.get! 0 == 4 do
        throw (.invalidClientKeyShare group "P-384 public value must be a 97-byte uncompressed point")
      let some serverPublic := HaclStar.ECDSA.publicKey .p384 privateKey
        | throw (.internalState "server P-384 ephemeral produced no public key")
      let some shared := HaclStar.ECDH.ecdh .p384 privateKey clientPublic
        | throw .keyExchangeFailed
      pure (serverPublic, shared)
  | .secp521r1 =>
      let some privateKey := state.p521Private
        | throw (.internalState "P-521 was selected without a configured ephemeral")
      unless clientPublic.size == clientKeyShareSize .secp521r1 && clientPublic.get! 0 == 4 do
        throw (.invalidClientKeyShare group "P-521 public value must be a 133-byte uncompressed point")
      let some serverPublic := HaclStar.ECDSA.publicKey .p521 privateKey
        | throw (.internalState "server P-521 ephemeral produced no public key")
      let some shared := HaclStar.ECDH.ecdh .p521 privateKey clientPublic
        | throw .keyExchangeFailed
      pure (serverPublic, shared)
  | .x25519mlkem768 =>
      let some coins := state.mlkemEntropy
        | throw (.internalState "hybrid group selected without encapsulation entropy")
      unless clientPublic.size == clientKeyShareSize .x25519mlkem768 do
        throw (.invalidClientKeyShare group "X25519MLKEM768 client key share must be 1216 bytes")
      let some exchanged := Hybrid.encapsulate .native state.x25519Private coins clientPublic
        | throw .keyExchangeFailed
      pure exchanged

/-- Go selects the first compatible peer signature after key exchange/HRR. -/
def checkSignatureOffer (state : State) (hello : Handshake.ClientHello)
    (spki : TLS13.X509.SubjectPublicKeyInfo) : Except Error Signing.Scheme := do
  unless hello.extensions.any (fun extension =>
      extension.extensionType == Handshake.signatureAlgorithmsExtension) do
    throw (.missingRequiredExtension Handshake.signatureAlgorithmsExtension)
  let some key := state.signingKey | throw (.internalState "missing server signing key")
  let some scheme := Signing.selectScheme key (Signing.compatibleOffers spki hello.signatureAlgorithms)
    | throw .noSupportedSignatureScheme
  return scheme

/-- The fields compared by Go's illegalClientHelloChange which are not
already decoded into the ClientHello structure. Normalize recognized fields
individually: extension order and ignored/unknown payloads are not compared. -/
private def retryStableExtensions (hello : Handshake.ClientHello) :
    Array Handshake.Extension := Id.run do
  let find := fun code => hello.extensions.toList.find? (·.extensionType == code)
  let data := fun code => ((find code).map (·.data)).getD .empty
  let payload := fun code count => let value := data code; value.extract count value.size
  let flag := fun value => ByteArray.mk #[if value then 1 else 0]
  let renegotiation := (find 65281).isSome || hello.cipherSuites.toList.contains 255
  return #[
    ⟨5, flag ((data 5)[0]?.getD 0 == 1)⟩,
    ⟨11, payload 11 1⟩,
    ⟨18, flag (find 18).isSome⟩,
    ⟨35, flag (find 35).isSome ++ data 35⟩,
    ⟨45, payload 45 1⟩,
    ⟨50, payload 50 2⟩,
    ⟨65281, flag renegotiation ++ payload 65281 1⟩]

/-- Exact, ordered extension bytes that must survive both cookie-only
and group-changing HelloRetryRequest exchanges. -/
def retryInvariantExtensions (hello : Handshake.ClientHello) : Array Handshake.Extension :=
  hello.extensions.filter fun ext =>
    ![Handshake.keyShareExtension, Handshake.cookieExtension, Handshake.preSharedKeyExtension,
      Handshake.earlyDataExtension, Handshake.paddingExtension].contains ext.extensionType

/-- RFC 8446 §4.1.2: everything a second ClientHello must repeat unchanged after
a HelloRetryRequest, plus retry-specific requirements: early_data must be gone,
the cookie must echo the challenge, and key_share is unchanged unless the server
requested exactly one new group.
PSK identities and binders are deliberately not compared: the pinned server
authenticates the second offer against the synthetic retry transcript.

The comparison is against the first ClientHello *as parsed*. That is exactly as
strong as comparing the two messages byte for byte:
`Handshake.parseClientHello_canonical` proves a parsed ClientHello re-encodes to
the body it came from, and `checkRetryClientHello_body_eq` below turns this
check plus an unchanged extension list into byte equality of the two bodies. -/
def checkRetryClientHello (first second : Handshake.ClientHello)
    (group : Option Handshake.NamedGroup) (hash : TLS13.KeySchedule.Hash := .sha256)
    (cookie : Option ByteArray := none) (profile : CompatProfile := .strict) :
    Except Error Unit := do
  unless second.legacyVersion == first.legacyVersion do
    throw (.invalidRetryClientHello "legacy_version changed")
  unless second.random == first.random do
    throw (.invalidRetryClientHello "random changed")
  unless second.legacySessionId == first.legacySessionId do
    throw (.invalidRetryClientHello "legacy_session_id changed")
  unless second.cipherSuites == first.cipherSuites do
    throw (.invalidRetryClientHello "cipher_suites changed")
  unless second.supportedVersionIds == first.supportedVersionIds do
    throw (.invalidRetryClientHello "supported_versions changed")
  unless second.supportedGroupIds == first.supportedGroupIds do
    throw (.invalidRetryClientHello "supported_groups changed")
  unless second.signatureAlgorithms == first.signatureAlgorithms do
    throw (.invalidRetryClientHello "signature_algorithms changed")
  unless second.serverName == first.serverName do
    throw (.invalidRetryClientHello "server_name changed")
  unless second.alpnProtocolBytes == first.alpnProtocolBytes do
    throw (.invalidRetryClientHello "ALPN offer changed")
  unless (if profile == .strict then retryInvariantExtensions second == retryInvariantExtensions first
          else retryStableExtensions second == retryStableExtensions first) do
    throw (.invalidRetryClientHello "an extension not permitted to change was modified")
  if second.extensions.any
      (fun extension => extension.extensionType == Handshake.earlyDataExtension) then
    throw (.invalidRetryClientHello "early_data was not removed")
  if cookie.isSome && second.cookie.isNone then
    throw (.missingRequiredExtension Handshake.cookieExtension)
  unless second.cookie == cookie do
    throw (.invalidRetryClientHello "cookie does not match HelloRetryRequest")
  match group with
  | some requested =>
    unless second.supportedGroups.contains requested do
      throw (.invalidRetryClientHello "requested group was removed from supported_groups")
    unless second.keyShareGroupIds == #[requested.toUInt16] do
      throw (.invalidRetryClientHello
        "key_share must contain exactly the single group requested by HelloRetryRequest")
    unless (clientShare? second requested).isSome do
      throw (.invalidRetryClientHello "requested key share is still absent")
  | none =>
    -- Compare the raw extension to cover unknown groups and GREASE values too.
    let keyShare := fun (e : Handshake.Extension) => e.extensionType == Handshake.keyShareExtension
    unless second.extensions.find? keyShare == first.extensions.find? keyShare do
      throw (.invalidRetryClientHello "key_share changed after a cookie-only HelloRetryRequest")

private def checkConfig (state : State) : Except Error Unit := do
  unless state.serverRandom.size == 32 do
    throw (.invalidConfig s!"ServerHello random must be 32 bytes, got {state.serverRandom.size}")
  if state.serverRandom == Handshake.helloRetryRequestRandom then
    throw (.invalidConfig "ServerHello random equals the reserved HelloRetryRequest value")
  unless state.x25519Private.size == 32 do
    throw (.invalidConfig
      s!"X25519 private scalar must be 32 bytes, got {state.x25519Private.size}")
  if let some coins := state.mlkemEntropy then
    unless coins.size == 32 do
      throw (.invalidConfig "ML-KEM encapsulation entropy must be 32 bytes")
  if let some privateKey := state.p256Private then
    unless privateKey.size == 32 do
      throw (.invalidConfig s!"P-256 private scalar must be 32 bytes, got {privateKey.size}")
  if let some privateKey := state.p384Private then
    unless HaclStar.ECDSA.validScalar .p384 privateKey do
      throw (.invalidConfig "P-384 private scalar must be 48 bytes and in the group range")
  if let some privateKey := state.p521Private then
    unless HaclStar.ECDSA.validScalar .p521 privateKey do
      throw (.invalidConfig "P-521 private scalar must be 66 bytes and in the group range")

private def checkCertificateConfig (state : State) (hello : Handshake.ClientHello) :
    Except Error TLS13.X509.SubjectPublicKeyInfo := do
  if state.clientAuth.isSome && state.requestClientCertificate then
    throw (.invalidConfig "strong and request-only client authentication are mutually exclusive")
  if state.certificateChain.isEmpty then
    throw (.invalidConfig "certificate chain must not be empty")
  if state.certificateChain.any ByteArray.isEmpty then
    throw (.invalidConfig "certificate chain contains an empty DER entry")
  let chain ← match state.certificateChain.mapM Identity.decodeCertificate with
    | .ok certificates => pure certificates
    | .error message =>
        throw (.invalidConfig s!"invalid server certificate: {message}")
  let leaf := chain[0]!
  if state.enforceLeafPurpose && !TLS13.X509.Chain.leafKeyUsagePermitsDigitalSignature leaf then
    throw (.invalidConfig
      "leaf certificate KeyUsage does not permit TLS digital signatures")
  if state.enforceLeafPurpose && !TLS13.X509.Chain.permitsPurpose leaf .serverAuth then
    throw (.invalidConfig "leaf certificate purpose does not permit server authentication")
  let some key := state.signingKey | throw (.invalidConfig "missing server signing key")
  unless key.compatible leaf.tbsCertificate.subjectPublicKeyInfo do
    throw (.invalidConfig
      s!"leaf certificate public key is not compatible with {key.name} CertificateVerify")
  unless key.inputValid do throw (.invalidConfig "server signing key has invalid component widths")
  if let .p256 scalar := key then
    unless (HaclStar.P256.publicKey scalar).isSome do
      throw (.invalidConfig "P-256 signing key is not a valid scalar")
    if let some nonce := state.signingEntropy.nonce then
      unless Signing.validNonce nonce do
        throw (.invalidConfig "P-256 signing nonce is not a valid scalar")
  -- There is one configured chain. Fail closed if it cannot meet the
  -- certificate offer. checkSignatureOffer handles a missing extension 13.
  let certOffers ← liftHandshake hello.signatureAlgorithmsCert
  if !hello.signatureAlgorithms.isEmpty &&
      !Identity.chainSignaturesOffered chain (certOffers.getD hello.signatureAlgorithms) then
    throw .noSupportedSignatureScheme
  pure leaf.tbsCertificate.subjectPublicKeyInfo

/-- Choose the first server-preferred ALPN protocol the client also offered. -/
private def selectAlpn (serverProtocols : List String) (clientProtocols : Array ByteArray) :
    Option String :=
  serverProtocols.find? (fun protocol => clientProtocols.contains protocol.toUTF8)

private def missingRequiredAlpn (state : State) (hello : Handshake.ClientHello) : Bool :=
  state.requireAlpn && (selectAlpn state.alpnProtocols hello.alpnProtocolBytes).isNone

private def certificateRequestFlight (state : State) : Except Error ByteArray := do
  if state.clientAuth.isSome then
    pure (← liftHandshake Handshake.encodeCertificateRequest).encoded
  else if state.requestClientCertificate then
    pure (← liftHandshake (Handshake.encodeCertificateRequestWith PeerCertificate.offeredSchemes)).encoded
  else pure ByteArray.empty

/-- Flush the actual pre-signature flight after a signing error. The returned
write keys have consumed every protected prefix record; the fatal alert must
use those advanced keys. No key exchange or signing operation is repeated. -/
def buildSigningFailurePrefix (state : State) (hello : Handshake.ClientHello)
    (scheme : Signing.Scheme) (smallRSA : Bool) (writeKeys : Record.TrafficKeys)
    (serverHello : Handshake.Message) (handshakePrefix : ByteArray) :
    Except Error SigningFailurePrefix := do
  let (writeKeys, protectedPrefix) ←
    sealHandshakeFlight writeKeys handshakePrefix 0 ByteArray.empty
  let helloWire ← liftRecord (Record.encodePlaintext .handshake serverHello.encoded)
  let ccsWire ← if !state.compatibilityCcsSent && !hello.legacySessionId.isEmpty then
      liftRecord (Record.encodePlaintext .changeCipherSpec (ByteArray.empty.push 1))
    else pure ByteArray.empty
  return {writeKeys, wireBytes := helloWire ++ ccsWire ++ protectedPrefix, scheme, smallRSA}

def signClientFlight (state : State) (hello : Handshake.ClientHello)
    (key : Signing.Key) (scheme : Signing.Scheme) (content : ByteArray)
    (writeKeys : Record.TrafficKeys) (serverHello : Handshake.Message)
    (handshakePrefix : ByteArray) : Except Error ByteArray :=
  match Signing.sign key scheme content state.signingEntropy state.allowWeakRSA with
  | .ok signature => .ok signature
  | .error _ =>
    match buildSigningFailurePrefix state hello scheme (Signing.smallRSA key scheme)
        writeKeys serverHello handshakePrefix with
    | .error error => .error error
    | .ok flight => .error (.signingFlightFailed flight)

theorem signClientFlight_ok {state : State} {hello : Handshake.ClientHello}
    {key : Signing.Key} {scheme : Signing.Scheme} {content : ByteArray}
    {writeKeys : Record.TrafficKeys} {serverHello : Handshake.Message}
    {handshakePrefix signature : ByteArray}
    (success : signClientFlight state hello key scheme content writeKeys serverHello
      handshakePrefix = .ok signature) :
    Signing.sign key scheme content state.signingEntropy state.allowWeakRSA = .ok signature := by
  unfold signClientFlight at success
  split at success
  · cases success; assumption
  · split at success <;> cases success

theorem signClientFlight_failed {state : State} {hello : Handshake.ClientHello}
    {key : Signing.Key} {scheme : Signing.Scheme} {content : ByteArray}
    {writeKeys : Record.TrafficKeys} {serverHello : Handshake.Message}
    {handshakePrefix : ByteArray} {error : Error}
    (failed : signClientFlight state hello key scheme content writeKeys serverHello
      handshakePrefix = .error error) :
    ∃ message, Signing.sign key scheme content state.signingEntropy state.allowWeakRSA =
      .error message := by
  unfold signClientFlight at failed
  split at failed
  · cases failed
  · rename_i message signed
    exact ⟨message, signed⟩

/-- Issue a ticket under application write keys, after ServerFinished for
anonymous peers and after ClientFinished in request-only mode. The epoch
advances only for actual ticket records, outside both Finished transcripts. -/
def issueTicketFlight (state : State) (hello : Handshake.ClientHello)
    (master transcript expectedFinished : ByteArray) (writeKeys : Record.TrafficKeys) :
    Except Error (Record.TrafficKeys × ByteArray) := do
  if state.clientAuth.isSome then return (writeKeys, .empty)
  let some config := state.ticketConfig | return (writeKeys, .empty)
  let offer ← liftHandshake (SessionTicket.parseOffer hello)
  if !offer.dhe then return (writeKeys, .empty)
  -- A request-only ticket is deferred until after Finished. If the provider
  -- cannot encode the peer identity, omit the optional ticket (RFC 9846
  -- §4.7.1) without consuming an application nonce or dropping the identity.
  let some message := SessionTicket.issue config state.suite master transcript expectedFinished
    | if state.requestClientCertificate then return (writeKeys, .empty) else throw .ticketFailure
  sealHandshakeFlight writeKeys message.encoded 0 .empty

/-- Given a ClientHello with the selected group's key share, derive keys, build
the full server flight (ServerHello, then encrypted EncryptedExtensions/
Certificate/CertificateVerify/Finished), and advance to
`waitingClientFinished`. `transcriptPrefix` is either CH1 or
message_hash(CH1)||HRR||CH2. -/
def completeCertificateFlight (state : State) (hello : Handshake.ClientHello)
    (group : Handshake.NamedGroup)
    (transcriptPrefix serverPublic sharedSecret : ByteArray) :
    Except Error (State × ByteArray) := do
  let alpnSelected := selectAlpn state.alpnProtocols hello.alpnProtocolBytes
  unless !state.requireAlpn || alpnSelected.isSome do throw .noApplicationProtocol
  let suite := state.suite
  let hash := suite.hash
  let spki ← checkCertificateConfig state hello
  unless sharedSecret.size == group.sharedBytes do
    throw (.internalState s!"ECDHE returned a {sharedSecret.size}-byte shared secret")
  let signingScheme ← checkSignatureOffer state hello spki
  let some signingKey := state.signingKey | throw (.internalState "missing server signing key")

  -- ServerHello and handshake-traffic secrets.
  let serverHello ← liftHandshake
    (Handshake.encodeServerHello state.serverRandom hello.legacySessionId group serverPublic suite.code)
  let earlySecret := TLS13.KeySchedule.earlySecretFor hash
  let handshakeSecret :=
    TLS13.KeySchedule.handshakeSecretFor hash earlySecret sharedSecret (emptyTranscriptHash hash)
  let transcript := transcriptPrefix ++ serverHello.encoded
  let serverHelloHash := hash.digest transcript
  let clientHandshakeSecret :=
    TLS13.KeySchedule.deriveSecretFor hash handshakeSecret "c hs traffic" serverHelloHash
  let serverHandshakeSecret :=
    TLS13.KeySchedule.deriveSecretFor hash handshakeSecret "s hs traffic" serverHelloHash
  let serverWriteKeys ← liftRecord (Record.deriveTrafficKeys serverHandshakeSecret suite)
  let clientReadKeys ← liftRecord (Record.deriveTrafficKeys clientHandshakeSecret suite)

  -- EncryptedExtensions (ALPN) and Certificate.
  let encryptedExtensions ← liftHandshake (Handshake.encodeEncryptedExtensions alpnSelected)
  let transcript := transcript ++ encryptedExtensions.encoded
  let requestBytes ← certificateRequestFlight state
  let transcript := transcript ++ requestBytes
  let certificate ← liftHandshake (Handshake.encodeCertificate state.certificateChain)
  let transcript := transcript ++ certificate.encoded

  -- CertificateVerify: sign the standard content over the transcript hash.
  let certVerifyContent ←
    match TLS13.X509.Signature.serverCertificateVerifyContent (hash.digest transcript) hash with
    | .ok content => pure content
    | .error message => throw (.internalState message)
  let signature ← signClientFlight state hello signingKey signingScheme certVerifyContent
    serverWriteKeys serverHello (encryptedExtensions.encoded ++ requestBytes ++ certificate.encoded)
  let certVerify ← liftHandshake
    (Handshake.encodeCertificateVerify signingScheme.code signature)
  let transcript := transcript ++ certVerify.encoded

  -- Server Finished.
  let serverVerifyData := finishedVerifyData serverHandshakeSecret (hash.digest transcript) hash
  let serverFinished ← liftHandshake (Handshake.encodeFinished serverVerifyData hash)
  let transcript := transcript ++ serverFinished.encoded
  let finishedHash := hash.digest transcript

  -- The client's Finished is over the transcript through the server Finished.
  let expectedClientFinished := finishedVerifyData clientHandshakeSecret finishedHash hash

  -- Application-traffic keys.
  let masterSecret := TLS13.KeySchedule.masterSecretFor hash handshakeSecret (emptyTranscriptHash hash)
  let serverApplicationSecret :=
    TLS13.KeySchedule.deriveSecretFor hash masterSecret "s ap traffic" finishedHash
  let clientApplicationSecret :=
    TLS13.KeySchedule.deriveSecretFor hash masterSecret "c ap traffic" finishedHash
  let serverApplicationKeys ← liftRecord (Record.deriveTrafficKeys serverApplicationSecret suite)
  let clientApplicationKeys ← liftRecord (Record.deriveTrafficKeys clientApplicationSecret suite)

  -- Seal EE‖Cert‖CertVerify‖Finished as protected handshake, after the
  -- plaintext ServerHello (and a compatibility CCS when this
  -- connection has not already sent one).
  let flight := encryptedExtensions.encoded ++ requestBytes ++ certificate.encoded
    ++ certVerify.encoded ++ serverFinished.encoded
  let (_, sealedFlight) ←
    sealHandshakeFlight serverWriteKeys flight 0 ByteArray.empty
  let serverHelloWire ← liftRecord (Record.encodePlaintext .handshake serverHello.encoded)
  let sendCompatibilityCcs :=
    !state.compatibilityCcsSent && !hello.legacySessionId.isEmpty
  let ccsWire ←
    if !sendCompatibilityCcs then
      pure ByteArray.empty
    else
      liftRecord (Record.encodePlaintext .changeCipherSpec (ByteArray.empty.push 1))
  let (serverApplicationKeys, ticketWire) ← issueTicketFlight
    {state with ticketConfig := if state.requestClientCertificate then none else state.ticketConfig}
    hello masterSecret transcript expectedClientFinished serverApplicationKeys
  let wireBytes := serverHelloWire ++ ccsWire ++ sealedFlight ++ ticketWire

  pure ({
    state with
    phase := .waitingClientFinished
    ticketConfig := none
    resumed := false
    selectedIdentity := none
    handshakeBuffer := {}
    transcript := if state.clientAuth.isSome || state.requestClientCertificate then transcript else ByteArray.empty
    pendingRequestedTicket := if state.requestClientCertificate then
      state.ticketConfig.map fun config => { config, hello, master := masterSecret }
      else none
    x25519Private := ByteArray.empty
    p256Private := none
    p384Private := none
    p521Private := none
    mlkemEntropy := none
    signingKey := none
    signingEntropy := {}
    signatureSchemeSelected := some signingScheme
    certificateChain := #[]
    readKeys? := some clientReadKeys
    writeKeys? := some serverApplicationKeys
    sendingKeyUpdates := 0
    peerKeyUpdatePending := false
    clientApplicationKeys? := some clientApplicationKeys
    expectedClientFinished? := some expectedClientFinished
    exporterMasterSecret? := some (TLS13.KeySchedule.deriveSecretFor hash masterSecret "exp master" finishedHash)
    clientHandshakeSecret? := if state.clientAuth.isSome || state.requestClientCertificate then some clientHandshakeSecret else none
    alpnSelected := alpnSelected
    peerServerName := hello.serverName
    cipherSuiteSelected := some state.suite.code
    groupSelected := some group
    retryCookie := none
    expectedCookie? := none
    retryGroup? := none
    retryHello? := none
    rejectedEarlyDataBudget := earlyDataBudget hello
    compatibilityCcsSent := state.compatibilityCcsSent || sendCompatibilityCcs
  }, wireBytes)

/-- Certificate-only specialization, sharing the exact production flight body.
The generic selector below supplies its already computed exchange to that same
body, so native key exchange is never repeated while choosing PSK versus certs. -/
def completeClientHello (state : State) (hello : Handshake.ClientHello)
    (group : Handshake.NamedGroup) (transcriptPrefix : ByteArray) :
    Except Error (State × ByteArray) := do
  let (serverPublic, sharedSecret) ← keyExchange state hello group
  completeCertificateFlight state hello group transcriptPrefix serverPublic sharedSecret

/-- The PSK-authenticated flight omits certificate selection and signatures.
The selected PSK contributes to the actual handshake/application key schedule. -/
def completeResumedClientHello (state : State) (hello : Handshake.ClientHello)
    (group : Handshake.NamedGroup) (transcriptPrefix serverPublic sharedSecret : ByteArray)
    (selection : SessionTicket.Selection) : Except Error (State × ByteArray) := do
  -- This entry point can receive the lossless wire projection directly.
  let _ ← liftHandshake hello.signatureAlgorithmsCert
  let alpnSelected := selectAlpn state.alpnProtocols hello.alpnProtocolBytes
  unless !state.requireAlpn || alpnSelected.isSome do throw .noApplicationProtocol
  unless state.clientAuth.isNone do throw (.internalState "client-authenticated ticket not supported")
  unless sharedSecret.size == group.sharedBytes do
    throw (.internalState "key exchange returned invalid shared width")
  let suite := state.suite
  let hash := suite.hash
  let serverHello ← liftHandshake (Handshake.encodeServerHelloPsk state.serverRandom
    hello.legacySessionId group serverPublic suite.code selection.index)
  let handshakeSecret := TLS13.KeySchedule.handshakeSecretFor hash selection.earlySecret
    sharedSecret (emptyTranscriptHash hash)
  let transcript := transcriptPrefix ++ serverHello.encoded
  let clientHandshakeSecret := TLS13.KeySchedule.deriveSecretFor hash handshakeSecret
    "c hs traffic" (hash.digest transcript)
  let serverHandshakeSecret := TLS13.KeySchedule.deriveSecretFor hash handshakeSecret
    "s hs traffic" (hash.digest transcript)
  let serverWriteKeys ← liftRecord (Record.deriveTrafficKeys serverHandshakeSecret suite)
  let clientReadKeys ← liftRecord (Record.deriveTrafficKeys clientHandshakeSecret suite)
  let encryptedExtensions ← liftHandshake (Handshake.encodeEncryptedExtensions alpnSelected)
  let transcript := transcript ++ encryptedExtensions.encoded
  let serverFinished ← liftHandshake (Handshake.encodeFinished
    (finishedVerifyData serverHandshakeSecret (hash.digest transcript) hash) hash)
  let transcript := transcript ++ serverFinished.encoded
  let finishedHash := hash.digest transcript
  let expectedClientFinished := finishedVerifyData clientHandshakeSecret finishedHash hash
  let masterSecret := TLS13.KeySchedule.masterSecretFor hash handshakeSecret (emptyTranscriptHash hash)
  let serverApplicationSecret := TLS13.KeySchedule.deriveSecretFor hash masterSecret "s ap traffic" finishedHash
  let clientApplicationSecret := TLS13.KeySchedule.deriveSecretFor hash masterSecret "c ap traffic" finishedHash
  let serverApplicationKeys ← liftRecord (Record.deriveTrafficKeys serverApplicationSecret suite)
  let clientApplicationKeys ← liftRecord (Record.deriveTrafficKeys clientApplicationSecret suite)
  let (_, sealedFlight) ← sealHandshakeFlight serverWriteKeys
    (encryptedExtensions.encoded ++ serverFinished.encoded) 0 .empty
  let helloWire ← liftRecord (Record.encodePlaintext .handshake serverHello.encoded)
  let sendCompatibilityCcs := !state.compatibilityCcsSent && !hello.legacySessionId.isEmpty
  let ccsWire ← if sendCompatibilityCcs then
      liftRecord (Record.encodePlaintext .changeCipherSpec (ByteArray.mk #[1]))
    else pure .empty
  let identity := sessionPeerIdentity selection.session
  let (serverApplicationKeys, ticketWire) ← issueTicketFlight
    (ticketStateWithIdentity {state with ticketConfig := if state.requestClientCertificate then none else state.ticketConfig}
      identity (some selection.session.originalCreatedAt))
    hello masterSecret transcript expectedClientFinished serverApplicationKeys
  return ({state with
    phase := .waitingClientFinished
    ticketConfig := none
    resumed := true
    requestedCertificateReceived := state.requestClientCertificate
    requestedCertificateVerified := state.requestClientCertificate
    pendingPeerIdentity := if state.requestClientCertificate then some identity else none
    selectedIdentity := some selection.index
    handshakeBuffer := {}
    transcript := if state.requestClientCertificate then transcript else .empty
    pendingRequestedTicket := if state.requestClientCertificate then
      state.ticketConfig.map fun config =>
        { config, hello, master := masterSecret, originalCreatedAt? := some selection.session.originalCreatedAt }
      else none
    x25519Private := .empty
    p256Private := none
    p384Private := none
    p521Private := none
    mlkemEntropy := none
    signingKey := none
    signingEntropy := {}
    signatureSchemeSelected := none
    certificateChain := #[]
    readKeys? := some clientReadKeys
    writeKeys? := some serverApplicationKeys
    sendingKeyUpdates := 0
    peerKeyUpdatePending := false
    clientApplicationKeys? := some clientApplicationKeys
    expectedClientFinished? := some expectedClientFinished
    exporterMasterSecret? := some (TLS13.KeySchedule.deriveSecretFor hash masterSecret "exp master" finishedHash)
    clientHandshakeSecret? := none
    alpnSelected
    peerServerName := hello.serverName
    cipherSuiteSelected := some suite.code
    groupSelected := some group
    retryCookie := none
    expectedCookie? := none
    retryGroup? := none
    retryHello? := none
    rejectedEarlyDataBudget := earlyDataBudget hello
    compatibilityCcsSent := state.compatibilityCcsSent || sendCompatibilityCcs},
    helloWire ++ ccsWire ++ sealedFlight ++ ticketWire)

/-- Resumption follows group/key validation and ALPN, but precedes certificate
selection. The retry prefix excludes CH2 until its binder has been verified. -/
def selectResumption (state : State) (hello : Handshake.ClientHello)
    (transcriptBeforeHello : ByteArray) : Except Error (Option SessionTicket.Selection) := do
  let _ ← liftHandshake hello.signatureAlgorithmsCert
  if state.clientAuth.isSome then return none
  let some config := state.ticketConfig | return none
  let offer ← liftHandshake (SessionTicket.parseOffer hello)
  match SessionTicket.select (requestedTicketConfig state.requestClientCertificate config state.maximumPeerRSABits state.compatProfile)
      state.suite offer transcriptBeforeHello with
  | .ok selected => return selected
  | .error .binderCount => throw (.illegalParameter "PSK identity and binder counts differ")
  | .error .binderMismatch => throw .pskBinderMismatch

def completeSelectedClientHello (state : State) (hello : Handshake.ClientHello)
    (group : Handshake.NamedGroup) (transcriptPrefix : ByteArray) :
    Except Error (State × ByteArray) := do
  let _ ← liftHandshake hello.signatureAlgorithmsCert
  let (serverPublic, sharedSecret) ← keyExchange state hello group
  if !state.requireAlpn && !state.alpnProtocols.isEmpty && !hello.alpnProtocolBytes.isEmpty &&
      (selectAlpn state.alpnProtocols hello.alpnProtocolBytes).isNone &&
      !(state.compatProfile == .go124 && state.alpnProtocols.contains "h2" &&
        hello.alpnProtocolBytes.contains "http/1.1".toUTF8) then
    throw .noApplicationProtocol
  let beforeHello := if state.phase == .waitingSecondClientHello then state.transcript else .empty
  let selected ← selectResumption state hello beforeHello
  match selected with
  | none => completeCertificateFlight state hello group transcriptPrefix serverPublic sharedSecret
  | some selection => completeResumedClientHello state hello group transcriptPrefix serverPublic sharedSecret selection

/-- The selected group is included in HRR only if CH1 lacked its share. -/
def retryGroup? (hello : Handshake.ClientHello) (group : Handshake.NamedGroup) :
    Option Handshake.NamedGroup :=
  if (clientShare? hello group).isSome then none else some group

/-- Budget the echo against the same body limit as the reassembler. A group
request replaces the entire raw key_share (including any unknown entries)
with one entry. Both extensions have a four-byte header and a two-byte vector
length. The entry itself adds a group and a two-byte key_exchange length. -/
private def checkRetryRequest (state : State) (message : Handshake.Message)
    (hello : Handshake.ClientHello) (requested : Option Handshake.NamedGroup) :
    Except Error Unit := do
  if state.fatalClosed then throw .connectionClosed
  let _ ← liftHandshake hello.signatureAlgorithmsCert
  if missingRequiredAlpn state hello then throw .noApplicationProtocol
  if let some cookie := state.retryCookie then
    if cookie.isEmpty then
      throw (.invalidConfig "HelloRetryRequest cookie must not be empty")
    let bodySize := match requested with
      | none => message.body.size
      | some group =>
        let original := hello.extensions.find? (·.extensionType == Handshake.keyShareExtension)
        let originalSize := (original.map (fun e => 4 + e.data.size)).getD 0
        message.body.size - originalSize + 6 + 4 + clientKeyShareSize group
    let maximum := maxHandshakeBodySize - (bodySize + 6)
    if cookie.size > maximum then
      throw (.invalidConfig
        s!"HelloRetryRequest cookie too large for second ClientHello (maximum {maximum} bytes)")

/-- Emit one RFC 8446 HelloRetryRequest and replace CH1 in the transcript with
its synthetic message_hash. No handshake keys exist at this point. -/
def sendHelloRetryRequest (state : State) (message : Handshake.Message)
    (hello : Handshake.ClientHello) (group : Handshake.NamedGroup) :
    Except Error (State × ByteArray) := do
  let requested := retryGroup? hello group
  checkRetryRequest state message hello requested
  let retry ← liftHandshake
    (Handshake.encodeHelloRetryRequest hello.legacySessionId requested
      state.suite.code state.retryCookie)
  let messageHash ← liftHandshake (Handshake.checkedMessageHash state.suite.hash message.encoded)
  let retryWire ← liftRecord (Record.encodePlaintextHandshake retry.encoded)
  let sendCompatibilityCcs := !state.compatibilityCcsSent && !hello.legacySessionId.isEmpty
  let ccsWire ←
    if sendCompatibilityCcs then
      liftRecord (Record.encodePlaintext .changeCipherSpec (ByteArray.empty.push 1))
    else
      pure ByteArray.empty
  pure ({
    state with
    phase := .waitingSecondClientHello
    handshakeBuffer := {}
    transcript := messageHash ++ retry.encoded
    retryCookie := none
    expectedCookie? := state.retryCookie
    retryGroup? := requested
    retryHello? := some hello
    cipherSuiteSelected := some state.suite.code
    groupSelected := some group
    rejectedEarlyDataBudget := earlyDataBudget hello
    compatibilityCcsSent := state.compatibilityCcsSent || sendCompatibilityCcs
  }, retryWire ++ ccsWire)

/-- Preserve the parser's alert category in strict mode. Go treats failures
before version selection as unexpected_message, including invalid parameters. -/
def Error.ofClientHelloError : CompatProfile → Handshake.ClientHelloError → Error
  | .strict, .malformed reason => .handshakeCodec reason
  | .strict, .illegalParameter reason => .illegalParameter reason
  | .go124, error => .invalidClientHelloEncoding error.render

def decodeClientHello (message : Handshake.Message) (profile : CompatProfile := .strict) :
    Except Error Handshake.ClientHello := do
  let hello ← (Handshake.parseClientHelloDetailed message).mapError (Error.ofClientHelloError profile)
  let _ ← (SessionTicket.parseOffer hello).mapError
    (if profile == .strict || hello.extensions.any (·.extensionType == Handshake.preSharedKeyExtension)
     then Error.handshakeCodec else Error.invalidClientHelloEncoding)
  return hello

theorem decodeClientHello_ok {message : Handshake.Message} {profile : CompatProfile}
    {hello : Handshake.ClientHello} (decoded : decodeClientHello message profile = .ok hello) :
    Handshake.parseClientHello message = .ok hello := by
  unfold decodeClientHello at decoded
  apply Handshake.parseClientHello_of_detailed
  cases h : Handshake.parseClientHelloDetailed message with
  | error detail => simp [Except.mapError, h, bind, Except.bind] at decoded
  | ok value =>
    cases offered : SessionTicket.parseOffer value with
    | error detail => simp [Except.mapError, h, offered, bind, Except.bind] at decoded
    | ok offer =>
      simp [Except.mapError, h, offered, bind, Except.bind, pure, Except.pure] at decoded
      simp [decoded]

theorem decodeClientHello_error {message : Handshake.Message} {profile : CompatProfile}
    {error : Handshake.ClientHelloError}
    (failed : Handshake.parseClientHelloDetailed message = .error error) :
    decodeClientHello message profile = .error (Error.ofClientHelloError profile error) := by
  simp [decodeClientHello, Except.mapError, failed, bind, Except.bind]

set_option linter.unusedVariables false in
private def peekRecords (chunk : ByteArray) (buffered : Handshake.Buffer) (offset warnings : Nat) :
    Except Error (Option Handshake.ClientHello) :=
  match h : Record.decodeStepAt chunk offset with
  | .error error => .error (.recordLayer error)
  | .ok none => .ok none
  | .ok (some (record, rest)) => do
    match record.contentType with
    | .handshake =>
      if record.fragment.isEmpty then throw (.unexpectedRecord .waitingClientHello .handshake)
      let buffered := buffered.push record.fragment
      checkHandshakeMessageBound false buffered.front
      let some (message, tail) ← takeHandshake? buffered.front | peekRecords chunk buffered rest warnings
      unless message.msgType == Handshake.clientHelloType do
        throw (.unexpectedHandshake .waitingClientHello message.msgType)
      unless tail.isEmpty do throw .interleavedHandshake
      return some (← decodeClientHello message)
    | .alert =>
      if Record.isFatalAlert record.fragment then
        throw (.peerAlert record.fragment[0]! record.fragment[1]!)
      unless buffered.isEmpty do throw .interleavedHandshake
      unless record.fragment.size == 2 do throw (.invalidAlertLength record.fragment.size)
      let description := record.fragment[1]!
      if description == 0 then throw .peerClosedDuringHandshake
      if warnings ≥ maxUserCanceledAlerts then throw .controlRecordLimit
      peekRecords chunk buffered rest (warnings + 1)
    | other => throw (.unexpectedRecord .waitingClientHello other)
  termination_by chunk.size - offset
  decreasing_by all_goals exact Record.decodeStepAt_progress h

/-- Inspect the first plaintext ClientHello for SNI and ALPN routing. Until
complete, append more input and retry with the entire buffer. Feed the same
unmodified bytes to the selected server, including any coalesced records.
Routing metadata is unauthenticated at this point. -/
def peekClientHello (chunk : ByteArray) : Except Error (Option Handshake.ClientHello) :=
  peekRecords chunk {} 0 0

/-- These admission checks precede group selection, HRR, ticket lookup and
all cryptographic work. They apply equally to the initial and retry offers. -/
private def checkClientHelloPolicy (state : State) (hello : Handshake.ClientHello) :
    Except Error Unit := do
  unless hello.offersTls13 do throw .clientDidNotOfferTls13
  if state.compatProfile == .strict then
    unless hello.legacyVersion == Handshake.legacyTls12Version do throw .clientDidNotOfferTls13
    let hasExtension := fun code => hello.extensions.any (·.extensionType == code)
    if hasExtension Handshake.oidFiltersExtension then
      throw (.illegalParameter "oid_filters is only allowed in CertificateRequest")
    let hasPsk := hasExtension Handshake.preSharedKeyExtension
    let hasGroups := hasExtension Handshake.supportedGroupsExtension
    if !hasGroups && (!hasPsk || hello.hasKeyShareExtension) then
      throw (.missingRequiredExtension Handshake.supportedGroupsExtension)
    if hasGroups && !hello.hasKeyShareExtension then
      throw (.missingRequiredExtension Handshake.keyShareExtension)
    if !hasPsk && !hasExtension Handshake.signatureAlgorithmsExtension then
      throw (.missingRequiredExtension Handshake.signatureAlgorithmsExtension)
    unless hello.validKeyShareGroups do
      throw (.illegalParameter "key shares are not an ordered, unique subset of supported_groups")
    let hasModes := hasExtension Handshake.pskKeyExchangeModesExtension
    if hasPsk && !hasModes then
      throw (.missingRequiredExtension Handshake.pskKeyExchangeModesExtension)
    -- A modes-only offer requests future tickets. Its vector must also
    -- contain at least one mode, even without an identity in this flight.
    if hasModes then
      let offer ← liftHandshake (SessionTicket.parseOffer hello)
      if offer.modes.isEmpty then throw (.handshakeCodec "empty PSK modes vector")
      if offer.identities.size != offer.binders.size then
        throw (.illegalParameter "PSK identity and binder counts differ")
      if offer.binders.any (·.size < 32) then
        throw (.handshakeCodec "PSK binder shorter than 32 bytes")
  -- Enforce the opt-in even before HRR and before consulting any ticket provider.
  if missingRequiredAlpn state hello then throw .noApplicationProtocol

/-- Process an initial or retry ClientHello. The first may produce HRR; a
second HRR is forbidden and a malformed CH2 fails with illegal_parameter. -/
private def acceptClientHello (state : State) (message : Handshake.Message) :
    Except Error (State × ByteArray) := do
  let hello ← decodeClientHello message state.compatProfile
  checkConfig state
  checkClientHelloPolicy state hello
  match state.phase with
  | .waitingClientHello =>
      if let some renegotiation := hello.extensions.toList.find? (·.extensionType == 65281) then
        if renegotiation.data.size > 1 then throw .initialRenegotiation
      if state.compatProfile == .go124 && hello.extensions.any (·.extensionType == Handshake.earlyDataExtension) then
        throw .unexpectedEarlyData
      let some suite := CipherSuite.select state.hasAesGcmHardware state.cipherSuites hello.cipherSuites
        | throw .noSupportedCipherSuite
      let state := { state with suite }
      let group ← selectInitialGroup state hello
      if state.retryCookie.isNone && (clientShare? hello group).isSome then
        completeSelectedClientHello state hello group message.encoded
      else
        sendHelloRetryRequest state message hello group
  | .waitingSecondClientHello =>
      let some group := state.groupSelected
        | throw (.internalState "retry phase has no selected group")
      let some first := state.retryHello?
        | throw (.internalState "retry phase has no first ClientHello")
      checkRetryClientHello first hello state.retryGroup? state.suite.hash state.expectedCookie? state.compatProfile
      completeSelectedClientHello state hello group (state.transcript ++ message.encoded)
  | phase =>
      throw (.internalState s!"acceptClientHello called while waiting for {phase.render}")

/-- Request-only authentication can never publish a PKIX result. -/
def State.clientPathForFinished (state : State) : Option TLS13.X509.Chain.VerifiedChain :=
  if state.clientAuth.isSome && !state.requestClientCertificate then state.pendingVerifiedChain? else none

def acceptClientFinished (state : State) (message : Handshake.Message) :
    Except Error State := do
  let finished ← liftFinishedHandshake (Handshake.parseFinished message state.suite.hash)
  let some expected := state.expectedClientFinished?
    | throw (.internalState "missing expected client Finished")
  unless constantTimeEq expected finished.verifyData do
    throw .clientFinishedMismatch
  let some clientApplicationKeys := state.clientApplicationKeys?
    | throw (.internalState "missing client application keys")
  if state.clientAuth.isSome then
    unless state.clientCertificateReceived && state.clientAuthenticationComplete do
      throw .clientCertificateRequired
  if state.requestClientCertificate then
    unless state.requestedCertificateReceived && state.requestedCertificateVerified do
      throw .clientCertificateRequired
  pure {
    state with
    phase := .connected
    x25519Private := .empty
    p256Private := none
    p384Private := none
    p521Private := none
    mlkemEntropy := none
    signingKey := none
    signingEntropy := {}
    ticketConfig := none
    handshakeBuffer := {}
    readKeys? := some clientApplicationKeys
    clientApplicationKeys? := none
    expectedClientFinished? := none
    clientHandshakeSecret? := none
    clientAuth := none
    transcript := ByteArray.empty
    pendingClientCertificates := #[]
    pendingVerifiedChain? := none
    peerCertificates := state.pendingClientCertificates
    verifiedPeerChain? := state.clientPathForFinished
    clientCertificateVerified := state.clientPathForFinished.isSome
    peerIdentity := if state.requestClientCertificate then state.pendingPeerIdentity else state.peerIdentity
    pendingPeerIdentity := none
    pendingPeerLeaf := none
    pendingRequestedTicket := none
    requestClientCertificate := false
  }

/-! ## Post-handshake and alerts (role-symmetric). -/

/-- Request-only authentication validates syntax and possession, never PKIX
trust, validity time, EKU or certificate signatures. -/
def acceptRequestedCertificate (state : State) (message : Handshake.Message) : Except Error State := do
  let some secret := state.clientHandshakeSecret?
    | throw (.internalState "missing requested client handshake secret")
  let transcript := state.transcript ++ message.encoded
  let expected := finishedVerifyData secret (state.suite.hash.digest transcript) state.suite.hash
  if !state.requestedCertificateReceived then
    unless message.msgType == Handshake.certificateType do
      throw (.unexpectedHandshake state.phase message.msgType)
    let identity ← liftCertificate true (PeerCertificate.decodeRequestedTLS13 message state.compatProfile)
    let parsed ← match PeerCertificate.admitIdentity identity state.maximumPeerRSABits with
      | .ok parsed => pure parsed
      | .error (.badCertificate _) => throw .badClientCertificate
      | .error .unsupportedCertificate => throw .unsupportedClientCertificate
    return { state with
      transcript, expectedClientFinished? := some expected
      requestedCertificateReceived := true
      requestedCertificateVerified := identity.certificates.isEmpty
      pendingPeerIdentity := some identity
      pendingPeerLeaf := parsed.leaf }
  else
    unless !state.requestedCertificateVerified && message.msgType == Handshake.certificateVerifyType do
      throw (.unexpectedHandshake state.phase message.msgType)
    let verify ← liftRequestedHandshake (PeerCertificate.decodeCertificateVerify message)
    let some scheme := PeerCertificate.scheme? verify.algorithm
      | throw (.illegalParameter "unsupported client CertificateVerify signature scheme")
    let content ← match TLS13.X509.Signature.clientCertificateVerifyContent
        (state.suite.hash.digest state.transcript) state.suite.hash with
      | .ok content => pure content
      | .error reason => throw (.internalState reason)
    let some prepared := PeerCertificate.tls13Prepared scheme content
      | throw (.illegalParameter "signature scheme is forbidden for TLS 1.3 CertificateVerify")
    let some leaf := state.pendingPeerLeaf | throw .badClientCertificate
    unless PeerCertificate.verifyRequested scheme leaf.tbsCertificate.subjectPublicKeyInfo
        prepared verify.signature state.allowWeakRSA state.compatProfile do
      throw .clientCertificateVerifyFailed
    return { state with
      transcript, expectedClientFinished? := some expected
      requestedCertificateVerified := true, pendingPeerLeaf := none }

private def consumeRequestedCertificates (state : State) (buffer : ByteArray) :
    Except Error (State × ByteArray) :=
  match _htake : takeHandshake? buffer with
  | .error e => .error e
  | .ok none => .ok (state, buffer)
  | .ok (some (message, rest)) =>
    if message.msgType == Handshake.finishedType && state.requestedCertificateVerified then .ok (state, buffer)
    else do
      let next ← acceptRequestedCertificate state message
      if next.requestedCertificateVerified then pure (next, rest)
      else consumeRequestedCertificates next rest
  termination_by buffer.size
  decreasing_by exact takeHandshake?_size _htake

/-- Preserve protocol epochs while receiving optional certificate evidence. -/
def prepareRequestedClientFlight (state : State) : Except Error State := do
  if state.phase == .waitingClientFinished && state.clientAuth.isNone &&
      state.requestClientCertificate && !state.resumed then
    let (auth, buffer) ← consumeRequestedCertificates state state.handshakeBuffer.front
    return { state with
      handshakeBuffer := {state.handshakeBuffer with front := buffer}
      transcript := auth.transcript
      expectedClientFinished? := auth.expectedClientFinished?
      requestedCertificateReceived := auth.requestedCertificateReceived
      requestedCertificateVerified := auth.requestedCertificateVerified
      pendingPeerIdentity := auth.pendingPeerIdentity
      pendingPeerLeaf := auth.pendingPeerLeaf }
  return state

/-- Called only after actual Finished acceptance, using the authenticated
pre-Finished transcript and the original ticket creation time on resumption. -/
private def issueRequestedTicket (state : State) : Except Error (State × ByteArray) := do
  let some pending := state.pendingRequestedTicket | return (state, .empty)
  if !state.requestedCertificateReceived || !state.requestedCertificateVerified then return (state, .empty)
  let some expected := state.expectedClientFinished? | throw (.internalState "missing predicted Finished")
  let keys ← requireWriteKeys state
  let ticketState := ticketStateWithIdentity {state with ticketConfig := some pending.config}
    (state.pendingPeerIdentity.getD {}) pending.originalCreatedAt?
  let (keys, wire) ← issueTicketFlight ticketState pending.hello pending.master state.transcript expected keys
  return ({state with writeKeys? := some keys, pendingRequestedTicket := none}, wire)

/-- The Finished check dominates the only call that can seal a requested
identity in a ticket. Failure therefore consumes no application nonce. -/
def finishRequestedTicket (state : State) (message : Handshake.Message) :
    Except Error (State × ByteArray) := do
  let completed ← acceptClientFinished state message
  let (ticketed, wire) ← issueRequestedTicket state
  pure ({completed with writeKeys? := ticketed.writeKeys?}, wire)

private def acceptClientCertificate (state : State) (policy : ClientAuthPolicy)
    (message : Handshake.Message) (transcript expected : ByteArray) :
    Except Error State := do
  unless message.msgType == Handshake.certificateType do
    throw (.unexpectedHandshake state.phase message.msgType)
  unless message.body.size ≤ policy.maximumCertificateBytes do
    throw .badClientCertificate
  let entries ← liftCertificate false
    (Handshake.parseClientCertificateDetailed message (some policy.maximumCertificates))
  if entries.isEmpty then
    if policy.required then throw .clientCertificateRequired
    pure { state with
      transcript
      expectedClientFinished? := some expected
      clientCertificateReceived := true
      pendingClientCertificates := #[]
      pendingVerifiedChain? := none
      clientAuthenticationComplete := true }
  else
    let certificates ← match entries.mapM (fun entry => TLS13.X509.Certificate.decode entry.der) with
      | .ok certificates => pure certificates
      | .error _ => throw .badClientCertificate
    let leaf := certificates[0]!
    if (Signing.compatibleOffers leaf.tbsCertificate.subjectPublicKeyInfo
        Handshake.clientCertificateVerifySchemes).isEmpty then
      throw .badClientCertificate
    let verified ← match TLS13.X509.Chain.validate policy.now leaf
        (certificates.extract 1 certificates.size) policy.trustStore
        10 128 .clientAuth policy.requireExplicitPurpose with
      | .ok verified => pure verified
      | .error _ => throw .badClientCertificate
    pure { state with
      transcript
      expectedClientFinished? := some expected
      clientCertificateReceived := true
      pendingClientCertificates := certificates
      pendingVerifiedChain? := some verified }

private def acceptClientCertificateVerify (state : State) (message : Handshake.Message)
    (transcript expected : ByteArray) : Except Error State := do
  unless !state.clientAuthenticationComplete &&
      message.msgType == Handshake.certificateVerifyType do
    throw (.unexpectedHandshake state.phase message.msgType)
  let verify ← liftHandshake (Handshake.parseCertificateVerify message)
  let some leaf := state.pendingClientCertificates[0]?
    | throw .badClientCertificate
  let some scheme := Signing.schemeOfCode? verify.algorithm
    | throw .clientCertificateVerifyFailed
  unless Handshake.clientCertificateVerifySchemes.contains verify.algorithm &&
      TLS13.X509.Signature.verifyClientCertificateVerify
        leaf.tbsCertificate.subjectPublicKeyInfo (state.suite.hash.digest state.transcript)
        verify.signature state.suite.hash scheme do
    throw .clientCertificateVerifyFailed
  pure { state with
    transcript
    expectedClientFinished? := some expected
    clientAuthenticationComplete := true }

/-- Stage client authentication until Finished binds the validated chain
and proof of possession to the whole handshake. -/
private def acceptClientAuthentication (state : State) (message : Handshake.Message) :
    Except Error State := do
  let some policy := state.clientAuth
    | throw (.unexpectedHandshake state.phase message.msgType)
  let some secret := state.clientHandshakeSecret?
    | throw (.internalState "missing client handshake secret")
  let transcript := state.transcript ++ message.encoded
  let expected := finishedVerifyData secret (state.suite.hash.digest transcript) state.suite.hash
  if !state.clientCertificateReceived then
    acceptClientCertificate state policy message transcript expected
  else
    acceptClientCertificateVerify state message transcript expected

private def certificateBound (state : State) : Nat :=
  (state.clientAuth.map (·.maximumCertificateBytes)).getD PeerCertificate.maxCertificateBody

/-- Consume coalesced or fragmented client-auth messages using the same strict
framer as the main engine. Recursion consumes at least one handshake header. -/
private def consumeClientAuthentication (state : State) (buffer : ByteArray) :
    Except Error (State × ByteArray) :=
  match _htake : takeHandshake? buffer (certificateBound state) with
  | .error e => .error e
  | .ok none => .ok (state, buffer)
  | .ok (some (message, rest)) =>
    if message.msgType == Handshake.finishedType then .ok (state, buffer)
    else do
      let next ← acceptClientAuthentication state message
      consumeClientAuthentication next rest
  termination_by buffer.size
  decreasing_by exact takeHandshake?_size _htake

/-- Authentication parsing may update only the authentication transcript and
identity fields; record epochs and protocol phase remain with the main engine. -/
private def prepareClientFlight (state : State) : Except Error State := do
  if state.phase == .waitingClientFinished && state.clientAuth.isSome then
    let (auth, buffer) ← consumeClientAuthentication state state.handshakeBuffer.front
    pure { state with
      handshakeBuffer := {state.handshakeBuffer with front := buffer}
      transcript := auth.transcript
      expectedClientFinished? := auth.expectedClientFinished?
      clientCertificateReceived := auth.clientCertificateReceived
      clientAuthenticationComplete := auth.clientAuthenticationComplete
      pendingClientCertificates := auth.pendingClientCertificates
      pendingVerifiedChain? := auth.pendingVerifiedChain? }
  else pure state

private def emitCloseNotify (state : State) : Except Error (State × ByteArray) := do
  if state.localClosed then
    pure (state, ByteArray.empty)
  else
    let writeKeys ← requireWriteKeys state
    let alert := (ByteArray.empty.push 1).push 0
    let (writeKeys, wireBytes) ← liftRecord (Record.«seal» writeKeys .alert alert)
    pure ({ state with
      writeKeys? := some writeKeys
      localClosed := true
      exporterMasterSecret? := if state.peerClosed then none else state.exporterMasterSecret?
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
      pure ({ state with
        peerClosed := true
        exporterMasterSecret? := if state.localClosed then none else state.exporterMasterSecret?
      }, ByteArray.empty)
  else if level != 2 && description == 90 then
    if state.userCanceledAlerts ≥ maxUserCanceledAlerts ||
        (duringHandshake && Record.handshakeControlLimitReached state.compatibilityCCS state.userCanceledAlerts) then
      throw .controlRecordLimit
    pure ({state with userCanceledAlerts := state.userCanceledAlerts + 1}, ByteArray.empty)
  else
    throw (.peerAlert level description)

private def sendKeyUpdateResponse (state : State)
    (request : Handshake.KeyUpdateRequest := .updateNotRequested) : Except Error (State × ByteArray) := do
  if state.sendingKeyUpdates < maxSendingKeyUpdates then
    let message ← liftHandshake (Handshake.encodeKeyUpdate request)
    let writeKeys ← requireWriteKeys state
    let (advancedKeys, wireBytes) ←
      liftRecord (Record.«seal» writeKeys .handshake message.encoded)
    let updatedKeys ← liftRecord advancedKeys.update
    pure ({
      state with
      writeKeys? := some updatedKeys
      sendingKeyUpdates := state.sendingKeyUpdates + 1
      peerKeyUpdatePending := (request matches .updateRequested) || state.peerKeyUpdatePending
    }, wireBytes)
  else
    -- RFC 9846 requires silently ignoring a reciprocal-update request once
    -- sending another KeyUpdate would exceed the connection-wide limit.
    pure (state, ByteArray.empty)

private def invalidKeyUpdateRequest (message : Handshake.Message) : Bool :=
  message.msgType == Handshake.keyUpdateType &&
    message.body.size == 1 &&
    (Handshake.KeyUpdateRequest.ofUInt8? (message.body.get! 0)).isNone

private def parseKeyUpdateForServer (state : State) (message : Handshake.Message) :
    Except Error Handshake.KeyUpdate :=
  if invalidKeyUpdateRequest message then
    .error (.illegalParameter
      s!"invalid KeyUpdate request value {message.body.get! 0}")
  else if state.consecutiveKeyUpdates ≥ maxConsecutiveKeyUpdates then
    .error .controlRecordLimit
  else
    liftHandshake (Handshake.parseKeyUpdate message)

def acceptKeyUpdate (state : State) (message : Handshake.Message) :
    Except Error (State × ByteArray) := do
  let update ← parseKeyUpdateForServer state message
  let readKeys ← requireReadKeys state
  let updatedReadKeys ← liftRecord readKeys.update
  let state := { state with
    readKeys? := some updatedReadKeys, peerKeyUpdatePending := false,
    consecutiveKeyUpdates := state.consecutiveKeyUpdates + 1 }
  match update.request with
  | .updateNotRequested => pure (state, ByteArray.empty)
  | .updateRequested =>
      if state.localClosed then
        pure (state, ByteArray.empty)
      else
        sendKeyUpdateResponse state

/-! Reduction lemmas used to prove that key updates leave the handshake
buffer untouched, which bounds the `processHandshakeBuffer` recursion. -/

private theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl
private theorem except_bind_error {ε α β : Type} (e : ε)
    (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = Except.error e := rfl
private theorem except_pure {ε α : Type} (a : α) :
    (pure a : Except ε α) = Except.ok a := rfl

private theorem sendKeyUpdateResponse_buffered {state next : State}
    {wireBytes : ByteArray}
    (h : sendKeyUpdateResponse state = .ok (next, wireBytes)) :
    next.handshakeBuffer.front = state.handshakeBuffer.front := by
  unfold sendKeyUpdateResponse at h
  split at h
  · cases h1 : liftHandshake (Handshake.encodeKeyUpdate .updateNotRequested) with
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
  · cases h
    rfl

private theorem acceptKeyUpdate_buffered {state next : State}
    {message : Handshake.Message} {wireBytes : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wireBytes)) :
    next.handshakeBuffer.front = state.handshakeBuffer.front := by
  unfold acceptKeyUpdate at h
  cases h1 : parseKeyUpdateForServer state message with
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

private def processHandshakeBuffer (state : State) :
    Except Error (State × ByteArray) :=
  match takeHandshake? state.handshakeBuffer.front (certificateBound state) with
  | .error e => .error e
  | .ok none => .ok (state, ByteArray.empty)
  | .ok (some (message, rest)) =>
    let state' := { state with handshakeBuffer := {front := rest} }
    match state'.phase with
    | .waitingClientHello => do
        unless message.msgType == Handshake.clientHelloType do
          throw (.unexpectedHandshake state'.phase message.msgType)
        unless rest.isEmpty do
          throw .interleavedHandshake
        acceptClientHello { state' with handshakeBuffer := {} }
          message
    | .waitingSecondClientHello => do
        unless message.msgType == Handshake.clientHelloType do
          throw (.unexpectedHandshake state'.phase message.msgType)
        unless rest.isEmpty do
          throw .interleavedHandshake
        acceptClientHello { state' with handshakeBuffer := {} }
          message
    | .waitingClientFinished => do
        unless message.msgType == Handshake.finishedType do
          throw (.unexpectedHandshake state'.phase message.msgType)
        unless rest.isEmpty do
          throw .interleavedHandshake
        finishRequestedTicket state' message
    | .connected =>
        if message.msgType == Handshake.keyUpdateType then do
          -- KeyUpdate must be aligned to the end of its protected handshake
          -- record: trailing bytes were decrypted under the old read epoch.
          unless rest.isEmpty do
            throw .interleavedHandshake
          acceptKeyUpdate state' message
        else
          .error (.unexpectedHandshake state'.phase message.msgType)

private def processProtectedRecord (state : State) (record : Record.RawRecord) :
    Except Error (State × ByteArray × ByteArray) := do
  let readKeys ← requireReadKeys state
  let (readKeys, plaintext) ← liftRecord (Record.«open» readKeys record)
  let state := { state with readKeys? := some readKeys }
  if state.phase == .connected && state.peerClosed then
    -- RFC 9846 §6.1: once close_notify has been received, ignore every
    -- later protected message, including another record in this same chunk.
    pure (state, ByteArray.empty, ByteArray.empty)
  else
    match plaintext.contentType with
    | .applicationData =>
        unless state.phase == .connected do
          throw (.unexpectedRecord state.phase plaintext.contentType)
        unless state.handshakeBuffer.isEmpty do
          throw .interleavedHandshake
        if plaintext.fragment.isEmpty && state.consecutiveEmptyRecords ≥ maxConsecutiveEmptyRecords then
          throw .controlRecordLimit
        pure ({state with
          consecutiveKeyUpdates := if plaintext.fragment.isEmpty then state.consecutiveKeyUpdates else 0
          consecutiveEmptyRecords := if plaintext.fragment.isEmpty then state.consecutiveEmptyRecords + 1 else 0
        }, plaintext.fragment, ByteArray.empty)
    | .handshake =>
        if plaintext.fragment.isEmpty then
          throw (.unexpectedRecord state.phase .handshake)
        let state := { state with handshakeBuffer := state.handshakeBuffer.push plaintext.fragment }
        checkHandshakeMessageBound true state.handshakeBuffer.front (certificateBound state)
        let state ← prepareRequestedClientFlight state
        let state ← prepareClientFlight state
        let (state, wireBytes) ← processHandshakeBuffer state
        pure (state, ByteArray.empty, wireBytes)
    | .alert =>
        unless state.handshakeBuffer.isEmpty || Record.isFatalAlert plaintext.fragment do
          throw .interleavedHandshake
        let duringHandshake := state.phase != .connected
        let (state, wireBytes) ← processAlert state plaintext.fragment duringHandshake
        pure (state, ByteArray.empty, wireBytes)
    | .changeCipherSpec =>
        throw (.unexpectedRecord state.phase plaintext.contentType)

private def feedPlaintextClientHello (state : State) (fragment : ByteArray) :
    Except Error (State × ByteArray) := do
  if fragment.isEmpty then
    throw (.unexpectedRecord state.phase .handshake)
  let state := { state with handshakeBuffer := state.handshakeBuffer.push fragment }
  checkHandshakeMessageBound (state.phase != .waitingClientHello) state.handshakeBuffer.front
  processHandshakeBuffer state

private def processRegularRecord (state : State) (record : Record.RawRecord) :
    Except Error (State × ByteArray × ByteArray) := do
  match state.phase with
  | .waitingClientHello =>
      match record.contentType with
      | .handshake =>
          let (state, wireBytes) ← feedPlaintextClientHello state record.fragment
          pure (state, ByteArray.empty, wireBytes)
      | .changeCipherSpec =>
          -- Compatibility CCS is only in-window after a *complete* CH1. If
          -- CH1 and CCS are coalesced, processing CH1 advances the phase
          -- before this record is visited. Reaching this branch therefore
          -- means CCS preceded or interrupted CH1.
          throw (.unexpectedRecord state.phase record.contentType)
      | .alert =>
          unless state.handshakeBuffer.isEmpty || Record.isFatalAlert record.fragment do
            throw .interleavedHandshake
          let (state, wireBytes) ← processAlert state record.fragment true
          pure (state, ByteArray.empty, wireBytes)
      | contentType => throw (.unexpectedRecord state.phase contentType)
  | .waitingSecondClientHello =>
      match record.contentType with
      | .handshake =>
          let (state, wireBytes) ← feedPlaintextClientHello state record.fragment
          pure (state, ByteArray.empty, wireBytes)
      | .changeCipherSpec =>
          unless state.handshakeBuffer.isEmpty do
            throw .interleavedHandshake
          unless Record.validCompatibilityChangeCipherSpec record.fragment do
            throw .invalidCompatibilityChangeCipherSpec
          if compatibilityLimitReached state then throw .controlRecordLimit
          pure ({state with compatibilityCCS := state.compatibilityCCS + 1}, ByteArray.empty, ByteArray.empty)
      | .alert =>
          unless state.handshakeBuffer.isEmpty || Record.isFatalAlert record.fragment do
            throw .interleavedHandshake
          let (state, wireBytes) ← processAlert state record.fragment true
          pure (state, ByteArray.empty, wireBytes)
      | contentType => throw (.unexpectedRecord state.phase contentType)
  | .waitingClientFinished =>
      match record.contentType with
      | .changeCipherSpec =>
          unless state.handshakeBuffer.isEmpty do
            throw .interleavedHandshake
          unless Record.validCompatibilityChangeCipherSpec record.fragment do
            throw .invalidCompatibilityChangeCipherSpec
          if compatibilityLimitReached state then throw .controlRecordLimit
          pure ({state with compatibilityCCS := state.compatibilityCCS + 1}, ByteArray.empty, ByteArray.empty)
      | .applicationData => processProtectedRecord state record
      | contentType => throw (.unexpectedRecord state.phase contentType)
  | .connected =>
      match record.contentType with
      | .applicationData => processProtectedRecord state record
      | contentType => throw (.unexpectedRecord state.phase contentType)

/-- RFC 8446 §4.2.10. A declining server can already have 0-RTT records in
flight. During HRR, ignore only well-framed ciphertext before CH2 begins.
After ServerHello, first try the handshake keys. Only failed authentication
at sequence zero can qualify. Never skip a version, length or parsing error. -/
private def rejectedEarlyData (state : State) (record : Record.RawRecord) (error : Error) : Bool :=
  record.contentType == .applicationData && state.phase != .connected &&
  state.compatProfile == .strict && state.handshakeBuffer.isEmpty &&
  record.legacyVersion == Record.legacyRecordVersion &&
  record.fragment.size ≥ Record.aeadTagLength + 1 &&
  record.fragment.size ≤ Record.maxCiphertextLength &&
  record.fragment.size + 5 ≤ state.rejectedEarlyDataBudget &&
  match state.phase, error with
  | .waitingSecondClientHello, .unexpectedRecord .waitingSecondClientHello .applicationData => true
  | .waitingClientFinished, .recordLayer .authenticationFailed => state.readKeys?.any (·.seq == 0)
  | _, _ => false

private def processRecord (state : State) (record : Record.RawRecord) :
    Except Error (State × ByteArray × ByteArray) :=
  match processRegularRecord state record with
  | .ok result => .ok result
  | .error error =>
    if rejectedEarlyData state record error then
      .ok ({state with rejectedEarlyDataBudget := state.rejectedEarlyDataBudget - (record.fragment.size + 5)},
        .empty, .empty)
    else .error error

/-- Retain committed output and any write epoch still needed for a fatal
alert. An unauthenticated client can never keep a pending ticket capability. -/
def failureFromError (state : State) (error : Error) (pending : ByteArray) : Failure :=
  match error with
  | .signingFlightFailed flight => {
      state := {state with
        phase := .waitingClientFinished
        handshakeBuffer := {}
        transcript := ByteArray.empty
        x25519Private := ByteArray.empty
        p256Private := none
        p384Private := none
        p521Private := none
        mlkemEntropy := none
        signingKey := none
        signingEntropy := {}
        ticketConfig := none
        certificateChain := #[]
        writeKeys? := some flight.writeKeys
        suite := flight.writeKeys.suite
        signatureSchemeSelected := some flight.scheme
        fatalClosed := true}
      error := if flight.smallRSA then .rsaSigningKeyTooSmall else .signingFailed
      wireBytes := pending ++ flight.wireBytes }
  | .peerAlert _ _ => {state := state.terminate, error, wireBytes := pending}
  | _ => {state := {state with
            pendingRequestedTicket := none,
            pendingPeerIdentity := none, pendingPeerLeaf := none, clientHandshakeSecret? := none,
            expectedClientFinished? := none, clientApplicationKeys? := none, ticketConfig := none},
          error, wireBytes := pending}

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
      -- The decoder has already framed this transport chunk, but RFC 9846
      -- §6.1 requires all records after close_notify to be ignored.
      .ok { state, wireBytes, plaintext }
    else
      match processRecord state record with
      | .error error => .error (failureFromError state error wireBytes)
      | .ok (next, cleartext, outbound) =>
          processRecords next rest (plaintext ++ cleartext) (wireBytes ++ outbound)

/-- Process complete records before a malformed header. An earlier protocol
failure takes precedence, and close_notify ends processing (RFC 9846 §6.1).
Retain committed writes and the advanced epoch for any fatal alert. -/
def feedWithFailure (initial : State) (chunk : ByteArray) : Except Failure Output :=
  if initial.fatalClosed then .error {state := initial, error := .connectionClosed}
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
            else .error (failureFromError out.state (.recordLayer error) out.wireBytes)

/-- Consume transport bytes. `wireBytes` carries the server flight (in response to
ClientHello) plus any KeyUpdate/close_notify; `plaintext` is decrypted
application data once connected. -/
def feed (state : State) (chunk : ByteArray) : Except Error Output :=
  (feedWithFailure state chunk).mapError Failure.error

/-- RFC 8446 §7.5 exporter for a connected server. Omitted and empty contexts
are equivalent. A read-only query failure does not invalidate the connection.
The result remains available across key updates and directional half-close. -/
def exportKeyingMaterial (state : State) (label : String) (length : Nat)
    (context : Option ByteArray := none) : Except Error ByteArray := do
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
  let context := context.getD ByteArray.empty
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

/-! ## Application data. -/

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

private def concatByteArrays (parts : Array ByteArray) : ByteArray := Id.run do
  let total := parts.foldl (fun size part => size + part.size) 0
  let mut out := ByteArray.mk (Array.replicate total 0)
  let mut offset := 0
  for part in parts do
    out := part.copySlice 0 out offset part.size
    offset := offset + part.size
  return out

/-- Protect application bytes, splitting at TLS's 2^14-byte record limit. -/
def sealApplication (state : State) (plaintext : ByteArray) : Except Error Output := do
  unless state.phase == .connected do
    throw (.notConnected state.phase)
  if state.localClosed || state.fatalClosed then
    throw .connectionClosed
  if plaintext.isEmpty then
    pure { state }
  else
    let writeKeys ← requireWriteKeys state
    let (writeKeys, records) ← sealChunks writeKeys plaintext 0 #[]
    pure { state := { state with
              writeKeys? := some writeKeys, consecutiveKeyUpdates := 0,
              consecutiveEmptyRecords := 0 }, wireBytes := concatByteArrays records }

/-- Send `close_notify` under the current write keys. Idempotent. -/
def closeNotify (state : State) : Except Error Output := do
  unless state.phase == .connected do
    throw (.notConnected state.phase)
  if state.fatalClosed then throw .connectionClosed
  let (state, wireBytes) ← emitCloseNotify state
  pure { state, wireBytes }

/-- Emit a fatal, level-2 alert. Before handshake write keys exist (including
after HRR), the alert is a TLSPlaintext record; after ServerHello it is sealed
under the current write epoch. Callers must discard the connection afterwards. -/
private def sealAlert (state : State) (description : UInt8) : Except Error Output := do
  if state.localClosed || state.fatalClosed then
    throw .connectionClosed
  let fragment := ByteArray.mk #[2, description]
  match state.writeKeys? with
  | some writeKeys =>
      let (writeKeys, wireBytes) ← liftRecord (Record.«seal» writeKeys .alert fragment)
      pure {
        state := { state with writeKeys? := some writeKeys, localClosed := true, exporterMasterSecret? := none }
        wireBytes
      }
  | none =>
      unless state.phase == .waitingClientHello ||
          state.phase == .waitingSecondClientHello do
        throw (.internalState "missing write keys for fatal alert")
      let wireBytes ← liftRecord (Record.encodePlaintext .alert fragment)
      pure { state := { state with localClosed := true, exporterMasterSecret? := none }, wireBytes }

/-- Seal with the current write epoch, then erase both traffic directions. -/
def sealFatalAlert (state : State) (description : UInt8) : Except Error Output := do
  let out ← sealAlert state description
  pure {out with state := out.state.terminate}

/-- Select an alert for a typed engine failure. A ClientHello that fails
unmarshalling has not selected a protocol version: Go emits the initial alert
with legacy version 0x0301. After HRR, or once write keys exist, retain the
ordinary version and epoch rules of sealFatalAlert. -/
def sealFailureAlert (state : State) (error : Error) : Except Error Output := do
  let some description := error.fatalAlertDescription? | throw error
  match error with
  | .signingFailed | .rsaSigningKeyTooSmall =>
      -- A failed signing flight is terminal, but still owns the advanced
      -- handshake write keys for the alert following its committed prefix.
      if state.fatalClosed then
        if state.localClosed then throw .connectionClosed
        let some keys := state.writeKeys? | throw .connectionClosed
        let (_, wireBytes) ← liftRecord (Record.«seal» keys .alert ⟨#[2, description]⟩)
        return {state := state.terminate, wireBytes}
      else sealFatalAlert state description
  | .invalidClientHelloEncoding _ =>
      if state.compatProfile = .go124 ∧ state.phase = .waitingClientHello ∧ state.writeKeys?.isNone then
        if state.localClosed || state.fatalClosed then throw .connectionClosed
        let wireBytes := (Record.RawRecord.mk .alert 0x0301 ⟨#[2, description]⟩).encode
        return {state := state.terminate, wireBytes}
      else sealFatalAlert state description
  | _ => sealFatalAlert state description

/-- A rejected ciphertext authenticates no input and emits bad_record_mac using
the existing write epoch, including its post-ticket sequence number. -/
theorem record_authentication_alert (state : State) :
    sealFailureAlert state (.recordLayer .authenticationFailed) = sealFatalAlert state 20 := by
  rfl

theorem malformed_hello_alert (state : State) (detail : String)
    (compat : state.compatProfile = .go124)
    (waiting : state.phase = .waitingClientHello) (noKeys : state.writeKeys? = none)
    (openConnection : state.localClosed = false) (live : state.fatalClosed = false) :
    sealFailureAlert state (.invalidClientHelloEncoding detail) =
      .ok {state := state.terminate, wireBytes := ⟨#[21,3,1,0,2,2,10]⟩} := by
  simp [sealFailureAlert, Error.fatalAlertDescription?, compat, waiting, noKeys, openConnection, live,
    Record.RawRecord.encode, Record.RawRecord.header, Record.encodeHeader, Record.putUInt16,
    Record.ContentType.toUInt8] <;> rfl

theorem malformed_retry_alert (state : State) (detail : String)
    (waiting : state.phase = .waitingSecondClientHello) :
    sealFailureAlert state (.invalidClientHelloEncoding detail) = sealFatalAlert state 10 := by
  simp [sealFailureAlert, Error.fatalAlertDescription?, waiting]

/-! ## Runs

A connection is driven by a sequence of caller operations. `run` folds them
purely, which gives the state-machine laws in `Tls.Server.Laws` a single object
to quantify over — in particular the nonce non-reuse theorem, which is about
everything one run of the engine protects. -/

/-- Initiate a write-key update. The request is protected by the old keys.
Until the peer sends any valid KeyUpdate, a second request for a response
is rejected without changing the state. Local-only updates remain available. -/
def requestKeyUpdate (state : State) (requestPeerUpdate : Bool := false) :
    Except Error Output := do
  unless state.phase == .connected do throw (.notConnected state.phase)
  if state.localClosed || state.fatalClosed then throw .connectionClosed
  if requestPeerUpdate && state.peerKeyUpdatePending then
    throw (.illegalParameter "a peer KeyUpdate response is already pending")
  unless state.sendingKeyUpdates < maxSendingKeyUpdates do
    throw (.recordLayer .sequenceExhausted)
  let (next, wireBytes) ← sendKeyUpdateResponse state
    (if requestPeerUpdate then .updateRequested else .updateNotRequested)
  pure { state := next, wireBytes }

/-- One caller-driven step of a server connection. -/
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

end Server
end Tls
