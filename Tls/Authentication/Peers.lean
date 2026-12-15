module

public import Tls.Client.Authentication
public import Tls.Client.CertificateLaws
public import Tls.Server.Authentication
public import Tls.Authentication.Signing
public import TLS13.X509.Chain.Laws
public import TLS13.X509.Hostname.Laws
import all Tls.Client.Authentication
import all Tls.Client.CertificateLaws
import all Tls.Server.Authentication
import all Tls.Authentication.Cryptography

set_option backward.do.legacy true

public section

namespace Tls.Authentication.Peers

open TLS13.X509

/-- An honest endpoint call registered under its application principal and
connection identifier. These identifiers are supplied by the environment. -/
structure RegisteredServer where
  principal : Nat
  session : Nat
  call : Signing.ServerCall

structure RegisteredClient where
  principal : Nat
  session : Nat
  call : Signing.ClientCall

/-- Source calls, credential key correspondence, and the signing semantics of
external peers. External implementations may support ECDSA or RSA. -/
structure Sources where
  servers : List RegisteredServer
  clients : List RegisteredClient
  keyPair : Tls.Signing.Key → PublicKey → Prop
  external : Nat → Nat → Signature.Scheme → PublicKey → ByteArray → ByteArray → Prop

def Sources.Origin (sources : Sources) (principal session : Nat)
    (scheme : Signature.Scheme) (key : PublicKey) (content signature : ByteArray) : Prop :=
  (∃ registered ∈ sources.servers, ∃ emission : Signing.ServerEmission registered.call,
    registered.principal = principal ∧ registered.session = session ∧
    scheme = emission.scheme.signatureScheme ∧
    sources.keyPair emission.key key ∧
    content = Role.signedContent .server emission.transcript registered.call.before.suite.hash ∧ signature = emission.signature) ∨
  (∃ registered ∈ sources.clients, ∃ bytes,
    Signing.ClientAuthentication registered.call.before
      (registered.call.before.transcript ++ registered.call.finished.encoded) bytes ∧
    ∃ emission : Signing.ClientEmission registered.call.before
      (registered.call.before.transcript ++ registered.call.finished.encoded) bytes,
    registered.principal = principal ∧ registered.session = session ∧
    scheme = emission.scheme.signatureScheme ∧
    sources.keyPair emission.identity.signingKey key ∧
    content = Role.signedContent .client
      ((registered.call.before.transcript ++ registered.call.finished.encoded) ++
        emission.certificate.encoded) registered.call.before.suite.hash ∧ signature = emission.signature) ∨
  sources.external principal session scheme key content signature

theorem Sources.server_signing_origin (sources : Sources) {registered : RegisteredServer}
    (member : registered ∈ sources.servers) {key : PublicKey}
    (emission : Signing.ServerEmission registered.call)
    (keyPair : sources.keyPair emission.key key) :
    ∃ emission : Signing.ServerEmission registered.call,
      sources.Origin registered.principal registered.session
        emission.scheme.signatureScheme key
        (Role.signedContent .server emission.transcript registered.call.before.suite.hash) emission.signature := by
  exact ⟨emission, .inl ⟨registered, member, emission, rfl, rfl, rfl, keyPair, rfl, rfl⟩⟩

theorem Sources.client_signing_origin (sources : Sources) {registered : RegisteredClient}
    (member : registered ∈ sources.clients) {bytes : ByteArray}
    (called : Signing.ClientAuthentication registered.call.before
      (registered.call.before.transcript ++ registered.call.finished.encoded) bytes)
    (emission : Signing.ClientEmission registered.call.before
      (registered.call.before.transcript ++ registered.call.finished.encoded) bytes)
    {key : PublicKey} (keyPair : sources.keyPair emission.identity.signingKey key) :
    sources.Origin registered.principal registered.session emission.scheme.signatureScheme key
      (Role.signedContent .client
        ((registered.call.before.transcript ++ registered.call.finished.encoded) ++
          emission.certificate.encoded) registered.call.before.suite.hash) emission.signature :=
  .inr (.inl ⟨registered, member, bytes, called, emission, rfl, rfl, rfl, keyPair, rfl, rfl⟩)

/-- The exact signature query made with the selected, decoded server leaf. -/
structure ClientSignature {config : Client.Config} {state : Client.State}
    (authentication : Client.PeerAuthentication config state) where
  verify : Handshake.CertificateVerify
  scheme : Signature.CertificateVerifyScheme
  parsed : Handshake.parseCertificateVerify authentication.signatureMessage = .ok verify
  compatible : Signature.certificateVerifySchemeCompatible scheme
    authentication.parsed[0]!.tbsCertificate.subjectPublicKeyInfo = true
  checked : Signature.verifyServerCertificateVerify scheme
    authentication.parsed[0]!.tbsCertificate.subjectPublicKeyInfo
    (authentication.signatureBefore.suite.hash.digest authentication.signatureBefore.transcript)
    verify.signature authentication.signatureBefore.suite.hash = true

def ClientSignature.query {config : Client.Config} {state : Client.State}
    {authentication : Client.PeerAuthentication config state}
    (signature : ClientSignature authentication) : SignatureQuery where
  role := .server
  scheme := serverSignatureScheme signature.scheme
  publicKey := authentication.parsed[0]!.tbsCertificate.subjectPublicKeyInfo.key
  transcript := authentication.signatureBefore.transcript
  signature := signature.verify.signature
  hash := authentication.signatureBefore.suite.hash

theorem ClientSignature.accepted {config : Client.Config} {state : Client.State}
    {authentication : Client.PeerAuthentication config state}
    (signature : ClientSignature authentication) : signature.query.Accepted :=
  server_verification_checks_signed_content signature.scheme
    authentication.parsed[0]!.tbsCertificate.subjectPublicKeyInfo
    authentication.signatureBefore.transcript signature.verify.signature
    authentication.signatureBefore.suite.hash signature.checked

theorem client_signature_query {config : Client.Config} {state : Client.State}
    (authentication : Client.PeerAuthentication config state) :
    Nonempty (ClientSignature authentication) := by
  obtain ⟨verify, scheme, parsed, compatible, checked⟩ := authentication.signature_verified
  exact ⟨⟨verify, scheme, parsed, compatible, checked⟩⟩

/-- The trust path, endpoint purpose, and hostname policy concern the same
leaf whose CertificateVerify the client accepted. -/
structure ClientIdentity {config : Client.Config} {state : Client.State}
    (authentication : Client.PeerAuthentication config state) (policy : Client.PeerAuthPolicy) where
  verified : Chain.VerifiedChain
  path : Chain.ValidationEvidence policy.now authentication.parsed[0]!
    (authentication.parsed.extract 1 authentication.parsed.size)
    policy.trustStore 10 .serverAuth policy.requireExplicitPurpose verified
  hostname : Hostname.IdentityEvidence policy.hostname authentication.parsed[0]!
  published : state.verifiedPeerChain? = some verified

theorem client_policy_identity {config : Client.Config} {state : Client.State}
    (authentication : Client.PeerAuthentication config state) {policy : Client.PeerAuthPolicy}
    (configured : config.peerAuth = some policy) : Nonempty (ClientIdentity authentication policy) := by
  have published := authentication.published
  rw [configured] at published
  obtain ⟨leaf, verified, selected, validated, hostname, retained⟩ := published
  have nonempty := authentication.decoded_leaf.1
  have first : authentication.parsed[0]? = some authentication.parsed[0]! := by
    simp only [Array.getElem?_eq_getElem nonempty, getElem!_pos, nonempty]
  have leafEq := Option.some.inj (selected.symm.trans first)
  subst leaf
  have path := Chain.validate_authenticated_path validated
  have sameLeaf := path.leaf_eq
  rw [sameLeaf] at hostname
  exact ⟨⟨verified, path, Hostname.verifyHostname_identity hostname, retained⟩⟩

/-- Peer origin includes the exact accepted transcript and the source
endpoint's own signing operation. Signature encodings need not be identical. -/
def PeerOrigin (sources : Sources) (history : List SignatureEmission)
    (principal : Nat) (query : SignatureQuery) : Prop :=
  ∃ event ∈ history,
    event.principal = principal ∧ event.role = query.role ∧ event.scheme = query.scheme ∧
    event.publicKey = query.publicKey ∧ event.transcript = query.transcript ∧
    sources.Origin principal event.session query.scheme query.publicKey
      (query.role.signedContent query.transcript query.hash) event.signature

theorem client_peer_origin {config : Client.Config} {state : Client.State}
    (authentication : Client.PeerAuthentication config state)
    (signature : ClientSignature authentication) {policy : Client.PeerAuthPolicy}
    (configured : config.peerAuth = some policy)
    (sources : Sources) (history : List SignatureEmission) (queries : List SignatureQuery)
    (uncompromised : PublicKey → Prop) (owns : Nat → PublicKey → Prop) (principal : Nat)
    (integrity : SignatureIntegrity history queries uncompromised)
    (binding : TranscriptBinding history queries) (queried : signature.query ∈ queries)
    (secret : uncompromised signature.query.publicKey)
    (origins : SigningOrigins sources.Origin history)
    (credentials : ∀ event ∈ history, owns event.principal event.publicKey)
    (identity : ∀ candidate, owns candidate signature.query.publicKey → candidate = principal) :
    Nonempty (ClientIdentity authentication policy) ∧
      PeerOrigin sources history principal signature.query :=
  ⟨client_policy_identity authentication configured,
    signature_authenticates_principal integrity binding queried secret signature.accepted
      origins credentials identity⟩

/-- A complete certificate-authenticated client run supplies a concrete peer-authentication query.
Finite-run security premises are applied only to that selected query. -/
theorem client_run_peer_origin {config : Client.Config} {initial out : Client.Output}
    {operations : List Client.Op} (started : Client.start config = .ok initial)
    (executed : Client.run initial.state operations = .ok out)
    (connected : out.state.phase = .connected) (full : out.state.resumed = false)
    {policy : Client.PeerAuthPolicy}
    (configured : config.peerAuth = some policy) :
    ∃ authentication : Client.PeerAuthentication config out.state,
      ∃ signature : ClientSignature authentication,
      Nonempty (ClientIdentity authentication policy) ∧
      ∀ (sources : Sources) (history : List SignatureEmission) (queries : List SignatureQuery)
        (uncompromised : PublicKey → Prop) (owns : Nat → PublicKey → Prop) (principal : Nat),
        SignatureIntegrity history queries uncompromised → TranscriptBinding history queries →
        signature.query ∈ queries → uncompromised signature.query.publicKey →
        SigningOrigins sources.Origin history →
        (∀ event ∈ history, owns event.principal event.publicKey) →
        (∀ candidate, owns candidate signature.query.publicKey → candidate = principal) →
        PeerOrigin sources history principal signature.query := by
  obtain ⟨authentication⟩ := Client.start_run_peer_authentication started executed connected full
  obtain ⟨signature⟩ := client_signature_query authentication
  refine ⟨authentication, signature, client_policy_identity authentication configured, ?_⟩
  intro sources history queries uncompromised owns principal integrity binding queried secret origins credentials identity
  exact (client_peer_origin authentication signature configured sources history queries uncompromised
    owns principal integrity binding queried secret origins credentials identity).2

namespace ServerEvidence

open Server.Authentication

/-- A server's accepted client credentials and proof of possession, with the
expected Finished value computed from the same handshake secret and transcript. -/
structure Peer (config : Server.Config) (state : Server.State)
    (policy : Server.ClientAuthPolicy) where
  certificateBefore : Server.State
  certificateMessage : Handshake.Message
  entries : Array Handshake.CertificateEntry
  certificates : Array Certificate
  signatureBefore : Server.State
  signatureMessage : Handshake.Message
  verify : Handshake.CertificateVerify
  leaf : Certificate
  verified : Chain.VerifiedChain
  secret : ByteArray
  certificateHistory : History (Server.start config) certificateBefore
  signatureHistory : History (Server.start config) signatureBefore
  certificatePhase : certificateBefore.phase = .waitingClientFinished
  certificateUnreceived : certificateBefore.clientCertificateReceived = false
  certificatePolicy : certificateBefore.clientAuth = some policy
  pendingKeys : state.clientApplicationKeys? = certificateBefore.clientApplicationKeys?
  certificateCanonical : Handshake.frame certificateMessage.msgType certificateMessage.body = .ok certificateMessage
  signatureCanonical : Handshake.frame signatureMessage.msgType signatureMessage.body = .ok signatureMessage
  certificateParsed : Handshake.parseClientCertificate certificateMessage = .ok entries
  certificateDecoded : entries.mapM (fun entry => Certificate.decode entry.der) = .ok certificates
  leafSelected : certificates[0]? = some leaf
  path : Chain.ValidationEvidence policy.now leaf (certificates.extract 1 certificates.size)
    policy.trustStore 10 .clientAuth policy.requireExplicitPurpose verified
  signatureParsed : Handshake.parseCertificateVerify signatureMessage = .ok verify
  scheme : Tls.Signing.Scheme
  signatureAlgorithm : Tls.Signing.schemeOfCode? verify.algorithm = some scheme
  signatureOffered : Handshake.clientCertificateVerifySchemes.contains verify.algorithm = true
  signatureChecked : Signature.verifyClientCertificateVerify leaf.tbsCertificate.subjectPublicKeyInfo
    (signatureBefore.suite.hash.digest signatureBefore.transcript) verify.signature signatureBefore.suite.hash scheme = true
  signatureSuite : signatureBefore.suite = certificateBefore.suite
  certificateTranscript : signatureBefore.transcript =
    certificateBefore.transcript ++ certificateMessage.encoded
  finishedTranscript : state.transcript = signatureBefore.transcript ++ signatureMessage.encoded
  finishedExpected : state.expectedClientFinished? = some (Server.finishedVerifyData secret
    (signatureBefore.suite.hash.digest (signatureBefore.transcript ++ signatureMessage.encoded)) signatureBefore.suite.hash)
  handshakeSecret : state.clientHandshakeSecret? = some secret
  retainedCertificates : state.pendingClientCertificates = certificates
  retainedPath : state.pendingVerifiedChain? = some verified

def Peer.query {config : Server.Config} {state : Server.State}
    {policy : Server.ClientAuthPolicy} (peer : Peer config state policy) : SignatureQuery where
  role := .client
  scheme := peer.scheme.signatureScheme
  publicKey := peer.leaf.tbsCertificate.subjectPublicKeyInfo.key
  transcript := peer.signatureBefore.transcript
  signature := peer.verify.signature
  hash := peer.signatureBefore.suite.hash

theorem Peer.accepted {config : Server.Config} {state : Server.State}
    {policy : Server.ClientAuthPolicy} (peer : Peer config state policy) : peer.query.Accepted :=
  client_verification_checks_signed_content peer.scheme peer.leaf.tbsCertificate.subjectPublicKeyInfo
    peer.signatureBefore.transcript peer.verify.signature peer.signatureBefore.suite.hash peer.signatureChecked

private theorem of_signature {config : Server.Config} {state signatureBefore signatureAfter : Server.State}
    {policy : Server.ClientAuthPolicy} {message : Handshake.Message} {secret : ByteArray}
    (history : History (Server.start config) signatureBefore)
    (phase : signatureBefore.phase = .waitingClientFinished)
    (received : signatureBefore.clientCertificateReceived = true)
    (secretPresent : signatureBefore.clientHandshakeSecret? = some secret)
    (checked : SignatureResult signatureBefore message
      (signatureBefore.transcript ++ message.encoded)
      (Server.finishedVerifyData secret (signatureBefore.suite.hash.digest (signatureBefore.transcript ++ message.encoded)) signatureBefore.suite.hash)
      signatureAfter)
    (canonical : Handshake.frame message.msgType message.body = .ok message)
    (retained : view state = view signatureAfter)
    (configured : config.clientAuth = some policy) : Nonempty (Peer config state policy) := by
  cases checked with
  | @checked verify leaf scheme notVerified messageType parsed selected algorithm offered signature =>
    obtain ⟨certificateBefore, certificateAfter, certificateMessage, certificateHistory,
      certificatePhase, notReceived, called, certificateCanonical, certificateView⟩ :=
      history.pending_certificate phase received notVerified
    have sourcePolicy := certificateHistory.configured_policy (by rw [certificatePhase]; decide)
    have result := certificateAccepted_checks called
    cases result with
    | certificate selectedPolicy certificateSecret absent certificateResult =>
      have policyEq := Option.some.inj (selectedPolicy.symm.trans (sourcePolicy.trans configured))
      subst_vars
      cases certificateResult with
      | empty messageType byteLimit certificateParsed countLimit empty optional =>
        have verified := congrArg Server.State.clientAuthenticationComplete certificateView
        change signatureBefore.clientAuthenticationComplete = true at verified
        rw [notVerified] at verified
        cases verified
      | @chain entries certificates verified messageType byteLimit certificateParsed countLimit
          nonempty certificateDecoded compatible validated =>
        have pending := congrArg Server.State.pendingClientCertificates certificateView
        have transcript := congrArg Server.State.transcript certificateView
        have signatureSuite := congrArg Server.State.suite certificateView
        change signatureBefore.pendingClientCertificates = certificates at pending
        have selected' : certificates[0]? = some leaf := by simpa only [pending] using selected
        have size : 0 < certificates.size := by
          by_cases populated : 0 < certificates.size
          · exact populated
          · have zero : certificates.size = 0 := by omega
            have empty : certificates = #[] := Array.eq_empty_of_size_eq_zero zero
            rw [empty] at selected'
            cases selected'
        have first : certificates[0]? = some certificates[0]! := by
          simp only [Array.getElem?_eq_getElem size, getElem!_pos, size]
        have sameLeaf := Option.some.inj (selected'.symm.trans first)
        rw [← sameLeaf] at validated
        have finishedTranscript := congrArg Server.State.transcript retained
        have finishedExpected := congrArg Server.State.expectedClientFinished? retained
        have handshakeSecret := congrArg Server.State.clientHandshakeSecret? retained
        have peer := congrArg Server.State.pendingClientCertificates retained
        have path := congrArg Server.State.pendingVerifiedChain? retained
        have pathSelected := congrArg Server.State.pendingVerifiedChain? certificateView
        have finishedPending := congrArg Server.State.clientApplicationKeys? retained
        have certificatePending := congrArg Server.State.clientApplicationKeys? certificateView
        change state.clientHandshakeSecret? = signatureBefore.clientHandshakeSecret? at handshakeSecret
        change state.pendingClientCertificates = signatureBefore.pendingClientCertificates at peer
        change state.pendingVerifiedChain? = signatureBefore.pendingVerifiedChain? at path
        change signatureBefore.pendingVerifiedChain? = some verified at pathSelected
        change state.clientApplicationKeys? = signatureBefore.clientApplicationKeys? at finishedPending
        change signatureBefore.clientApplicationKeys? = certificateBefore.clientApplicationKeys? at certificatePending
        exact ⟨{
          certificateBefore, certificateMessage, entries, certificates
          signatureBefore, signatureMessage := message, verify, leaf, verified, secret
          certificateHistory, signatureHistory := history
          certificatePhase, certificateUnreceived := notReceived
          certificatePolicy := sourcePolicy.trans configured
          pendingKeys := finishedPending.trans certificatePending
          certificateCanonical, signatureCanonical := canonical
          certificateParsed, certificateDecoded
          leafSelected := selected'
          path := Chain.validate_authenticated_path validated
          signatureParsed := parsed
          scheme, signatureAlgorithm := algorithm, signatureOffered := offered
          signatureChecked := signature
          signatureSuite
          certificateTranscript := transcript
          finishedTranscript, finishedExpected
          handshakeSecret := handshakeSecret.trans secretPresent
          retainedCertificates := peer.trans pending, retainedPath := path.trans pathSelected }⟩
    | signature selectedPolicy secret receivedBefore checked =>
      rw [notReceived] at receivedBefore
      cases receivedBefore

theorem classified_peer {config : Server.Config} {state : Server.State}
    {policy : Server.ClientAuthPolicy} (history : History (Server.start config) state)
    (phase : state.phase = .waitingClientFinished) (configured : config.clientAuth = some policy)
    (received : state.clientCertificateReceived = true)
    (verified : state.clientAuthenticationComplete = true) :
    (policy.required = false ∧ state.pendingClientCertificates = #[]) ∨ Nonempty (Peer config state policy) := by
  obtain ⟨before, after, message, prior, beforePhase, called, canonical, retained⟩ :=
    history.verified_authentication phase received verified
  have sourcePolicy := prior.configured_policy (by rw [beforePhase]; decide)
  cases certificateAccepted_checks called with
  | certificate selectedPolicy secretPresent notReceived checked =>
    have policyEq := Option.some.inj (selectedPolicy.symm.trans (sourcePolicy.trans configured))
    subst_vars
    have pristine := prior.unreceived_fields notReceived
    cases checked with
    | empty messageType byteLimit parsed countLimit empty optional =>
      exact .inl ⟨optional, congrArg Server.State.pendingClientCertificates retained⟩
    | chain messageType byteLimit parsed countLimit nonempty decoded compatible validated =>
      have retainedVerified := congrArg Server.State.clientAuthenticationComplete retained
      change state.clientAuthenticationComplete = before.clientAuthenticationComplete at retainedVerified
      rw [verified, pristine.1] at retainedVerified
      cases retainedVerified
  | signature selectedPolicy secretPresent received checked =>
    exact .inr (of_signature prior beforePhase received secretPresent checked canonical retained configured)

/-- The exact successful Finished transition retained by a connected server. -/
structure Completion (config : Server.Config) (state : Server.State) where
  before : Server.State
  after : Server.State
  message : Handshake.Message
  history : History (Server.start config) before
  phase : before.phase = .waitingClientFinished
  completed : Server.acceptClientFinished before message = .ok after
  canonical : Handshake.frame message.msgType message.body = .ok message
  retained : view state = view after

theorem history_completion {config : Server.Config} {state : Server.State}
    (history : History (Server.start config) state) (connected : state.phase = .connected) :
    Nonempty (Completion config state) := by
  obtain ⟨before, after, message, history, phase, completed, canonical, retained⟩ :=
    history.connected_finished connected
  exact ⟨⟨before, after, message, history, phase, completed, canonical, retained⟩⟩

private theorem finished_retains_certificates {before after : Server.State}
    {message : Handshake.Message} (completed : Server.acceptClientFinished before message = .ok after) :
    after.peerCertificates = before.pendingClientCertificates := by
  cases acceptClientFinished_checks completed
  rfl

private theorem finished_requires_authentication {before after : Server.State}
    {message : Handshake.Message} (completed : Server.acceptClientFinished before message = .ok after)
    (configured : before.clientAuth.isSome = true) :
    before.clientCertificateReceived = true ∧ before.clientAuthenticationComplete = true := by
  cases acceptClientFinished_checks completed with
  | checked parsed expected mac keys checked => exact checked configured

private theorem finished_value {before after : Server.State} {message : Handshake.Message}
    (completed : Server.acceptClientFinished before message = .ok after) :
    ∃ finished expected,
      Handshake.parseFinished message before.suite.hash = .ok finished ∧
      before.expectedClientFinished? = some expected ∧ finished.verifyData = expected := by
  cases acceptClientFinished_checks completed with
  | checked parsed expected mac keys authenticated => exact ⟨_, _, parsed, expected, mac⟩

theorem Completion.retained_certificates {config : Server.Config} {state : Server.State}
    (completion : Completion config state) : state.peerCertificates = completion.before.pendingClientCertificates := by
  have retained := congrArg Server.State.peerCertificates completion.retained
  change state.peerCertificates = completion.after.peerCertificates at retained
  have same := finished_retains_certificates completion.completed
  exact retained.trans same

theorem Completion.classified_peer {config : Server.Config} {state : Server.State}
    (completion : Completion config state) {policy : Server.ClientAuthPolicy}
    (configured : config.clientAuth = some policy) :
    (policy.required = false ∧ state.peerCertificates = #[]) ∨
      Nonempty (Peer config completion.before policy) := by
  have sourcePolicy := completion.history.configured_policy (by rw [completion.phase]; decide)
  have authenticated := finished_requires_authentication completion.completed
    (by rw [sourcePolicy, configured]; rfl)
  rcases ServerEvidence.classified_peer completion.history completion.phase configured
      authenticated.1 authenticated.2 with
    anonymous | peer
  · exact .inl ⟨anonymous.1, completion.retained_certificates.trans anonymous.2⟩
  · exact .inr peer

theorem Completion.required_peer {config : Server.Config} {state : Server.State}
    (completion : Completion config state) {policy : Server.ClientAuthPolicy}
    (configured : config.clientAuth = some policy) (required : policy.required = true) :
    Nonempty (Peer config completion.before policy) := by
  rcases completion.classified_peer configured with anonymous | peer
  · rw [required] at anonymous
    cases anonymous.1
  · exact peer

theorem Completion.unconfigured {config : Server.Config} {state : Server.State}
    (completion : Completion config state) (disabled : config.clientAuth = none) :
    state.peerCertificates = #[] := by
  have phase : completion.before.phase ≠ .connected := by rw [completion.phase]; decide
  have policy := (completion.history.configured_policy phase).trans disabled
  have received := completion.history.no_policy_received phase policy
  exact completion.retained_certificates.trans
    (completion.history.unreceived_fields received).2.1

theorem Completion.finished_bytes {config : Server.Config} {state : Server.State}
    (completion : Completion config state) {policy : Server.ClientAuthPolicy}
    (peer : Peer config completion.before policy) :
    ∃ finished,
      Handshake.parseFinished completion.message completion.before.suite.hash = .ok finished ∧
      finished.verifyData = Server.finishedVerifyData peer.secret
        (peer.signatureBefore.suite.hash.digest (peer.signatureBefore.transcript ++ peer.signatureMessage.encoded)) peer.signatureBefore.suite.hash := by
  obtain ⟨finished, expected, parsed, selected, mac⟩ := finished_value completion.completed
  have same := Option.some.inj (selected.symm.trans peer.finishedExpected)
  exact ⟨finished, parsed, mac.trans same⟩

theorem Peer.decoded_leaf {config : Server.Config} {state : Server.State}
    {policy : Server.ClientAuthPolicy} (peer : Peer config state policy) :
    ∃ entry ∈ peer.entries, Certificate.decode entry.der = .ok peer.leaf ∧
      peer.leaf.encoded = entry.der := by
  obtain ⟨length, entries⟩ := Client.array_mapM_related
    (fun entry : Handshake.CertificateEntry => Certificate.decode entry.der)
    peer.entries peer.certificateDecoded
  have parsedSize : 0 < peer.certificates.size := by
    by_cases populated : 0 < peer.certificates.size
    · exact populated
    · have zero : peer.certificates.size = 0 := by omega
      have empty := Array.eq_empty_of_size_eq_zero zero
      have selected := peer.leafSelected
      rw [empty] at selected
      cases selected
  have sourceSize : 0 < peer.entries.size := by omega
  have leaf := peer.leafSelected
  rw [Array.getElem?_eq_getElem parsedSize] at leaf
  have equal := Option.some.inj leaf
  have decoded := entries 0 sourceSize parsedSize
  rw [equal] at decoded
  exact ⟨peer.entries[0], Array.getElem_mem .., decoded, Certificate.decode_encoded decoded⟩

theorem peer_origin {config : Server.Config} {state : Server.State}
    {policy : Server.ClientAuthPolicy} (peer : Peer config state policy)
    (sources : Sources) (history : List SignatureEmission) (queries : List SignatureQuery)
    (uncompromised : PublicKey → Prop) (owns : Nat → PublicKey → Prop) (principal : Nat)
    (integrity : SignatureIntegrity history queries uncompromised)
    (binding : TranscriptBinding history queries) (queried : peer.query ∈ queries)
    (secret : uncompromised peer.query.publicKey)
    (origins : SigningOrigins sources.Origin history)
    (credentials : ∀ event ∈ history, owns event.principal event.publicKey)
    (identity : ∀ candidate, owns candidate peer.query.publicKey → candidate = principal) :
    PeerOrigin sources history principal peer.query :=
  signature_authenticates_principal integrity binding queried secret peer.accepted
    origins credentials identity

/-- Required client authentication in a complete server run supplies its
selected path and concrete signature query before finite-run origin premises. -/
theorem run_peer_origin {config : Server.Config} {out : Server.Output}
    {operations : List Server.Op}
    (executed : Server.run (Server.start config) operations = .ok out)
    (connected : out.state.phase = .connected) {policy : Server.ClientAuthPolicy}
    (configured : config.clientAuth = some policy) (required : policy.required = true) :
    ∃ completion : Completion config out.state,
      ∃ peer : Peer config completion.before policy,
      (∃ finished, Handshake.parseFinished completion.message completion.before.suite.hash = .ok finished ∧
        finished.verifyData = Server.finishedVerifyData peer.secret
          (peer.signatureBefore.suite.hash.digest (peer.signatureBefore.transcript ++ peer.signatureMessage.encoded)) peer.signatureBefore.suite.hash) ∧
      ∀ (sources : Sources) (history : List SignatureEmission) (queries : List SignatureQuery)
        (uncompromised : PublicKey → Prop) (owns : Nat → PublicKey → Prop) (principal : Nat),
        SignatureIntegrity history queries uncompromised → TranscriptBinding history queries →
        peer.query ∈ queries → uncompromised peer.query.publicKey →
        SigningOrigins sources.Origin history →
        (∀ event ∈ history, owns event.principal event.publicKey) →
        (∀ candidate, owns candidate peer.query.publicKey → candidate = principal) →
        PeerOrigin sources history principal peer.query := by
  obtain ⟨before, after, message, history, phase, completed, canonical, retained⟩ :=
    run_connected_finished executed connected
  let completion : Completion config out.state :=
    ⟨before, after, message, history, phase, completed, canonical, retained⟩
  obtain ⟨peer⟩ := completion.required_peer configured required
  refine ⟨completion, peer, completion.finished_bytes peer, ?_⟩
  intro sources history queries uncompromised owns principal integrity binding queried secret origins credentials identity
  exact peer_origin peer sources history queries uncompromised owns principal
    integrity binding queried secret origins credentials identity

end ServerEvidence

end Tls.Authentication.Peers
