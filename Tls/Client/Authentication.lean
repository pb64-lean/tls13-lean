module

public import Tls.Client.Laws
public import Tls.Client.StartSource
public import Tls.Client.CertificateLaws
public import Tls.Authentication.Bytes
import all Tls.Client
import all Tls.Client.Laws
import all Tls.Client.CertificateLaws
import all Tls.Handshake

set_option backward.do.legacy true

public section

namespace Tls.Client

/-- The handshake fields retained by authentication evidence. Record cursors,
traffic counters, and closure flags have their own operational histories. -/
def authenticationView (state : State) : State :=
  { state with
    decoder := {}
    handshakeBuffer := {}
    readKeys? := none
    writeKeys? := none
    exporterMasterSecret? := none
    resumptionMasterSecret? := none
    receivedTickets := #[]
    sendingKeyUpdates := 0
    peerKeyUpdatePending := false
    compatibilityCCS := 0
    userCanceledAlerts := 0
    consecutiveKeyUpdates := 0
    consecutiveEmptyRecords := 0
    localClosed := false
    peerClosed := false
    fatalClosed := false }

/-- The configured validation checks over the certificates selected from the
server's Certificate message. An absent policy supplies no trust assertion. -/
def PeerPolicyAccepted (policy : Option PeerAuthPolicy)
    (certificates : Array TLS13.X509.Certificate) : Prop :=
  ∀ configured, policy = some configured →
    ∃ leaf verified,
      certificates[0]? = some leaf ∧
      TLS13.X509.Chain.validate configured.now leaf
        (certificates.extract 1 certificates.size) configured.trustStore
        10 128 .serverAuth configured.requireExplicitPurpose = .ok verified ∧
      TLS13.X509.Hostname.verifyHostname configured.hostname verified.leaf = .ok ()

/-- Every retained certificate was decoded by the executable certificate
decoder, in the wire order selected by the handshake parser. -/
def CertificateDecoded (message : Handshake.Message)
    (certificate : Handshake.Certificate)
    (parsed : Array TLS13.X509.Certificate) : Prop :=
  Handshake.parseCertificate message = .ok certificate ∧
  certificate.entries.mapM (fun entry => decodeCertificate entry.der) = .ok parsed

/-- The exact CertificateVerify checks, including algorithm compatibility and
the digest of the pre-message transcript. -/
def ServerSignatureAccepted (state : State) (message : Handshake.Message) : Prop :=
  ∃ verify scheme key,
    Handshake.parseCertificateVerify message = .ok verify ∧
    certificateVerifyScheme? verify.algorithm = some scheme ∧
    state.leafPublicKey? = some key ∧
    TLS13.X509.Signature.certificateVerifySchemeCompatible scheme key = true ∧
    TLS13.X509.Signature.verifyServerCertificateVerify scheme key
      (state.suite.hash.digest state.transcript) verify.signature state.suite.hash = true

/-- Source-level authentication history. Administrative state changes retain
all handshake fields; the other constructors record successful executable
handshake transitions and their byte-level checks. -/
inductive AuthenticationHistory (config : Config) : State → Prop where
  | start {out : Output} : Client.start config = .ok out →
      AuthenticationHistory config out.state
  | administrative {state next : State} : AuthenticationHistory config state →
      authenticationView next = authenticationView state →
      next.readKeys? = state.readKeys? →
      AuthenticationHistory config next
  | opened {state : State} {keys nextKeys : Record.TrafficKeys}
      {record : Record.RawRecord} {plaintext : Record.Plaintext} :
      AuthenticationHistory config state → state.readKeys? = some keys →
      Record.«open» keys record = .ok (nextKeys, plaintext) →
      AuthenticationHistory config { state with readKeys? := some nextKeys }
  | keyUpdate {state next : State} {message : Handshake.Message} {wire : ByteArray} :
      AuthenticationHistory config state → state.phase = .connected →
      acceptKeyUpdate state message = .ok (next, wire) →
      Handshake.frame message.msgType message.body = .ok message →
      AuthenticationHistory config next
  | retry {state next : State} {message : Handshake.Message} {wire : ByteArray} :
      AuthenticationHistory config state →
      acceptHelloRetryRequest state message = .ok (next, wire) →
      Handshake.frame message.msgType message.body = .ok message → AuthenticationHistory config next
  | hello {state next : State} {message : Handshake.Message} :
      AuthenticationHistory config state →
      acceptServerHello state message = .ok next →
      Handshake.frame message.msgType message.body = .ok message → AuthenticationHistory config next
  | extensions {state : State} {message : Handshake.Message}
      {extensions : Handshake.EncryptedExtensions} {alpn : Option String} :
      AuthenticationHistory config state → state.phase = .waitingEncryptedExtensions →
      Handshake.parseEncryptedExtensions message = .ok extensions →
      Handshake.selectedAlpnProtocol extensions = .ok alpn →
      Handshake.frame message.msgType message.body = .ok message →
      AuthenticationHistory config
        { state with
          phase := if state.resumed then .waitingServerFinished else .waitingCertificate
          alpnSelected := alpn
          transcript := state.transcript ++ message.encoded }
  | request {state : State} {message : Handshake.Message}
      {request : Handshake.CertificateRequest} :
      AuthenticationHistory config state → state.phase = .waitingCertificate →
      Handshake.parseCertificateRequest message = .ok request →
      Handshake.frame message.msgType message.body = .ok message →
      AuthenticationHistory config { state with
        phase := .waitingCertificate
        certificateRequested := true
        clientSignatureAlgorithms := requestedAlgorithms state request
        transcript := state.transcript ++ message.encoded }
  | certificate {state : State} {message : Handshake.Message}
      {certificate : Handshake.Certificate} {parsed : Array TLS13.X509.Certificate} :
      AuthenticationHistory config state → state.phase = .waitingCertificate →
      CertificateDecoded message certificate parsed →
      Handshake.frame message.msgType message.body = .ok message →
      AuthenticationHistory config { state with
        phase := .waitingCertificateVerify
        leafCertificate? := some certificate.leafDer
        peerCertificates := parsed
        leafPublicKey? := some parsed[0]!.tbsCertificate.subjectPublicKeyInfo
        transcript := state.transcript ++ message.encoded }
  | signature {state : State} {message : Handshake.Message} :
      AuthenticationHistory config state → state.phase = .waitingCertificateVerify →
      ServerSignatureAccepted state message →
      Handshake.frame message.msgType message.body = .ok message →
      AuthenticationHistory config { state with
        phase := .waitingServerFinished
        leafPublicKey? := none
        transcript := state.transcript ++ message.encoded }
  | finished {state next : State} {message : Handshake.Message} {wire : ByteArray} :
      AuthenticationHistory config state → state.phase = .waitingServerFinished →
      completeServerHandshake state message = .ok (next, wire) →
      Handshake.frame message.msgType message.body = .ok message →
      AuthenticationHistory config next

theorem VerifiedPeerPath.accepted {policy : Option PeerAuthPolicy}
    {certificates : Array TLS13.X509.Certificate}
    {path : Option TLS13.X509.Chain.VerifiedChain}
    (published : VerifiedPeerPath policy certificates path) :
    PeerPolicyAccepted policy certificates := by
  intro configured selected
  rw [selected] at published
  obtain ⟨leaf, verified, first, validated, hostname, _⟩ := published
  exact ⟨leaf, verified, first, validated, hostname⟩

/-- A completed server handshake has performed the configured chain, purpose,
and hostname checks, before any client certificate is emitted. -/
theorem completeServerHandshake_policy {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : completeServerHandshake state message = .ok (next, wire)) :
    PeerPolicyAccepted state.peerAuth state.peerCertificates :=
  (completeServerHandshake_verifiedChain h).1.accepted

private theorem sendKeyUpdateResponse_authenticationView {state next : State}
    {wire : ByteArray} (h : sendKeyUpdateResponse state = .ok (next, wire)) :
    authenticationView next = authenticationView state := by
  unfold sendKeyUpdateResponse at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h
    obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    cases h
    rfl
  · cases h
    rfl

private theorem acceptKeyUpdate_authenticationView {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    authenticationView next = authenticationView state := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · cases h; rfl
  · simp only [] at h
    split at h
    · cases h; rfl
    · have result := sendKeyUpdateResponse_authenticationView h
      exact result

private theorem processAlert_authenticationView {state next : State}
    {fragment wire : ByteArray} {during : Bool}
    (h : processAlert state fragment during = .ok (next, wire)) :
    authenticationView next = authenticationView state ∧ next.readKeys? = state.readKeys? := by
  unfold processAlert at h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩
    · cases h

private theorem feedPlaintextHandshake_authentication {config : Config}
    {state next : State} {fragment wire : ByteArray}
    (h : feedPlaintextHandshake state fragment = .ok (next, wire))
    (history : AuthenticationHistory config state) : AuthenticationHistory config next := by
  rcases feedPlaintextHandshake_cases h with ⟨rfl, _⟩ | ⟨_, framed, retry | ⟨hello, _⟩⟩
  · exact .administrative history rfl rfl
  · exact .retry history retry framed
  · exact .hello history hello framed

/-- A byte-exact match recovers the same string as the UTF-8 compatibility API. -/
private theorem checkSelectedAlpn_ok {state : State} {ee : Handshake.EncryptedExtensions}
    {alpn : Option String} (h : checkSelectedAlpn state ee = .ok alpn) :
    Handshake.selectedAlpnProtocol ee = .ok alpn := by
  unfold checkSelectedAlpn at h
  obtain ⟨selected, parsed, h⟩ := except_bind_ok_inv h
  unfold Handshake.selectedAlpnProtocol
  rw [liftHandshake_ok parsed]
  cases selected with
  | none =>
    obtain ⟨_, h⟩ := if_throw_ok h
    cases h
    rfl
  | some bytes =>
    dsimp only at h
    split at h
    · rename_i matched found
      cases h
      have matchesBytes := Array.find?_some found
      have same : matched.toUTF8 = bytes := ByteArray.ext (eq_of_beq matchesBytes)
      have decoded : String.fromUTF8? matched.toUTF8 = some matched := by
        rw [String.toUTF8_eq_toByteArray, String.fromUTF8?, dite_eq_left matched.isValidUTF8]
        rfl
      simp only [← same, bind, Except.bind, decoded]
      rfl
    · cases h

private theorem processHandshakeBuffer_authentication {config : Config}
    {state next : State} {wire : ByteArray}
    (h : processHandshakeBuffer state = .ok (next, wire))
    (history : AuthenticationHistory config state) : AuthenticationHistory config next := by
  unfold processHandshakeBuffer at h
  split at h
  · cases h
  · cases h; exact history
  · rename_i message rest htake
    have canonical := Handshake.takeMessage?_canonical (takeHandshake?_ok htake)
    have hsize : rest.size < state.handshakeBuffer.front.size := takeHandshake?_size htake
    have adjusted : AuthenticationHistory config
        { state with handshakeBuffer := {front := rest} } := .administrative history rfl rfl
    simp only [pure_bind] at h
    split at h
    · cases h
    · cases h
    · rename_i phase
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨extensions, he, h⟩ := except_bind_ok_inv h
      obtain ⟨alpn, ha, h⟩ := except_bind_ok_inv h
      have advanced := AuthenticationHistory.extensions adjusted phase
        (Handshake.parseEncryptedExtensions_of_detailed
          (Handshake.parseEncryptedExtensionsDetailed_of_offer (liftServerHandshake_ok he)))
        (checkSelectedAlpn_ok ha) canonical
      exact processHandshakeBuffer_authentication h advanced
    · rename_i phase
      split at h
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨request, hr, h⟩ := except_bind_ok_inv h
        have advanced := AuthenticationHistory.request adjusted phase
          (Handshake.parseCertificateRequest_of_detailed (liftServerHandshake_ok hr)) canonical
        exact processHandshakeBuffer_authentication h advanced
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨certificate, hc, h⟩ := except_bind_ok_inv h
        obtain ⟨parsed, hp, h⟩ := except_bind_ok_inv h
        have advanced := AuthenticationHistory.certificate adjusted phase
          (message := message) ⟨Handshake.parseCertificate_of_bounded (liftServerHandshake_ok hc), hp⟩ canonical
        exact processHandshakeBuffer_authentication h advanced
    · rename_i phase
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨verify, hv, h⟩ := except_bind_ok_inv h
      split at h
      · rename_i scheme hs
        obtain ⟨key, hk, h⟩ := except_bind_ok_inv h
        obtain ⟨hc, h⟩ := unless_ok h
        obtain ⟨hvf, h⟩ := unless_ok h
        have keySelected : state.leafPublicKey? = some key := by
          unfold requireLeafPublicKey at hk
          split at hk
          · cases hk; assumption
          · cases hk
        have advanced := AuthenticationHistory.signature adjusted phase
          (message := message)
          ⟨verify, scheme, key, liftHandshake_ok hv, hs, keySelected, hc, hvf⟩ canonical
        exact processHandshakeBuffer_authentication h advanced
      · cases h
    · rename_i phase
      obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨_, h⟩ := unless_ok h
      exact .finished adjusted phase h canonical
    · rename_i phase
      split at h
      · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        exact processHandshakeBuffer_authentication h (.administrative adjusted rfl rfl)
      · split at h
        · obtain ⟨_, h⟩ := unless_ok h
          split at h
          · cases h
          · rename_i stateK wireK hacc
            split at h
            · cases h
            · rename_i stateF moreWire hnext
              have hbuf : stateK.handshakeBuffer.front.size < state.handshakeBuffer.front.size := by
                rw [acceptKeyUpdate_buffered hacc]; exact hsize
              have result := processHandshakeBuffer_authentication hnext
                (.keyUpdate adjusted phase hacc canonical)
              cases h
              exact result
        · cases h
  termination_by state.handshakeBuffer.front.size
  decreasing_by all_goals first | exact hsize | exact hbuf

private theorem processProtectedRecord_authentication {config : Config}
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire))
    (history : AuthenticationHistory config state) : AuthenticationHistory config next := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
  obtain ⟨⟨nextReadKeys, plaintext⟩, ho, h⟩ := except_bind_ok_inv h
  have advanced : AuthenticationHistory config { state with readKeys? := some nextReadKeys } :=
    .opened history (requireReadKeys_ok hk) (liftRecord_ok ho)
  split at h
  · split at h
    · cases h; exact advanced
    · split at h
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := if_throw_ok h
        cases h; exact .administrative advanced rfl rfl
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨⟨_, _⟩, hp, h⟩ := except_bind_ok_inv h
        cases h
        exact processHandshakeBuffer_authentication hp (.administrative advanced rfl rfl)
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨⟨_, _⟩, hp, h⟩ := except_bind_ok_inv h
        cases h
        exact .administrative advanced (processAlert_authenticationView hp).1
          (processAlert_authenticationView hp).2
      · cases h
  · split at h
    · obtain ⟨_, h⟩ := if_throw_ok h
      obtain ⟨⟨_, _⟩, hp, h⟩ := except_bind_ok_inv h
      cases h
      exact processHandshakeBuffer_authentication hp (.administrative advanced rfl rfl)
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨⟨_, _⟩, hp, h⟩ := except_bind_ok_inv h
      cases h
      exact .administrative advanced (processAlert_authenticationView hp).1
        (processAlert_authenticationView hp).2
    · cases h

private theorem processRecord_authentication {config : Config}
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (history : AuthenticationHistory config state) : AuthenticationHistory config next := by
  unfold processRecord at h
  simp only [pure_bind] at h
  split at h <;> split at h <;>
    first
      | (obtain ⟨_, h⟩ := unless_ok h; cases h; exact .administrative history rfl rfl)
      | (obtain ⟨⟨_, _⟩, hp, h⟩ := except_bind_ok_inv h
         cases h
         exact feedPlaintextHandshake_authentication hp history)
      | (obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨⟨_, _⟩, hp, h⟩ := except_bind_ok_inv h
         cases h
         exact .administrative history (processAlert_authenticationView hp).1
           (processAlert_authenticationView hp).2)
      | exact processProtectedRecord_authentication h history
      | cases h

private theorem processRecords_authentication {config : Config}
    {records : List Record.RawRecord} :
    ∀ {state : State} {plain wire : ByteArray} {out : Output},
      processRecords state records plain wire = .ok out →
      AuthenticationHistory config state → AuthenticationHistory config out.state := by
  induction records with
  | nil => intro state plain wire out h history; cases h; exact history
  | cons record rest ih =>
    intro state plain wire out h history
    unfold processRecords at h
    split at h
    · cases h; exact history
    · split at h
      · cases h
      · rename_i next cleartext outbound hp
        exact ih h (processRecord_authentication hp history)

/-- Arbitrary transport fragmentation preserves the source authentication
history, including KeyUpdate and close_notify processing. -/
theorem feedWithFailure_authentication {config : Config}
    {state : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure state chunk = .ok out)
    (history : AuthenticationHistory config state) : AuthenticationHistory config out.state := by
  obtain ⟨_, _, hp⟩ := feedWithFailure_ok h
  exact processRecords_authentication hp (.administrative history rfl rfl)

theorem feed_authentication {config : Config}
    {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out)
    (history : AuthenticationHistory config state) : AuthenticationHistory config out.state := by
  unfold feed at h
  split at h
  · rename_i output hf
    cases h
    exact feedWithFailure_authentication hf history
  · cases h

private theorem sealApplication_authenticationView {state : State}
    {plain : ByteArray} {out : Output} (h : sealApplication state plain = .ok out) :
    authenticationView out.state = authenticationView state ∧
      out.state.readKeys? = state.readKeys? := by
  unfold sealApplication at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h; exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h
        cases h; exact ⟨rfl, rfl⟩
  · cases h

private theorem closeNotify_authenticationView {state : State} {out : Output}
    (h : closeNotify state = .ok out) :
    authenticationView out.state = authenticationView state ∧
      out.state.readKeys? = state.readKeys? := by
  unfold closeNotify at h
  obtain ⟨_, h⟩ := if_throw_ok h
  simp only [pure_bind] at h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨⟨_, _⟩, hp, h⟩ := except_bind_ok_inv h
  cases h
  unfold emitCloseNotify at hp
  split at hp
  · cases hp; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, hp⟩ := except_bind_ok_inv hp
    obtain ⟨⟨_, _⟩, _, hp⟩ := except_bind_ok_inv hp
    cases hp; exact ⟨rfl, rfl⟩

theorem step_authentication {config : Config}
    {state : State} {op : Op} {out : Output} (h : step state op = .ok out)
    (history : AuthenticationHistory config state) : Ending (AuthenticationHistory config) out.state := by
  cases op with
  | feed chunk => exact Ending.keep (feed_authentication h history)
  | send plaintext =>
      apply Ending.keep
      exact .administrative history (sealApplication_authenticationView h).1
        (sealApplication_authenticationView h).2
  | close =>
      apply Ending.keep
      exact .administrative history (closeNotify_authenticationView h).1
        (closeNotify_authenticationView h).2
  | requestKeyUpdate peer =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, eq, _⟩ := requestKeyUpdate_epoch
        (state := state) (peer := peer) h
      rw [eq]
      apply Ending.keep
      exact .administrative history rfl rfl
  | fatalAlert description =>
      exact ⟨state, history, .inr (sealFatalAlert_terminated h)⟩

theorem run_authentication {config : Config} {ops : List Op} :
    ∀ {state : State} {out : Output}, run state ops = .ok out →
      AuthenticationHistory config state → Ending (AuthenticationHistory config) out.state := by
  induction ops with
  | nil => intro state out h history; cases h; exact Ending.keep history
  | cons op rest ih =>
    intro state out h history
    unfold run at h
    split at h
    · cases h
    · rename_i first hs
      split at h
      · cases h
      · rename_i final hr
        obtain ⟨last, previous, eq⟩ := step_authentication hs history
        rcases eq with live | terminal
        · subst last
          have result := ih hr previous
          cases h
          exact result
        · rw [terminal] at hr
          obtain ⟨rfl, rfl⟩ := run_after_terminate hr
          cases h
          exact ⟨last, previous, .inr rfl⟩

/-- Every successful execution from start has a source authentication history;
the input operations and their transport chunks are unrestricted. -/
theorem start_run_authentication {config : Config} {initial out : Output}
    {ops : List Op} (started : start config = .ok initial)
    (executed : run initial.state ops = .ok out) :
    Ending (AuthenticationHistory config) out.state :=
  run_authentication executed (.start started)

private theorem acceptServerHello_authentication_phase {state next : State}
    {message : Handshake.Message} (h : acceptServerHello state message = .ok next) :
    next.phase = .waitingEncryptedExtensions ∧
      (next.peerAuth = state.peerAuth ∧ next.verifiedPeerChain? = state.verifiedPeerChain?) ∧
      state.phase.awaitingHello = true := by
  unfold acceptServerHello at h
  simp only [pure_bind] at h
  obtain ⟨phase, h⟩ := unless_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨_, h⟩ := unless_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    cases h
    exact ⟨rfl, ⟨rfl, rfl⟩, phase⟩
  · cases h


theorem acceptServerHello_resumed {state next : State} {message : Handshake.Message}
    {hello : Handshake.ServerHello} (accepted : acceptServerHello state message = .ok next)
    (parsed : Handshake.parseServerHello message = .ok hello) :
    next.resumed = (state.selectedPSK hello).isSome := by
  unfold acceptServerHello at accepted
  simp only [pure_bind] at accepted
  obtain ⟨_, accepted⟩ := unless_ok accepted
  obtain ⟨_, called, accepted⟩ := except_bind_ok_inv accepted
  cases Except.ok.inj (parsed.symm.trans
    (Handshake.parseServerHello_of_detailed (liftServerHandshake_ok called)))
  obtain ⟨_, _, accepted⟩ := except_bind_ok_inv accepted
  split at accepted
  · obtain ⟨_, _, accepted⟩ := except_bind_ok_inv accepted
    obtain ⟨_, accepted⟩ := unless_ok accepted
    obtain ⟨_, _, accepted⟩ := except_bind_ok_inv accepted
    obtain ⟨_, _, accepted⟩ := except_bind_ok_inv accepted
    cases accepted; rfl
  · cases accepted

/-- The certificate parsing step that selected this state's credentials. -/
def CertificateSelection (config : Config) (state : State) : Prop :=
  ∃ before message certificate parsed,
    AuthenticationHistory config before ∧ before.phase = .waitingCertificate ∧
    CertificateDecoded message certificate parsed ∧
    Handshake.frame message.msgType message.body = .ok message ∧
    authenticationView state = authenticationView { before with
      phase := .waitingCertificateVerify
      transcript := before.transcript ++ message.encoded
      leafCertificate? := some certificate.leafDer
      peerCertificates := parsed
      leafPublicKey? := some parsed[0]!.tbsCertificate.subjectPublicKeyInfo }

/-- The CertificateVerify step that advanced this handshake to Finished. -/
def SignatureSelection (config : Config) (state : State) : Prop :=
  ∃ before message,
    AuthenticationHistory config before ∧ before.phase = .waitingCertificateVerify ∧
    ServerSignatureAccepted before message ∧
    Handshake.frame message.msgType message.body = .ok message ∧
    authenticationView state = authenticationView { before with
      phase := .waitingServerFinished
      transcript := before.transcript ++ message.encoded
      leafPublicKey? := none }

/-- The successful Finished transition for an established connection. -/
def CompletionSelection (config : Config) (state : State) : Prop :=
  ∃ before message next wire,
    AuthenticationHistory config before ∧ before.phase = .waitingServerFinished ∧
    completeServerHandshake before message = .ok (next, wire) ∧
    Handshake.frame message.msgType message.body = .ok message ∧
    authenticationView state = authenticationView next

private def AuthenticationSnapshot (config : Config) (state : State) : Prop :=
  (state.phase = .waitingCertificateVerify → CertificateSelection config state) ∧
  (state.phase = .waitingServerFinished → state.resumed = false → SignatureSelection config state) ∧
  (state.phase = .connected → CompletionSelection config state)

private theorem snapshot_transfer {config : Config} {state next : State}
    (snapshot : AuthenticationSnapshot config state)
    (same : authenticationView next = authenticationView state) :
    AuthenticationSnapshot config next := by
  have phase := congrArg State.phase same
  change next.phase = state.phase at phase
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    obtain ⟨before, message, certificate, parsed, history, hp, hd, framed, hv⟩ :=
      snapshot.1 (phase.symm.trans hc)
    exact ⟨before, message, certificate, parsed, history, hp, hd, framed, same.trans hv⟩
  · intro hc full
    obtain ⟨before, message, history, hp, hs, framed, hv⟩ :=
      snapshot.2.1 (phase.symm.trans hc) ((congrArg State.resumed same).symm.trans full)
    exact ⟨before, message, history, hp, hs, framed, same.trans hv⟩
  · intro hc
    obtain ⟨before, message, completed, wire, history, hp, hs, framed, hv⟩ :=
      snapshot.2.2 (phase.symm.trans hc)
    exact ⟨before, message, completed, wire, history, hp, hs, framed, same.trans hv⟩

private theorem history_snapshot {config : Config} {state : State}
    (history : AuthenticationHistory config state) : AuthenticationSnapshot config state := by
  induction history with
  | start started =>
      have phase := start_phase started
      exact ⟨(by intro h; rw [phase] at h; cases h),
        (by intro h; rw [phase] at h; cases h),
        (by intro h; rw [phase] at h; cases h)⟩
  | administrative _ same _ ih => exact snapshot_transfer ih same
  | opened _ _ _ ih => exact snapshot_transfer ih rfl
  | keyUpdate _ _ updated _ ih =>
      exact snapshot_transfer ih (acceptKeyUpdate_authenticationView updated)
  | retry _ accepted _ _ =>
      obtain ⟨step⟩ := retryResult accepted
      rw [step.updated]
      exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | hello _ accepted _ _ =>
      have phase := (acceptServerHello_authentication_phase accepted).1
      exact ⟨(by intro h; rw [phase] at h; cases h),
        (by intro h; rw [phase] at h; cases h),
        (by intro h; rw [phase] at h; cases h)⟩
  | @extensions before _ _ _ _ _ _ _ _ _ =>
      cases before.resumed <;> simp [AuthenticationSnapshot]
  | request => exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | certificate prior phase decoded framed _ =>
      exact ⟨fun _ => ⟨_, _, _, _, prior, phase, decoded, framed, rfl⟩,
        (by intro h; cases h), (by intro h; cases h)⟩
  | signature prior phase accepted framed _ =>
      exact ⟨(by intro h; cases h),
        (fun _ _ => ⟨_, _, prior, phase, accepted, framed, rfl⟩), (by intro h; cases h)⟩
  | finished prior phase accepted framed _ =>
      have connected := completeServerHandshake_phase accepted
      exact ⟨(by intro h; rw [connected] at h; cases h),
        (by intro h; rw [connected] at h; cases h),
        fun _ => ⟨_, _, _, _, prior, phase, accepted, framed, rfl⟩⟩

/-- A reachable connected state has a specific, successful Finished transition
whose preceding state is reached through the same authentication history. -/
theorem AuthenticationHistory.connected_completion {config : Config} {state : State}
    (history : AuthenticationHistory config state) (connected : state.phase = .connected) :
    CompletionSelection config state :=
  (history_snapshot history).2.2 connected

theorem AuthenticationHistory.finished_signature {config : Config} {state : State}
    (history : AuthenticationHistory config state)
    (phase : state.phase = .waitingServerFinished) (full : state.resumed = false) :
    SignatureSelection config state :=
  (history_snapshot history).2.1 phase full

theorem AuthenticationHistory.signature_certificate {config : Config} {state : State}
    (history : AuthenticationHistory config state)
    (phase : state.phase = .waitingCertificateVerify) : CertificateSelection config state :=
  (history_snapshot history).1 phase

private theorem start_peerAuth {config : Config} {out : Output}
    (h : start config = .ok out) :
    out.state.peerAuth = config.peerAuth ∧ out.state.verifiedPeerChain? = none := by
  unfold start at h
  simp only [pure_bind] at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, h⟩ := unless_ok h
  obtain ⟨_, h⟩ := unless_ok h
  split at h <;>
    first
      | (obtain ⟨_, h⟩ := unless_ok h
         split at h <;>
           first
             | cases h
             | (obtain ⟨_, h⟩ := unless_ok h
                split at h <;>
                  first
                    | (obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                       obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                       obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                       obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                       obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                       cases h; exact ⟨rfl, rfl⟩)
                    | (split at h <;>
                        first
                          | cases h
                          | (obtain ⟨_, h⟩ := unless_ok h
                             obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                             obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                             obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                             obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                             obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                             cases h; exact ⟨rfl, rfl⟩))))
      | (split at h <;>
          first
            | cases h
            | (obtain ⟨_, h⟩ := unless_ok h
               split at h <;>
                 first
                   | (obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                      obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                      cases h; exact ⟨rfl, rfl⟩)
                   | (split at h <;>
                       first
                         | cases h
                         | (obtain ⟨_, h⟩ := unless_ok h
                            obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                            obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                            obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                            obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                            obtain ⟨_, _, h⟩ := except_bind_ok_inv h
                            cases h; exact ⟨rfl, rfl⟩))))

/-- The configured policy remains fixed and the trust result is absent
through every unfinished handshake, including retries and fragmented records. -/
theorem AuthenticationHistory.before_finished {config : Config} {state : State}
    (history : AuthenticationHistory config state) (unfinished : state.phase ≠ .connected) :
    state.peerAuth = config.peerAuth ∧ state.verifiedPeerChain? = none := by
  induction history with
  | start started => exact start_peerAuth started
  | administrative prior same _ ih =>
      have phase := congrArg State.phase same
      have policy := congrArg State.peerAuth same
      have path := congrArg State.verifiedPeerChain? same
      obtain ⟨original, absent⟩ := ih (fun connected => unfinished (phase.trans connected))
      exact ⟨policy.trans original, path.trans absent⟩
  | opened prior _ _ ih => exact ih unfinished
  | keyUpdate prior connected updated _ ih =>
      have same := congrArg State.phase (acceptKeyUpdate_authenticationView updated)
      exact False.elim (unfinished (same.trans connected))
  | retry prior accepted _ ih =>
      obtain ⟨step⟩ := retryResult accepted
      rw [step.updated]
      exact ih (by rw [step.initial]; decide)
  | hello prior accepted _ ih =>
      obtain ⟨_, same, phase⟩ := acceptServerHello_authentication_phase accepted
      obtain ⟨original, absent⟩ := ih (by intro done; rw [done] at phase; cases phase)
      exact ⟨same.1.trans original, same.2.trans absent⟩
  | extensions prior phase _ _ _ ih => exact ih (by rw [phase]; decide)
  | request prior phase _ _ ih => exact ih (by rw [phase]; decide)
  | certificate prior phase _ _ ih => exact ih (by rw [phase]; decide)
  | signature prior phase _ _ ih => exact ih (by rw [phase]; decide)
  | finished prior _ accepted _ _ =>
      exact False.elim (unfinished (completeServerHandshake_phase accepted))

theorem AuthenticationHistory.policy {config : Config} {state : State}
    (history : AuthenticationHistory config state) (unfinished : state.phase ≠ .connected) :
    state.peerAuth = config.peerAuth := (history.before_finished unfinished).1

/-- Concatenation of complete, framed handshake messages in transcript order. -/
def transcriptMessages (messages : List Handshake.Message) : ByteArray :=
  messages.foldr (fun message bytes => message.encoded ++ bytes) ByteArray.empty

theorem transcriptMessages_append (first second : List Handshake.Message) :
    transcriptMessages (first ++ second) = transcriptMessages first ++ transcriptMessages second := by
  induction first with
  | nil => simp [transcriptMessages]
  | cons head rest ih =>
    simp only [List.cons_append, transcriptMessages, List.foldr_cons] at *
    rw [ih, ByteArray.append_assoc]

/-- The successful ServerHello operation that installed the handshake secrets
still used by an unfinished authenticated handshake. -/
def HelloSelection (config : Config) (state : State) : Prop :=
  ∃ before message next,
    AuthenticationHistory config before ∧
    acceptServerHello before message = .ok next ∧
    Handshake.frame message.msgType message.body = .ok message ∧
    state.handshakeSecret? = next.handshakeSecret? ∧
    state.clientHandshakeTrafficSecret? = next.clientHandshakeTrafficSecret? ∧
    state.serverHandshakeTrafficSecret? = next.serverHandshakeTrafficSecret? ∧
    state.suite = next.suite ∧ state.resumed = next.resumed ∧
    ∃ following : List Handshake.Message,
      (∀ message ∈ following, Handshake.frame message.msgType message.body = .ok message) ∧
      state.transcript = next.transcript ++ transcriptMessages following

private theorem HelloSelection.append {config : Config} {state next : State}
    {message : Handshake.Message} (selection : HelloSelection config state)
    (handshake : next.handshakeSecret? = state.handshakeSecret?)
    (client : next.clientHandshakeTrafficSecret? = state.clientHandshakeTrafficSecret?)
    (server : next.serverHandshakeTrafficSecret? = state.serverHandshakeTrafficSecret?)
    (suite : next.suite = state.suite) (mode : next.resumed = state.resumed)
    (transcript : next.transcript = state.transcript ++ message.encoded)
    (canonical : Handshake.frame message.msgType message.body = .ok message) :
    HelloSelection config next := by
  obtain ⟨before, hello, after, history, accepted, framed, hs, hc, hv, suites, resumed,
    following, canonicalFollowing, bytes⟩ := selection
  refine ⟨before, hello, after, history, accepted, framed, handshake.trans hs,
    client.trans hc, server.trans hv, suite.trans suites, mode.trans resumed, following ++ [message], ?_, ?_⟩
  · intro candidate member
    rcases List.mem_append.mp member with previous | last
    · exact canonicalFollowing candidate previous
    · have equal : candidate = message := by simpa using last
      simpa only [equal] using canonical
  · rw [transcript, bytes, transcriptMessages_append]
    simp only [transcriptMessages, List.foldr_cons, List.foldr_nil, ByteArray.append_empty]
    exact ByteArray.append_assoc

theorem AuthenticationHistory.hello_selection {config : Config} {state : State}
    (history : AuthenticationHistory config state)
    (started : state.phase.awaitingHello = false) (unfinished : state.phase ≠ .connected) :
    HelloSelection config state := by
  induction history with
  | start accepted => rw [start_phase accepted] at started; cases started
  | administrative prior same _ ih =>
      have phase := congrArg State.phase same
      obtain ⟨before, message, next, history, accepted, framed, hs, hc, hv, suites, resumed,
        following, canonical, bytes⟩ :=
        ih ((congrArg Phase.awaitingHello phase).symm.trans started) (fun hp => unfinished (phase.trans hp))
      exact ⟨before, message, next, history, accepted, framed,
        (congrArg State.handshakeSecret? same).trans hs,
        (congrArg State.clientHandshakeTrafficSecret? same).trans hc,
        (congrArg State.serverHandshakeTrafficSecret? same).trans hv,
        (congrArg State.suite same).trans suites, (congrArg State.resumed same).trans resumed,
        following, canonical, (congrArg State.transcript same).trans bytes⟩
  | opened prior _ _ ih => exact ih started unfinished
  | keyUpdate prior phase accepted _ ih =>
      have same := congrArg State.phase (acceptKeyUpdate_authenticationView accepted)
      exact False.elim (unfinished (same.trans phase))
  | retry prior accepted framed ih =>
      obtain ⟨step⟩ := retryResult accepted
      rw [step.updated] at started
      cases started
  | hello prior accepted framed ih =>
      exact ⟨_, _, _, prior, accepted, framed, rfl, rfl, rfl, rfl, rfl, [], by simp,
        (ByteArray.append_empty).symm⟩
  | extensions prior phase _ _ framed ih =>
      exact (ih (by rw [phase]; decide) (by rw [phase]; decide)).append rfl rfl rfl rfl rfl rfl framed
  | request prior phase _ framed ih =>
      exact (ih (by rw [phase]; decide) (by rw [phase]; decide)).append rfl rfl rfl rfl rfl rfl framed
  | certificate prior phase _ framed ih =>
      exact (ih (by rw [phase]; decide) (by rw [phase]; decide)).append rfl rfl rfl rfl rfl rfl framed
  | signature prior phase _ framed ih =>
      exact (ih (by rw [phase]; decide) (by rw [phase]; decide)).append rfl rfl rfl rfl rfl rfl framed
  | finished prior phase accepted _ ih =>
      exact False.elim (unfinished (completeServerHandshake_phase accepted))

/-- Before accepting ServerHello, the exact ClientHello transcript, ephemeral
scalars, advertised negotiation parameters, and credentials are those returned
by start for this configuration. -/
theorem AuthenticationHistory.waiting_hello_origin {config : Config} {state : State}
    (history : AuthenticationHistory config state) (waiting : state.phase = .waitingServerHello) :
    ∃ initial : Output, Client.start config = .ok initial ∧
      authenticationView state = authenticationView initial.state := by
  induction history with
  | start accepted => exact ⟨_, accepted, rfl⟩
  | administrative prior same _ ih =>
      have phase := congrArg State.phase same
      obtain ⟨initial, accepted, retained⟩ := ih (phase.symm.trans waiting)
      exact ⟨initial, accepted, same.trans retained⟩
  | opened prior _ _ ih => exact ih waiting
  | keyUpdate prior phase accepted _ ih =>
      have same := congrArg State.phase (acceptKeyUpdate_authenticationView accepted)
      have impossible := (same.trans phase).symm.trans waiting
      cases impossible
  | retry prior accepted _ ih =>
      obtain ⟨step⟩ := retryResult accepted
      rw [step.updated] at waiting
      cases waiting
  | hello prior accepted _ ih =>
      rw [(acceptServerHello_authentication_phase accepted).1] at waiting
      cases waiting
  | extensions => simp only at waiting; split at waiting <;> cases waiting
  | request => cases waiting
  | certificate => cases waiting
  | signature => cases waiting
  | finished prior _ accepted _ _ =>
      rw [completeServerHandshake_phase accepted] at waiting
      cases waiting

/-- The actual ClientHello that precedes ServerHello. Its public inputs come
from start in both cases. Only the share subset and cookie can differ after a
retry, which also adds two canonical frames to the signed transcript. -/
structure HelloFlight (config : Config) (initial : Output) (before : State) where
  source : HelloSource config initial
  message : Handshake.Message
  shares : Option (Array Handshake.NamedGroup)
  cookie : Option ByteArray
  pskOffer : Handshake.PskOffer
  encoded : Handshake.encodeClientHello
    { originalOffer config source.p256Public source.p384Public source.p521Public source.mlkemKeys with
      offeredKeyShareGroups := shares, cookie, pskOffer } = .ok message
  x25519Private : before.x25519Private = config.x25519Private
  p256Private : before.p256Private = config.p256Private
  p384Private : before.p384Private = config.p384Private
  p521Private : before.p521Private = config.p521Private
  mlkemKeys : before.mlkemKeys = initial.state.mlkemKeys
  origin : authenticationView before = authenticationView initial.state ∨
    ∃ first request second wire,
      authenticationView first = authenticationView initial.state ∧
      acceptHelloRetryRequest first request = .ok (second, wire) ∧
      Handshake.frame request.msgType request.body = .ok request ∧
      authenticationView before = authenticationView second
  layout : before.transcript = message.encoded ∨
    ∃ hash retry : Handshake.Message,
      Handshake.frame hash.msgType hash.body = .ok hash ∧
      hash.msgType = Handshake.messageHashType ∧
      Handshake.frame retry.msgType retry.body = .ok retry ∧
      before.transcript = hash.encoded ++ retry.encoded ++ message.encoded

/-- A retry may drop the ticket, but cannot replace its PSK or its cached
peer certificates with another credential. -/
theorem HelloFlight.offeredTicket_source {config : Config} {initial : Output} {before : State}
    (flight : HelloFlight config initial before) {ticket : ResumptionTicket}
    (offered : before.offeredTicket? = some ticket) :
    config.resumptionTicket = some ticket := by
  have original : initial.state.offeredTicket? = some ticket := by
    rcases flight.origin with direct | ⟨first, request, second, wire, firstEq, accepted, _, secondEq⟩
    · exact (congrArg State.offeredTicket? direct).symm.trans offered
    · obtain ⟨retry⟩ := retryResult accepted
      have present := (congrArg State.offeredTicket? secondEq).symm.trans offered
      change second.offeredTicket? = some ticket at present
      rw [retry.updated] at present
      apply (congrArg State.offeredTicket? firstEq).symm.trans
      simp only at present
      split at present
      · exact present
      · cases present
  rw [flight.source.offered] at original
  split at original
  · exact original
  · cases original

private theorem AuthenticationHistory.retry_origin {config : Config} {state : State}
    (history : AuthenticationHistory config state) (waiting : state.phase = .waitingRetryServerHello) :
    ∃ before request after wire,
      AuthenticationHistory config before ∧
      acceptHelloRetryRequest before request = .ok (after, wire) ∧
      Handshake.frame request.msgType request.body = .ok request ∧
      authenticationView state = authenticationView after := by
  induction history with
  | start accepted => rw [start_phase accepted] at waiting; cases waiting
  | administrative _ same _ ih =>
      have phase := congrArg State.phase same
      obtain ⟨_, _, _, _, prior, accepted, framed, retained⟩ := ih (phase.symm.trans waiting)
      exact ⟨_, _, _, _, prior, accepted, framed, same.trans retained⟩
  | opened _ _ _ ih => exact ih waiting
  | keyUpdate _ phase accepted _ _ =>
      have same := congrArg State.phase (acceptKeyUpdate_authenticationView accepted)
      cases (same.trans phase).symm.trans waiting
  | retry prior accepted framed _ => exact ⟨_, _, _, _, prior, accepted, framed, rfl⟩
  | hello _ accepted _ _ =>
      rw [(acceptServerHello_authentication_phase accepted).1] at waiting
      cases waiting
  | extensions => simp only at waiting; split at waiting <;> cases waiting
  | request | certificate | signature => cases waiting
  | finished _ _ accepted _ _ => rw [completeServerHandshake_phase accepted] at waiting; cases waiting

private theorem AuthenticationHistory.flight {config : Config} {state : State}
    (history : AuthenticationHistory config state) (waiting : state.phase.awaitingHello = true) :
    ∃ initial, Client.start config = .ok initial ∧ Nonempty (HelloFlight config initial state) := by
  rcases Phase.awaitingHello_cases waiting with initialPhase | retryPhase
  · obtain ⟨initial, started, same⟩ := history.waiting_hello_origin initialPhase
    obtain ⟨source⟩ := start_hello_source started
    have kem := congrArg State.mlkemKeys same
    exact ⟨initial, started, ⟨⟨source, source.hello, config.initialKeyShareGroups, none,
      (originalOffer config source.p256Public source.p384Public source.p521Public source.mlkemKeys).pskOffer,
      source.encoded, (congrArg State.x25519Private same).trans source.x25519Private,
      (congrArg State.p256Private same).trans source.p256Private,
      (congrArg State.p384Private same).trans source.p384Private,
      (congrArg State.p521Private same).trans source.p521Private,
      kem, .inl same, .inl ((congrArg State.transcript same).trans source.transcript)⟩⟩⟩
  · obtain ⟨before, request, after, wire, prior, accepted, framed, retained⟩ :=
      history.retry_origin retryPhase
    obtain ⟨step⟩ := retryResult accepted
    obtain ⟨initial, started, same⟩ := prior.waiting_hello_origin step.initial
    obtain ⟨source⟩ := start_hello_source started
    have offer := Option.some.inj (step.retained.symm.trans
      ((congrArg State.initialHello? same).trans source.retained))
    obtain ⟨_, hash, hashFrame, hashBytes, kind, body⟩ := Handshake.checkedMessageHash_ok step.checked
    have origin := retained
    rw [step.updated] at retained
    refine ⟨initial, started, ⟨⟨source, step.ch2,
      some ((step.hrr.selectedGroup.map (fun g => #[g])).getD before.offeredKeyShareGroups),
      step.hrr.cookie, (retryOffer before step.offer step.hrr step.suite
        (step.synthetic ++ request.encoded)).pskOffer, ?_, ?_, ?_, ?_, ?_, ?_,
      .inr ⟨before, request, after, wire, same, accepted, framed, origin⟩,
      .inr ⟨hash, request, ?_, kind, framed, ?_⟩⟩⟩⟩
    · rw [← offer]; exact step.encoded
    · exact (congrArg State.x25519Private retained).trans
        ((congrArg State.x25519Private same).trans source.x25519Private)
    · exact (congrArg State.p256Private retained).trans
        ((congrArg State.p256Private same).trans source.p256Private)
    · exact (congrArg State.p384Private retained).trans
        ((congrArg State.p384Private same).trans source.p384Private)
    · exact (congrArg State.p521Private retained).trans
        ((congrArg State.p521Private same).trans source.p521Private)
    · have kem := congrArg State.mlkemKeys same
      exact (congrArg State.mlkemKeys retained).trans kem
    · rw [kind, body]; exact hashFrame
    · have tr := congrArg State.transcript retained
      rw [← hashBytes]; exact tr

theorem HelloSelection.start_origin {config : Config} {state : State}
    (selection : HelloSelection config state) :
    ∃ initial before message next,
      start config = .ok initial ∧
      ∃ _ : HelloFlight config initial before,
      acceptServerHello before message = .ok next ∧
      Handshake.frame message.msgType message.body = .ok message ∧
      state.handshakeSecret? = next.handshakeSecret? ∧
      state.clientHandshakeTrafficSecret? = next.clientHandshakeTrafficSecret? ∧
      state.serverHandshakeTrafficSecret? = next.serverHandshakeTrafficSecret? ∧
      state.suite = next.suite ∧ state.resumed = next.resumed ∧
      ∃ following : List Handshake.Message,
        (∀ message ∈ following, Handshake.frame message.msgType message.body = .ok message) ∧
        state.transcript = (before.transcript ++ message.encoded) ++ transcriptMessages following := by
  obtain ⟨before, message, next, history, accepted, framed, hs, hc, hv, suites, resumed,
    following, canonical, bytes⟩ := selection
  obtain ⟨initial, started, ⟨flight⟩⟩ := history.flight (acceptServerHello_authentication_phase accepted).2.2
  rw [acceptServerHello_transcript accepted] at bytes
  exact ⟨initial, before, message, next, started, flight, accepted, framed, hs, hc, hv, suites, resumed,
    following, canonical, bytes⟩

/-- Byte-level certificate, signature, Finished, and policy evidence for one
handshake. The two transcript equalities bind the checks to the exact messages
processed by this connection. -/
structure PeerAuthentication (config : Config) (state : State) where
  certificateBefore : State
  certificateMessage : Handshake.Message
  certificate : Handshake.Certificate
  parsed : Array TLS13.X509.Certificate
  signatureBefore : State
  signatureMessage : Handshake.Message
  finishedBefore : State
  finishedMessage : Handshake.Message
  established : State
  wire : ByteArray
  certificateHistory : AuthenticationHistory config certificateBefore
  signatureHistory : AuthenticationHistory config signatureBefore
  finishedHistory : AuthenticationHistory config finishedBefore
  certificatePhase : certificateBefore.phase = .waitingCertificate
  signaturePhase : signatureBefore.phase = .waitingCertificateVerify
  finishedPhase : finishedBefore.phase = .waitingServerFinished
  helloSource : HelloSelection config finishedBefore
  decoded : CertificateDecoded certificateMessage certificate parsed
  certificateCanonical : Handshake.frame certificateMessage.msgType certificateMessage.body = .ok certificateMessage
  selectedCertificates : signatureBefore.peerCertificates = parsed
  selectedLeaf : signatureBefore.leafPublicKey? =
    some parsed[0]!.tbsCertificate.subjectPublicKeyInfo
  certificateTranscript : signatureBefore.transcript =
    certificateBefore.transcript ++ certificateMessage.encoded
  signatureAccepted : ServerSignatureAccepted signatureBefore signatureMessage
  signatureCanonical : Handshake.frame signatureMessage.msgType signatureMessage.body = .ok signatureMessage
  signatureTranscript : finishedBefore.transcript =
    signatureBefore.transcript ++ signatureMessage.encoded
  sameSuite : finishedBefore.suite = signatureBefore.suite
  sameHandshakeSecret : finishedBefore.handshakeSecret? = signatureBefore.handshakeSecret?
  sameServerSecret : finishedBefore.serverHandshakeTrafficSecret? =
    signatureBefore.serverHandshakeTrafficSecret?
  sameClientSecret : finishedBefore.clientHandshakeTrafficSecret? =
    signatureBefore.clientHandshakeTrafficSecret?
  completed : completeServerHandshake finishedBefore finishedMessage = .ok (established, wire)
  finishedCanonical : Handshake.frame finishedMessage.msgType finishedMessage.body = .ok finishedMessage
  retained : authenticationView state = authenticationView established
  published : VerifiedPeerPath config.peerAuth parsed state.verifiedPeerChain?

theorem PeerAuthentication.policyAccepted {config : Config} {state : State}
    (authentication : PeerAuthentication config state) :
    PeerPolicyAccepted config.peerAuth authentication.parsed :=
  authentication.published.accepted

/-- A reachable connected client has a parsed leaf, its successful
CertificateVerify, a Finished check on the same transcript and handshake
secrets, and precisely the configured peer-authentication policy. -/
theorem AuthenticationHistory.peer_authentication {config : Config} {state : State}
    (history : AuthenticationHistory config state) (connected : state.phase = .connected)
    (full : state.resumed = false) :
    Nonempty (PeerAuthentication config state) := by
  obtain ⟨finishedBefore, finishedMessage, established, wire, finishedHistory,
    finishedPhase, completed, finishedCanonical, retained⟩ := history.connected_completion connected
  have mode := congrArg State.resumed retained
  change state.resumed = established.resumed at mode
  obtain ⟨signatureBefore, signatureMessage, signatureHistory, signaturePhase,
    signatureAccepted, signatureCanonical, afterSignature⟩ := finishedHistory.finished_signature finishedPhase
      ((mode.trans (completeServerHandshake_resumed completed)).symm.trans full)
  obtain ⟨certificateBefore, certificateMessage, certificate, parsed, certificateHistory,
    certificatePhase, decoded, certificateCanonical, afterCertificate⟩ :=
      signatureHistory.signature_certificate signaturePhase
  have selectedCertificates := congrArg State.peerCertificates afterCertificate
  have selectedLeaf := congrArg State.leafPublicKey? afterCertificate
  have certificateTranscript := congrArg State.transcript afterCertificate
  have signatureTranscript := congrArg State.transcript afterSignature
  have sameSuite := congrArg State.suite afterSignature
  have sameHandshakeSecret := congrArg State.handshakeSecret? afterSignature
  have sameServerSecret := congrArg State.serverHandshakeTrafficSecret? afterSignature
  have sameClientSecret := congrArg State.clientHandshakeTrafficSecret? afterSignature
  have sameCertificates := congrArg State.peerCertificates afterSignature
  have policy := (completeServerHandshake_verifiedChain completed).1
  have hello := finishedHistory.hello_selection (by rw [finishedPhase]; decide)
    (by rw [finishedPhase]; decide)
  have originalPolicy := finishedHistory.policy (by rw [finishedPhase]; decide)
  change finishedBefore.peerCertificates = signatureBefore.peerCertificates at sameCertificates
  change signatureBefore.peerCertificates = parsed at selectedCertificates
  have samePath := congrArg State.verifiedPeerChain? retained
  change state.verifiedPeerChain? = established.verifiedPeerChain? at samePath
  rw [originalPolicy, sameCertificates, selectedCertificates, ← samePath] at policy
  exact ⟨⟨certificateBefore, certificateMessage, certificate, parsed,
    signatureBefore, signatureMessage, finishedBefore, finishedMessage, established, wire,
    certificateHistory, signatureHistory, finishedHistory, certificatePhase, signaturePhase, finishedPhase,
    hello, decoded, certificateCanonical,
    selectedCertificates, selectedLeaf, certificateTranscript, signatureAccepted, signatureCanonical,
    signatureTranscript, sameSuite, sameHandshakeSecret, sameServerSecret, sameClientSecret, completed,
    finishedCanonical, retained, policy⟩⟩

private theorem completeServerHandshake_termination_view {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : completeServerHandshake state message = .ok (next, wire)) :
    authenticationView next.terminate = authenticationView next := by
  unfold completeServerHandshake at h
  simp only [pure_bind] at h
  obtain ⟨finished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverSecret, _, h⟩ := except_bind_ok_inv h
  split at h
  case isFalse => cases h
  obtain ⟨handshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨serverApplicationKeys, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientHandshakeSecret, _, h⟩ := except_bind_ok_inv h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨authentication, _, h⟩ := except_bind_ok_inv h
  obtain ⟨clientFinished, _, h⟩ := except_bind_ok_inv h
  obtain ⟨handshakeWriteKeys, hk, h⟩ := except_bind_ok_inv h
  obtain ⟨sealed, hs, h⟩ := except_bind_ok_inv h
  obtain ⟨advancedKeys, finishedWire⟩ := sealed
  split at h
  · cases h; rfl
  · obtain ⟨_, _, h⟩ := except_bind_ok_inv h
    cases h; rfl

theorem start_run_peer_authentication {config : Config} {initial out : Output}
    {ops : List Op} (started : start config = .ok initial)
    (executed : run initial.state ops = .ok out) (connected : out.state.phase = .connected)
    (full : out.state.resumed = false) :
    Nonempty (PeerAuthentication config out.state) :=
by
  obtain ⟨last, history, eq⟩ := start_run_authentication started executed
  rcases eq with live | terminal
  · rw [live] at connected full ⊢
    exact history.peer_authentication connected full
  · rw [terminal] at connected full ⊢
    obtain ⟨auth⟩ := history.peer_authentication connected full
    have retained := congrArg (fun st => authenticationView st.terminate) auth.retained
    exact ⟨{auth with retained := retained.trans (completeServerHandshake_termination_view (next := auth.established) auth.completed)}⟩

/-- Authentication evidence for a specified successful Finished source call.
This adapter keeps the exact source state and message when interpreting an
application read-key lineage. -/
theorem completeServerHandshake_peer_authentication {config : Config}
    {before next : State} {message : Handshake.Message} {wire : ByteArray}
    (history : AuthenticationHistory config before)
    (phase : before.phase = .waitingServerFinished)
    (completed : completeServerHandshake before message = .ok (next, wire))
    (finishedCanonical : Handshake.frame message.msgType message.body = .ok message)
    (full : before.resumed = false) :
    ∃ authentication : PeerAuthentication config next,
      authentication.finishedBefore = before ∧ authentication.finishedMessage = message ∧
      authentication.established = next := by
  obtain ⟨signatureBefore, signatureMessage, signatureHistory, signaturePhase,
    signatureAccepted, signatureCanonical, afterSignature⟩ := history.finished_signature phase full
  obtain ⟨certificateBefore, certificateMessage, certificate, parsed, certificateHistory,
    certificatePhase, decoded, certificateCanonical, afterCertificate⟩ :=
      signatureHistory.signature_certificate signaturePhase
  have selectedCertificates := congrArg State.peerCertificates afterCertificate
  have selectedLeaf := congrArg State.leafPublicKey? afterCertificate
  have certificateTranscript := congrArg State.transcript afterCertificate
  have signatureTranscript := congrArg State.transcript afterSignature
  have sameSuite := congrArg State.suite afterSignature
  have sameHandshakeSecret := congrArg State.handshakeSecret? afterSignature
  have sameServerSecret := congrArg State.serverHandshakeTrafficSecret? afterSignature
  have sameClientSecret := congrArg State.clientHandshakeTrafficSecret? afterSignature
  have sameCertificates := congrArg State.peerCertificates afterSignature
  have policy := (completeServerHandshake_verifiedChain completed).1
  have hello := history.hello_selection (by rw [phase]; decide) (by rw [phase]; decide)
  have originalPolicy := history.policy (by rw [phase]; decide)
  change before.peerCertificates = signatureBefore.peerCertificates at sameCertificates
  change signatureBefore.peerCertificates = parsed at selectedCertificates
  rw [originalPolicy, sameCertificates, selectedCertificates] at policy
  exact ⟨⟨certificateBefore, certificateMessage, certificate, parsed,
    signatureBefore, signatureMessage, before, message, next, wire,
    certificateHistory, signatureHistory, history, certificatePhase, signaturePhase, phase,
    hello, decoded, certificateCanonical,
    selectedCertificates, selectedLeaf, certificateTranscript, signatureAccepted, signatureCanonical,
    signatureTranscript, sameSuite, sameHandshakeSecret, sameServerSecret, sameClientSecret, completed,
    finishedCanonical, rfl, policy⟩,
    rfl, rfl, rfl⟩

/-- The signature key belongs to the actual first DER certificate selected by
the handshake parser, including a successful strict certificate decode. -/
theorem PeerAuthentication.decoded_leaf {config : Config} {state : State}
    (authentication : PeerAuthentication config state) :
    0 < authentication.parsed.size ∧
    authentication.parsed[0]? = some authentication.parsed[0]! ∧
    TLS13.X509.Certificate.decode authentication.certificate.leafDer =
      .ok authentication.parsed[0]! ∧
    authentication.parsed[0]!.encoded = authentication.certificate.leafDer :=
  CertificateDecoding.leaf authentication.decoded.1 authentication.decoded.2

theorem PeerAuthentication.signature_verified {config : Config} {state : State}
    (authentication : PeerAuthentication config state) :
    ∃ verify scheme,
      Handshake.parseCertificateVerify authentication.signatureMessage = .ok verify ∧
      TLS13.X509.Signature.certificateVerifySchemeCompatible scheme
        authentication.parsed[0]!.tbsCertificate.subjectPublicKeyInfo = true ∧
      TLS13.X509.Signature.verifyServerCertificateVerify scheme
        authentication.parsed[0]!.tbsCertificate.subjectPublicKeyInfo
        (authentication.signatureBefore.suite.hash.digest authentication.signatureBefore.transcript)
        verify.signature authentication.signatureBefore.suite.hash = true := by
  obtain ⟨verify, scheme, key, parsed, _, selected, compatible, checked⟩ :=
    authentication.signatureAccepted
  have keyEq := Option.some.inj (selected.symm.trans authentication.selectedLeaf)
  subst key
  exact ⟨verify, scheme, parsed, compatible, checked⟩

/-- Finished equality is equality of bytes, derived from the executable
constant-time comparator, with the exact pre-Finished transcript. -/
theorem PeerAuthentication.finished_verified {config : Config} {state : State}
    (authentication : PeerAuthentication config state) :
    ∃ finished secret,
      Handshake.parseFinished authentication.finishedMessage authentication.finishedBefore.suite.hash = .ok finished ∧
      authentication.finishedBefore.serverHandshakeTrafficSecret? = some secret ∧
      finishedVerifyData secret (authentication.finishedBefore.suite.hash.digest authentication.finishedBefore.transcript)
        authentication.finishedBefore.suite.hash =
        finished.verifyData := by
  obtain ⟨finished, secret, parsed, selected, checked⟩ :=
    completeServerHandshake_verified authentication.completed
  exact ⟨finished, secret, parsed, selected,
    (Tls.Authentication.client_constantTimeEq_iff _ _).mp checked⟩

/-- Resumption authenticates a PSK-DHE transcript via Finished. The cached
certificates must pass the current policy before the path is published. -/
structure ResumedAuthentication (config : Config) (state : State) where
  finishedBefore : State
  finishedMessage : Handshake.Message
  established : State
  wire : ByteArray
  finishedHistory : AuthenticationHistory config finishedBefore
  finishedPhase : finishedBefore.phase = .waitingServerFinished
  resumed : finishedBefore.resumed = true
  helloSource : HelloSelection config finishedBefore
  completed : completeServerHandshake finishedBefore finishedMessage = .ok (established, wire)
  finishedCanonical : Handshake.frame finishedMessage.msgType finishedMessage.body = .ok finishedMessage
  retained : authenticationView state = authenticationView established
  published : VerifiedPeerPath config.peerAuth finishedBefore.peerCertificates state.verifiedPeerChain?

theorem AuthenticationHistory.resumed_authentication {config : Config} {state : State}
    (history : AuthenticationHistory config state) (connected : state.phase = .connected)
    (resumed : state.resumed = true) : Nonempty (ResumedAuthentication config state) := by
  obtain ⟨before, message, established, wire, prior, phase, completed, framed, retained⟩ :=
    history.connected_completion connected
  have mode := congrArg State.resumed retained
  change state.resumed = established.resumed at mode
  have path := congrArg State.verifiedPeerChain? retained
  change state.verifiedPeerChain? = established.verifiedPeerChain? at path
  have policy := (completeServerHandshake_verifiedChain completed).1
  rw [prior.policy (by rw [phase]; decide), ← path] at policy
  exact ⟨⟨before, message, established, wire, prior, phase,
    (mode.trans (completeServerHandshake_resumed completed)).symm.trans resumed,
    prior.hello_selection (by rw [phase]; decide) (by rw [phase]; decide),
    completed, framed, retained, policy⟩⟩

theorem start_run_resumed_authentication {config : Config} {initial out : Output}
    {ops : List Op} (started : start config = .ok initial)
    (executed : run initial.state ops = .ok out) (connected : out.state.phase = .connected)
    (resumed : out.state.resumed = true) : Nonempty (ResumedAuthentication config out.state) :=
by
  obtain ⟨last, history, eq⟩ := start_run_authentication started executed
  rcases eq with live | terminal
  · rw [live] at connected resumed ⊢
    exact history.resumed_authentication connected resumed
  · rw [terminal] at connected resumed ⊢
    obtain ⟨auth⟩ := history.resumed_authentication connected resumed
    have retained := congrArg (fun st => authenticationView st.terminate) auth.retained
    exact ⟨{auth with retained := retained.trans (completeServerHandshake_termination_view (next := auth.established) auth.completed)}⟩

/-- One application fragment delivered by the client, with the actual read
query and the authentication history at that query. -/
structure Delivery (config : Config) where
  before : State
  keys : Record.TrafficKeys
  nextKeys : Record.TrafficKeys
  record : Record.RawRecord
  plaintext : Record.Plaintext
  history : AuthenticationHistory config before
  connected : before.phase = .connected
  available : before.peerClosed = false
  noInterleaving : before.handshakeBuffer.isEmpty = true
  selectedKeys : before.readKeys? = some keys
  opened : Record.«open» keys record = .ok (nextKeys, plaintext)
  application : plaintext.contentType = .applicationData

def deliveryBytes {config : Config} (events : List (Delivery config)) : ByteArray :=
  events.foldr (fun event rest => event.plaintext.fragment ++ rest) ByteArray.empty

theorem deliveryBytes_append {config : Config} (first second : List (Delivery config)) :
    deliveryBytes (first ++ second) = deliveryBytes first ++ deliveryBytes second := by
  induction first with
  | nil => simp [deliveryBytes]
  | cons event rest ih =>
      simp only [List.cons_append, deliveryBytes, List.foldr_cons] at *
      rw [ih, ByteArray.append_assoc]

/-- The exact pre-open state and ciphertext determine all the data in a delivery. -/
def Delivery.source {config : Config} (event : Delivery config) : State × Record.RawRecord :=
  (event.before, event.record)

private theorem Delivery.source_injective {config : Config} (x y : Delivery config)
    (same : x.source = y.source) : x = y := by
  rcases x with ⟨before, keys, next, record, plaintext, _, _, _, _, selected, opened, _⟩
  rcases y with ⟨before', keys', next', record', plaintext', _, _, _, _, selected', opened', _⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  cases Option.some.inj (selected.symm.trans selected')
  cases Except.ok.inj (opened.symm.trans opened')
  rfl

/-- Called only after a successful record step. Classify by inner content type,
so even an application record with an empty fragment contributes one entry. -/
private def recordDeliverySources (state : State) (record : Record.RawRecord) :
    List (State × Record.RawRecord) :=
  match record.contentType with
  | .applicationData =>
    if state.peerClosed then [] else
    match state.readKeys? with
    | some keys =>
      match Record.«open» keys record with
      | .ok (_, plaintext) =>
        match plaintext.contentType with
        | .applicationData => if state.phase == .connected then [(state, record)] else []
        | _ => []
      | .error _ => []
    | none => []
  | _ => []

/-- Project the pre-open state and ciphertext of each delivered application
record from the same execution used to collect write epochs. -/
def runDeliverySources (state : State) (ops : List Op) : List (State × Record.RawRecord) :=
  replayRun (fun s r _ => recordDeliverySources s r) (fun _ _ => []) state ops

/-- The delivery list must match the execution record for record, including
order and multiplicity. Proofs attached to a delivery cannot affect its identity. -/
def RunDeliveries {config : Config} {initial : Output} (_started : start config = .ok initial)
    (ops : List Op) (events : List (Delivery config)) : Prop :=
  (∃ out, run initial.state ops = .ok out) ∧
  events.map Delivery.source = runDeliverySources initial.state ops

theorem RunDeliveries.unique {config : Config} {initial : Output} {started : start config = .ok initial}
    {ops : List Op} {xs ys : List (Delivery config)}
    (hx : RunDeliveries started ops xs) (hy : RunDeliveries started ops ys) : xs = ys :=
  (List.map_inj_right Delivery.source_injective).mp (hx.2.trans hy.2.symm)

private theorem processProtectedRecord_deliveries {config : Config}
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processProtectedRecord state record = .ok (next, plain, wire))
    (outer : record.contentType = .applicationData)
    (history : AuthenticationHistory config state) :
    ∃ events : List (Delivery config), events.map Delivery.source = recordDeliverySources state record ∧
      plain = deliveryBytes events := by
  unfold processProtectedRecord at h
  simp only [pure_bind] at h
  obtain ⟨keys, hk, h⟩ := except_bind_ok_inv h
  obtain ⟨⟨nextKeys, plaintext⟩, ho, h⟩ := except_bind_ok_inv h
  simp only [] at h
  simp only [recordDeliverySources, outer, requireReadKeys_ok hk, liftRecord_ok ho]
  split at h
  · rename_i connected
    split at h
    · cases h; exact ⟨[], by simp [*], rfl⟩
    · rename_i available
      split at h
      · rename_i application
        obtain ⟨unfragmented, h⟩ := unless_ok h
        obtain ⟨_, h⟩ := if_throw_ok h
        cases h
        let event : Delivery config := {
          before := state
          keys := keys
          nextKeys := nextKeys
          record := record
          plaintext := plaintext
          history := history
          connected := phase_eq_of_beq connected
          available := by simpa using available
          noInterleaving := unfragmented
          selectedKeys := requireReadKeys_ok hk
          opened := liftRecord_ok ho
          application := application }
        exact ⟨[event], by simp [event, Delivery.source, available, application, connected], ByteArray.append_empty.symm⟩
      · obtain ⟨_, h⟩ := if_throw_ok h
        obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h
        cases h; exact ⟨[], by simp [*], rfl⟩
      · obtain ⟨_, h⟩ := unless_ok h
        obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h
        cases h; exact ⟨[], by simp [*], rfl⟩
      · cases h
  · split at h
    · obtain ⟨_, h⟩ := if_throw_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h
      cases h; exact ⟨[], by simp [*], rfl⟩
    · obtain ⟨_, h⟩ := unless_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h
      cases h; exact ⟨[], by simp [*], rfl⟩
    · cases h

private theorem processRecord_deliveries {config : Config}
    {state next : State} {record : Record.RawRecord} {plain wire : ByteArray}
    (h : processRecord state record = .ok (next, plain, wire))
    (history : AuthenticationHistory config state) :
    ∃ events : List (Delivery config), events.map Delivery.source = recordDeliverySources state record ∧
      plain = deliveryBytes events := by
  unfold processRecord at h
  simp only [pure_bind] at h
  split at h <;> split at h <;>
    first
      | (obtain ⟨_, h⟩ := unless_ok h; cases h; exact ⟨[], by simp [recordDeliverySources, *], rfl⟩)
      | (obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h; cases h; exact ⟨[], by simp [recordDeliverySources, *], rfl⟩)
      | (obtain ⟨_, h⟩ := unless_ok h
         obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok_inv h
         cases h; exact ⟨[], by simp [recordDeliverySources, *], rfl⟩)
      | exact processProtectedRecord_deliveries h (by assumption) history
      | cases h

private theorem processRecords_deliveries {config : Config}
    {records : List Record.RawRecord} :
    ∀ {state : State} {plain wire : ByteArray} {out : Output},
      processRecords state records plain wire = .ok out →
      AuthenticationHistory config state →
      ∃ events : List (Delivery config),
        events.map Delivery.source = replayRecords (fun s r _ => recordDeliverySources s r) state records ∧
        out.plaintext = plain ++ deliveryBytes events := by
  induction records with
  | nil =>
      intro state plain wire out h history
      cases h; exact ⟨[], rfl, ByteArray.append_empty.symm⟩
  | cons record rest ih =>
    intro state plain wire out h history
    unfold processRecords at h
    split at h
    · rename_i closed
      cases h; exact ⟨[], by simp [replayRecords, closed], ByteArray.append_empty.symm⟩
    · rename_i available
      split at h
      · cases h
      · rename_i next cleartext outbound hp
        obtain ⟨first, hfirst, hf⟩ := processRecord_deliveries hp history
        obtain ⟨more, hmore, hm⟩ := ih h (processRecord_authentication hp history)
        refine ⟨first ++ more, ?_, ?_⟩
        · simp only [replayRecords, ite_eq_right available, hp, List.map_append, hfirst, hmore]
        · rw [hm, hf, deliveryBytes_append, ByteArray.append_assoc]

private theorem feedWithFailure_deliveries_exact {config : Config}
    {state : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure state chunk = .ok out)
    (history : AuthenticationHistory config state) :
    ∃ events : List (Delivery config),
      events.map Delivery.source = replayFeed (fun s r _ => recordDeliverySources s r) state chunk ∧
      out.plaintext = deliveryBytes events := by
  unfold feedWithFailure at h
  split at h
  case isTrue => cases h
  split at h
  · rename_i closed
    cases h
    exact ⟨[], by simp [replayFeed, closed], rfl⟩
  · rename_i available
    split at h
    rename_i decoder records trailing decoded
    split at h
    · cases h
    · rename_i result processed
      have same : result = out := by
        split at h
        · exact Except.ok.inj h
        · split at h
          · exact Except.ok.inj h
          · cases h
      subst result
      obtain ⟨events, sources, bytes⟩ := processRecords_deliveries processed
        (.administrative history rfl rfl)
      exact ⟨events, by simpa only [replayFeed, ite_eq_right available, decoded] using sources,
        by simpa using bytes⟩

theorem feedWithFailure_deliveries {config : Config}
    {state : State} {chunk : ByteArray} {out : Output}
    (h : feedWithFailure state chunk = .ok out)
    (history : AuthenticationHistory config state) :
    ∃ events : List (Delivery config), out.plaintext = deliveryBytes events := by
  obtain ⟨events, _, bytes⟩ := feedWithFailure_deliveries_exact h history
  exact ⟨events, bytes⟩

private theorem feed_deliveries_exact {config : Config}
    {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out)
    (history : AuthenticationHistory config state) :
    ∃ events : List (Delivery config),
      events.map Delivery.source = replayFeed (fun s r _ => recordDeliverySources s r) state chunk ∧
      out.plaintext = deliveryBytes events := by
  unfold feed at h
  split at h
  · rename_i output hf
    cases h
    exact feedWithFailure_deliveries_exact hf history
  · cases h

theorem feed_deliveries {config : Config}
    {state : State} {chunk : ByteArray} {out : Output}
    (h : feed state chunk = .ok out)
    (history : AuthenticationHistory config state) :
    ∃ events : List (Delivery config), out.plaintext = deliveryBytes events := by
  obtain ⟨events, _, bytes⟩ := feed_deliveries_exact h history
  exact ⟨events, bytes⟩

private theorem step_deliveries_exact {config : Config}
    {state : State} {op : Op} {out : Output}
    (h : step state op = .ok out) (history : AuthenticationHistory config state) :
    ∃ events : List (Delivery config),
      events.map Delivery.source = replayStep (fun s r _ => recordDeliverySources s r) (fun _ _ => []) state op ∧
      out.plaintext = deliveryBytes events := by
  cases op with
  | feed _ => exact feed_deliveries_exact h history
  | send _ => exact ⟨[], rfl, sealApplication_plaintext h⟩
  | close => exact ⟨[], rfl, closeNotify_plaintext h⟩
  | requestKeyUpdate peer =>
      exact ⟨[], rfl, (requestKeyUpdate_ok (state := state) (peer := peer) h).2.2.2.2⟩
  | fatalAlert _ => exact ⟨[], rfl, sealFatalAlert_plaintext h⟩

theorem step_deliveries {config : Config}
    {state : State} {op : Op} {out : Output}
    (h : step state op = .ok out) (history : AuthenticationHistory config state) :
    ∃ events : List (Delivery config), out.plaintext = deliveryBytes events := by
  obtain ⟨events, _, bytes⟩ := step_deliveries_exact h history
  exact ⟨events, bytes⟩

private theorem run_deliveries_exact {config : Config} {ops : List Op} :
    ∀ {state : State} {out : Output}, run state ops = .ok out →
      AuthenticationHistory config state →
      ∃ events : List (Delivery config),
        events.map Delivery.source = runDeliverySources state ops ∧
        out.plaintext = deliveryBytes events := by
  induction ops with
  | nil => intro state out h history; cases h; exact ⟨[], rfl, rfl⟩
  | cons op rest ih =>
      intro state out h history
      unfold run at h
      split at h
      · cases h
      · rename_i first hs
        split at h
        · cases h
        · rename_i final hr
          obtain ⟨events, hfirst, he⟩ := step_deliveries_exact hs history
          obtain ⟨last, previous, eq⟩ := step_authentication hs history
          rcases eq with live | terminal
          case inr =>
            rw [terminal] at hr
            obtain ⟨rfl, rfl⟩ := run_after_terminate hr
            cases h
            exact ⟨events, by simp [runDeliverySources, replayRun, hs, hfirst], by simpa using he⟩
          subst last
          obtain ⟨more, hmore, hm⟩ := ih hr previous
          cases h
          exact ⟨events ++ more,
            by simp only [runDeliverySources, replayRun, hs, List.map_append, hfirst, hmore],
            by simp only [deliveryBytes_append, he, hm]⟩

theorem run_deliveries {config : Config} {ops : List Op} :
    ∀ {state : State} {out : Output}, run state ops = .ok out →
      AuthenticationHistory config state →
      ∃ events : List (Delivery config), out.plaintext = deliveryBytes events := by
  intro state out h history
  obtain ⟨events, _, bytes⟩ := run_deliveries_exact h history
  exact ⟨events, bytes⟩

/-- Exact execution history and its concatenated plaintext. -/
theorem start_run_deliveries_exact {config : Config} {initial out : Output}
    {ops : List Op} (started : start config = .ok initial)
    (executed : run initial.state ops = .ok out) :
    ∃ events : List (Delivery config),
      RunDeliveries started ops events ∧ out.plaintext = deliveryBytes events := by
  obtain ⟨events, sources, bytes⟩ := run_deliveries_exact executed (.start started)
  exact ⟨events, ⟨⟨out, executed⟩, sources⟩, bytes⟩

/-- Every delivered byte is the ordered concatenation of successful
application-record opens in authenticated, still-readable source states. -/
theorem start_run_deliveries {config : Config} {initial out : Output}
    {ops : List Op} (started : start config = .ok initial)
    (executed : run initial.state ops = .ok out) :
    ∃ events : List (Delivery config), out.plaintext = deliveryBytes events :=
  run_deliveries executed (.start started)

/-- Each delivery inherits the certificate, CertificateVerify, Finished, and
configured trust-policy evidence of its receiving connection. -/
theorem Delivery.peer_authentication {config : Config} (event : Delivery config)
    (full : event.before.resumed = false) :
    Nonempty (PeerAuthentication config event.before) :=
  event.history.peer_authentication event.connected full

theorem Delivery.resumed_authentication {config : Config} (event : Delivery config)
    (resumed : event.before.resumed = true) : Nonempty (ResumedAuthentication config event.before) :=
  event.history.resumed_authentication event.connected resumed

private theorem acceptKeyUpdate_read_source {state next : State}
    {message : Handshake.Message} {wire : ByteArray}
    (h : acceptKeyUpdate state message = .ok (next, wire)) :
    ∃ keys updated, state.readKeys? = some keys ∧ next.readKeys? = some updated ∧
      keys.update = .ok updated := by
  unfold acceptKeyUpdate at h
  obtain ⟨_, _, h⟩ := except_bind_ok_inv h
  obtain ⟨keys, selected, h⟩ := except_bind_ok_inv h
  obtain ⟨updated, changed, h⟩ := except_bind_ok_inv h
  refine ⟨keys, updated, requireReadKeys_ok selected, ?_, liftRecord_ok changed⟩
  split at h
  · cases h; rfl
  · simp only [] at h
    split at h
    · cases h; rfl
    · exact sendKeyUpdateResponse_readKeys h

/-- The application's receiving key is installed by its own verified Finished
transition and is subsequently changed only by successful reads or the
executable traffic-secret update. The retained authentication view identifies
the originating handshake throughout the entire lineage. -/
inductive ApplicationReadKeys (config : Config) (view : State) : Record.TrafficKeys → Prop where
  | established {before next : State} {message : Handshake.Message}
      {wire : ByteArray} {keys : Record.TrafficKeys} :
      AuthenticationHistory config before → before.phase = .waitingServerFinished →
      completeServerHandshake before message = .ok (next, wire) →
      Handshake.frame message.msgType message.body = .ok message →
      next.readKeys? = some keys → view = authenticationView next →
      ApplicationReadKeys config view keys
  | opened {keys next : Record.TrafficKeys} {record : Record.RawRecord}
      {plaintext : Record.Plaintext} : ApplicationReadKeys config view keys →
      Record.«open» keys record = .ok (next, plaintext) →
      ApplicationReadKeys config view next
  | updated {keys next : Record.TrafficKeys} : ApplicationReadKeys config view keys →
      keys.update = .ok next → ApplicationReadKeys config view next

theorem AuthenticationHistory.application_read_keys {config : Config} {state : State}
    (history : AuthenticationHistory config state) (connected : state.phase = .connected)
    {keys : Record.TrafficKeys} (selected : state.readKeys? = some keys) :
    ApplicationReadKeys config (authenticationView state) keys := by
  induction history generalizing keys with
  | start started =>
      rw [start_phase started] at connected
      cases connected
  | administrative prior same read ih =>
      have phase := congrArg State.phase same
      change _ = _ at phase
      rw [same]
      exact ih (phase.symm.trans connected) (read.symm.trans selected)
  | opened prior stored opened ih =>
      have equal := Option.some.inj selected
      subst keys
      exact .opened (ih connected stored) opened
  | keyUpdate prior phase updated _ ih =>
      obtain ⟨old, next, before, after, changed⟩ := acceptKeyUpdate_read_source updated
      have equal := Option.some.inj (after.symm.trans selected)
      subst keys
      rw [acceptKeyUpdate_authenticationView updated]
      exact .updated (ih phase before) changed
  | retry prior accepted _ ih =>
      obtain ⟨step⟩ := retryResult accepted
      rw [step.updated] at connected
      cases connected
  | hello prior accepted _ ih =>
      rw [(acceptServerHello_authentication_phase accepted).1] at connected
      cases connected
  | extensions => simp only at connected; split at connected <;> cases connected
  | request => cases connected
  | certificate => cases connected
  | signature => cases connected
  | finished prior phase completed framed ih =>
      exact .established prior phase completed framed selected rfl

theorem Delivery.application_read_keys {config : Config} (event : Delivery config) :
    ApplicationReadKeys config (authenticationView event.before) event.keys :=
  event.history.application_read_keys event.connected event.selectedKeys

end Tls.Client
