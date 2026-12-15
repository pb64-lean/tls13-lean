module

public import Tls.Authentication.Keys
public import Tls.Authentication.Peers
public import Tls.Authentication.Finished
public import Tls.Authentication.Delivery
public import Tls.Authentication.Agreement
public import Tls.Authentication.Discipline
import all Tls.Authentication.Agreement
import all Tls.Authentication.Keys
import all Tls.Authentication.Peers
import all Tls.Authentication.Cryptography
import all Tls.Authentication.Finished
import all Tls.Authentication.Signing
import all HaclStar.Model
import all TLS13.KeySchedule
import all Tls.Client.Authentication
import all Tls.Server.Authentication
import all Tls.Server.TranscriptLaws
import all Tls.Server
import all Tls.Handshake
import all Tls.Record.Authentication
import all Tls.Authentication.Delivery
import all Tls.Authentication.Primitives

set_option backward.do.legacy true

public section

namespace Tls.Authentication.Session

/-- Signature and Finished evidence for the exact source call that installed
an application's receiving epoch. -/
structure ClientAuthentication {config : Client.Config} {view : Client.State}
    (source : ClientKeySource config view) where
  authentication : Client.PeerAuthentication config source.established
  before : authentication.finishedBefore = source.finishedBefore
  message : authentication.finishedMessage = source.finishedMessage
  established : authentication.established = source.established
  signature : Peers.ClientSignature authentication
  finished : ClientFinished authentication

theorem client_authentication {config : Client.Config} {view : Client.State}
    (source : ClientKeySource config view) : Nonempty (ClientAuthentication source) := by
  obtain ⟨authentication, before, message, established⟩ :=
    Client.completeServerHandshake_peer_authentication source.finishedHistory source.finishedPhase
      source.finished source.finishedCanonical
  obtain ⟨signature⟩ := Peers.client_signature_query authentication
  obtain ⟨finished⟩ := client_finished_query authentication
  exact ⟨⟨authentication, before, message, established, signature, finished⟩⟩

def server_completion {config : Server.Config} {view : Server.Authentication.View}
    (source : ServerKeySource config view) :
    Peers.ServerEvidence.Completion config source.established where
  before := source.finishedBefore
  after := source.established
  message := source.finishedMessage
  history := source.finishedHistory
  phase := source.finishedPhase
  completed := source.finished
  canonical := source.finishedCanonical
  retained := rfl

/-- The server's policy classification is applied to the Finished source that
installed these keys. Optional authentication may admit an empty certificate. -/
theorem server_authentication_classified {config : Server.Config}
    {view : Server.Authentication.View} (source : ServerKeySource config view)
    {policy : Server.ClientAuthPolicy} (configured : config.clientAuth = some policy) :
    (policy.required = false ∧ source.established.peerCertificates = #[]) ∨
      Nonempty (Peers.ServerEvidence.Peer config source.finishedBefore policy) :=
  (server_completion source).classified_peer configured

theorem server_authentication_required {config : Server.Config}
    {view : Server.Authentication.View} (source : ServerKeySource config view)
    {policy : Server.ClientAuthPolicy} (configured : config.clientAuth = some policy)
    (required : policy.required = true) :
    Nonempty (Peers.ServerEvidence.Peer config source.finishedBefore policy) :=
  (server_completion source).required_peer configured required

structure ClientDelivery {config : Client.Config} (delivery : Client.Delivery config) where
  source : ClientKeySource config (Client.authenticationView delivery.before)
  generation : Nat
  refines : KeyRefines (trafficGeneration source.initialDerivation generation) delivery.keys
  authentication : ClientAuthentication source

theorem client_delivery {config : Client.Config} (delivery : Client.Delivery config) :
    Nonempty (ClientDelivery delivery) := by
  obtain ⟨source, generation, refines⟩ := client_delivery_key_source delivery
  obtain ⟨authentication⟩ := client_authentication source
  exact ⟨⟨source, generation, refines, authentication⟩⟩

structure ServerDelivery {config : Server.Config}
    (delivery : Server.Authentication.Delivery config) where
  source : ServerKeySource config (Server.Authentication.view delivery.before)
  generation : Nat
  refines : KeyRefines (trafficGeneration source.initialDerivation generation) delivery.keys

theorem server_delivery {config : Server.Config} (delivery : Server.Authentication.Delivery config) :
    Nonempty (ServerDelivery delivery) := by
  obtain ⟨source, generation, refines⟩ := server_delivery_key_source delivery
  exact ⟨⟨source, generation, refines⟩⟩

/-- An actual server signing operation registered with its public credential.
Its signature-history entry uses the operation's exact unhashed transcript. -/
structure ServerSigning (keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop) where
  registered : Peers.RegisteredServer
  reachable : Agreement.ServerSource registered.call
  emission : Signing.ServerEmission registered.call
  finished : ServerFinishedEmission registered.call
  publicKey : TLS13.X509.PublicKey
  paired : keyPair emission.key publicKey

def ServerSigning.event {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signing : ServerSigning keyPair) : SignatureEmission where
  principal := signing.registered.principal
  session := signing.registered.session
  role := .server
  scheme := signing.emission.scheme.signatureScheme
  publicKey := signing.publicKey
  transcript := signing.emission.transcript
  signature := signing.emission.signature
  hash := signing.registered.call.before.suite.hash

/-- Finite signature integrity and transcript binding select a concrete
registered server call, rather than an assumed identity for the receive key. -/
theorem client_signing_source {config : Client.Config} {view : Client.State}
    {source : ClientKeySource config view} (authentication : ClientAuthentication source)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signings : List (ServerSigning keyPair)) (queries : List SignatureQuery)
    (uncompromised : TLS13.X509.PublicKey → Prop)
    (integrity : SignatureIntegrity (signings.map ServerSigning.event) queries uncompromised)
    (binding : TranscriptBinding (signings.map ServerSigning.event) queries)
    (queried : authentication.signature.query ∈ queries)
    (secret : uncompromised authentication.signature.query.publicKey) :
    ∃ signing ∈ signings,
      signing.publicKey = authentication.signature.query.publicKey ∧
      signing.emission.transcript = authentication.authentication.signatureBefore.transcript := by
  obtain ⟨event, eventMember, _, key, _, transcript, _⟩ :=
    signature_has_peer_origin integrity binding queried secret authentication.signature.accepted
  obtain ⟨signing, sourceMember, equal⟩ := List.mem_map.mp eventMember
  subst event
  exact ⟨signing, sourceMember, key, transcript⟩

theorem client_signing_principal {config : Client.Config} {view : Client.State}
    {source : ClientKeySource config view} (authentication : ClientAuthentication source)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signings : List (ServerSigning keyPair)) (queries : List SignatureQuery)
    (uncompromised : TLS13.X509.PublicKey → Prop)
    (owns : Nat → TLS13.X509.PublicKey → Prop) (principal : Nat)
    (integrity : SignatureIntegrity (signings.map ServerSigning.event) queries uncompromised)
    (binding : TranscriptBinding (signings.map ServerSigning.event) queries)
    (queried : authentication.signature.query ∈ queries)
    (secret : uncompromised authentication.signature.query.publicKey)
    (credentials : ∀ signing ∈ signings, owns signing.registered.principal signing.publicKey)
    (identity : ∀ candidate, owns candidate authentication.signature.query.publicKey → candidate = principal) :
    ∃ signing ∈ signings,
      signing.registered.principal = principal ∧
      signing.publicKey = authentication.signature.query.publicKey ∧
      signing.emission.transcript = authentication.authentication.signatureBefore.transcript := by
  obtain ⟨signing, member, key, transcript⟩ :=
    client_signing_source authentication signings queries uncompromised integrity binding queried secret
  have owner := credentials signing member
  rw [key] at owner
  exact ⟨signing, member, identity _ owner, key, transcript⟩

def client_call {config : Client.Config} {view : Client.State}
    (source : ClientKeySource config view) : Signing.ClientCall where
  before := source.finishedBefore
  finished := source.finishedMessage
  after := source.established
  wire := source.wire
  completed := source.finished

/-- A client signing event retains its complete source handshake, including
the generated ClientHello and the authenticated server Finished. -/
structure ClientSigning (keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop) where
  config : Client.Config
  view : Client.State
  source : ClientKeySource config view
  principal : Nat
  session : Nat
  bytes : ByteArray
  called : Signing.ClientAuthentication source.finishedBefore
    (source.finishedBefore.transcript ++ source.finishedMessage.encoded) bytes
  emission : Signing.ClientEmission source.finishedBefore
    (source.finishedBefore.transcript ++ source.finishedMessage.encoded) bytes
  publicKey : TLS13.X509.PublicKey
  paired : keyPair (.ed25519 emission.identity.signingKey) publicKey

def ClientSigning.event {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signing : ClientSigning keyPair) : SignatureEmission where
  principal := signing.principal
  session := signing.session
  role := .client
  scheme := .ed25519
  publicKey := signing.publicKey
  transcript := (signing.source.finishedBefore.transcript ++ signing.source.finishedMessage.encoded) ++
    signing.emission.certificate.encoded
  signature := signing.emission.signature
  hash := signing.source.finishedBefore.suite.hash

theorem server_signing_source {config : Server.Config} {view : Server.Authentication.View}
    {source : ServerKeySource config view} {policy : Server.ClientAuthPolicy}
    (peer : Peers.ServerEvidence.Peer config source.finishedBefore policy)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signings : List (ClientSigning keyPair)) (queries : List SignatureQuery)
    (uncompromised : TLS13.X509.PublicKey → Prop)
    (integrity : SignatureIntegrity (signings.map ClientSigning.event) queries uncompromised)
    (binding : TranscriptBinding (signings.map ClientSigning.event) queries)
    (queried : peer.query ∈ queries) (secret : uncompromised peer.query.publicKey) :
    ∃ signing ∈ signings,
      signing.publicKey = peer.query.publicKey ∧ signing.event.transcript = peer.signatureBefore.transcript := by
  obtain ⟨event, eventMember, _, key, _, transcript, _⟩ :=
    signature_has_peer_origin integrity binding queried secret peer.accepted
  obtain ⟨signing, sourceMember, equal⟩ := List.mem_map.mp eventMember
  subst event
  exact ⟨signing, sourceMember, key, transcript⟩

theorem server_signing_principal {config : Server.Config} {view : Server.Authentication.View}
    {source : ServerKeySource config view} {policy : Server.ClientAuthPolicy}
    (peer : Peers.ServerEvidence.Peer config source.finishedBefore policy)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signings : List (ClientSigning keyPair)) (queries : List SignatureQuery)
    (uncompromised : TLS13.X509.PublicKey → Prop)
    (owns : Nat → TLS13.X509.PublicKey → Prop) (principal : Nat)
    (integrity : SignatureIntegrity (signings.map ClientSigning.event) queries uncompromised)
    (binding : TranscriptBinding (signings.map ClientSigning.event) queries)
    (queried : peer.query ∈ queries) (secret : uncompromised peer.query.publicKey)
    (credentials : ∀ signing ∈ signings, owns signing.principal signing.publicKey)
    (identity : ∀ candidate, owns candidate peer.query.publicKey → candidate = principal) :
    ∃ signing ∈ signings,
      signing.principal = principal ∧ signing.publicKey = peer.query.publicKey ∧
      signing.event.transcript = peer.signatureBefore.transcript := by
  obtain ⟨signing, member, key, transcript⟩ :=
    server_signing_source peer signings queries uncompromised integrity binding queried secret
  have owner := credentials signing member
  rw [key] at owner
  exact ⟨signing, member, identity _ owner, key, transcript⟩

def serverFinishedDerivation {config : Client.Config} {view : Client.State}
    (source : ClientKeySource config view) : KeyDerivation :=
  ((handshakeDerivation source.shared source.helloAfter.suite).label "s hs traffic"
    (source.helloAfter.suite.hash.digest (source.helloBefore.transcript ++ source.helloMessage.encoded))).label
      "finished" ByteArray.empty

theorem ClientAuthentication.finished_derivation {config : Client.Config} {view : Client.State}
    {source : ClientKeySource config view} (authentication : ClientAuthentication source) :
    authentication.finished.query.key = (serverFinishedDerivation source).value .native := by
  have selected := authentication.finished.selected
  rw [authentication.before] at selected
  have value := Option.some.inj (selected.symm.trans
    (source.serverHandshakeSecret.trans source.helloServerSecret))
  change finishedKey authentication.finished.secret authentication.authentication.finishedBefore.suite.hash = _
  rw [authentication.before, source.suiteRetained, value]
  rfl

theorem ClientAuthentication.finished_secret {model : HaclStar.Model}
    {unknown : ByteArray → Prop} {config : Client.Config} {view : Client.State}
    {source : ClientKeySource config view} (authentication : ClientAuthentication source)
    (ffi : model.Corresponds) (shared : unknown source.shared)
    (security : PrimitiveSecrecy model unknown ((serverFinishedDerivation source).operations model)) :
    unknown authentication.finished.query.key := by
  rw [authentication.finished_derivation, ← KeyDerivation.value_corresponds model ffi]
  exact (serverFinishedDerivation source).secret shared security

theorem ClientAuthentication.finished_key_eq_server {config : Client.Config} {view : Client.State}
    {source : ClientKeySource config view} (authentication : ClientAuthentication source)
    {call : Signing.ServerCall} (emission : ServerFinishedEmission call)
    (sameShared : source.shared = emission.signing.sharedSecret)
    (sameHello : source.helloMessage = emission.signing.hello)
    (samePrefix : source.initial.state.transcript = call.transcriptPrefix)
    (sameSuite : source.finishedBefore.suite = call.before.suite)
    (principal session : Nat) :
    authentication.finished.query.key = (emission.event principal session).key := by
  rw [authentication.finished_derivation]
  have sourcePrefix := congrArg Client.State.transcript source.initialView
  change source.helloBefore.transcript = source.initial.state.transcript at sourcePrefix
  have suite := source.suiteRetained.symm.trans sameSuite
  simp only [serverFinishedDerivation, KeyDerivation.label, KeyDerivation.suite,
    handshakeDerivation, sourcePrefix, samePrefix, sameShared, sameHello, suite]
  rw [suite]
  rfl

def serverApplicationDerivation {call : Signing.ServerCall}
    (emission : ServerFinishedEmission call) : KeyDerivation :=
  applicationDerivation emission.signing.sharedSecret
    ((emission.signing.transcript ++ emission.signing.verify.encoded) ++ emission.message.encoded)
    "s ap traffic" call.before.suite

theorem ClientDelivery.key_eq_server {config : Client.Config} {delivery : Client.Delivery config}
    (session : ClientDelivery delivery) {call : Signing.ServerCall} (emission : ServerFinishedEmission call)
    (shared : session.source.shared = emission.signing.sharedSecret)
    (suite : session.source.finishedBefore.suite = call.before.suite)
    (transcript : session.authentication.authentication.finishedBefore.transcript =
      emission.signing.transcript ++ emission.signing.verify.encoded)
    (message : session.authentication.authentication.finishedMessage = emission.message) :
    delivery.keys.key =
      (aeadKeyDerivation (trafficGeneration (serverApplicationDerivation emission) session.generation)).value .native := by
  rw [session.refines.2.1]
  rw [session.authentication.before] at transcript
  rw [session.authentication.message] at message
  simp only [ClientKeySource.initialDerivation, shared, transcript, message,
    serverApplicationDerivation, suite]

theorem ClientAuthentication.signed_prefix {config : Client.Config} {view : Client.State}
    {source : ClientKeySource config view} (authentication : ClientAuthentication source)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop} {signing : ServerSigning keyPair}
    (transcript : signing.emission.transcript = authentication.authentication.signatureBefore.transcript) :
    source.finishedBefore.transcript = signing.finished.signing.transcript ++
      authentication.authentication.signatureMessage.encoded := by
  have equal := (signing.emission.inputs_equal signing.finished.signing).2.2.1
  rw [← authentication.before, authentication.authentication.signatureTranscript,
    ← transcript, equal]

theorem paired_peer_generated {model : HaclStar.Model} (ffi : model.Corresponds)
    {config : Client.Config} {view : Client.State} {source : ClientKeySource config view}
    {call : Signing.ServerCall} {server : Signing.ServerEmission call}
    (paired : Agreement.Pairing source server) :
    PeerEphemeralPublic model source.hello.selectedGroup
      (Agreement.serverPrivate call.before call.group) source.hello.keyExchange := by
  rw [paired.group, paired.serverPublic]
  have generated := paired.serverGenerated
  cases group : call.group <;>
    simp only [PeerEphemeralPublic, group, HaclStar.Model.native] at generated ⊢
  · simpa only [ffi.x25519Base] using generated
  · simpa only [ffi.p256Public] using generated
  · simpa only [ffi.ecPublic] using generated
  · simpa only [ffi.ecPublic] using generated
  · simpa only [ffi.x25519Base] using generated

def ServerSigning.identity {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signing : ServerSigning keyPair) (generation : Nat) : EpochIdentity :=
  ⟨signing.registered.principal, .server, signing.registered.session, generation⟩

/-- Registration of a producer's generated application epoch, before any
association with a receiving key. -/
def ServerSigning.epoch {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signing : ServerSigning keyPair) (generation : Nat) : KeyAssignment :=
  ⟨signing.identity generation,
    (aeadKeyDerivation (trafficGeneration (serverApplicationDerivation signing.finished)
      generation)).value .native⟩

/-- Finite primitive queries and source registrations for a selected server
flight. Ephemeral independence and secrecy concern both actual endpoints. -/
structure HandshakeContext (model : HaclStar.Model)
    {config : Client.Config} {view : Client.State} {source : ClientKeySource config view}
    (authentication : ClientAuthentication source) {call : Signing.ServerCall}
    (emission : ServerFinishedEmission call) (principal session : Nat) where
  unknown : ByteArray → Prop
  independent : ByteArray → ByteArray → Prop
  pairs : List Agreement.DhPair
  agreement : Agreement.DhAgreement model pairs
  paired : ∀ pair : Agreement.Pairing source emission.signing, pair.pair ∈ pairs
  dhQueries : List DhQuery
  dhIntegrity : DhSecrecy model unknown independent dhQueries
  dhQueried : source.dhQuery (Agreement.serverPrivate call.before call.group) ∈ dhQueries
  discipline : Discipline
  localPrincipal : Nat
  localSession : Nat
  exchange : discipline.Exchange independent
    ⟨localPrincipal, .client, localSession⟩ ⟨principal, .server, session⟩ source.hello.selectedGroup
    (source.dhQuery (Agreement.serverPrivate call.before call.group)).localPrivate
    (Agreement.serverPrivate call.before call.group)
  localSecret : unknown (source.dhQuery (Agreement.serverPrivate call.before call.group)).localPrivate
  peerSecret : unknown (Agreement.serverPrivate call.before call.group)
  finishedHkdf : PrimitiveSecrecy model unknown
    ((serverFinishedDerivation source).operations model)
  finishedHistory : List FinishedEmission
  finishedQueries : List FinishedQuery
  finishedRegistry : Nat → FinishedEmission
  finishedAssignments : List (Nat × ByteArray)
  finishedIndex : Nat
  finishedIntegrity : FinishedIntegrity finishedHistory finishedQueries unknown
  finishedBinding : FinishedTranscriptBinding finishedHistory finishedQueries
  finishedQueried : authentication.finished.query ∈ finishedQueries
  finishedRegistered : RegisteredFinished finishedRegistry finishedAssignments finishedHistory
  finishedSeparated : FinishedKeySeparation finishedAssignments
  finishedSource : (finishedIndex, (finishedRegistry finishedIndex).key) ∈ finishedAssignments
  finishedDesignated : finishedRegistry finishedIndex = emission.event principal session

structure ClientPeerContext (model : HaclStar.Model)
    {config : Client.Config} {delivery : Client.Delivery config} (session : ClientDelivery delivery)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop} (signing : ServerSigning keyPair)
    extends HandshakeContext model session.authentication signing.finished
      signing.registered.principal signing.registered.session where
  applicationHkdf : PrimitiveSecrecy model unknown
    ((aeadKeyDerivation (trafficGeneration session.source.initialDerivation session.generation)).operations model)
  prior : List Record.Encryption
  assignments : List KeyAssignment
  queries : List (Record.TrafficKeys × Record.RawRecord)
  integrity : ModelQueryIntegrity model prior unknown queries
  separated : FiniteKeySeparation assignments
  registered : RegisteredEncryptions assignments prior
  epochRegistered : signing.epoch session.generation ∈ assignments
  queried : (delivery.keys, delivery.record) ∈ queries
  schedule : List Record.RegisteredSeal
  position : Nat
  priorSeals : Record.PriorSealHistory schedule position prior

theorem HandshakeContext.ephemeral_scalars_distinct {model : HaclStar.Model}
    {config : Client.Config} {view : Client.State} {source : ClientKeySource config view}
    {authentication : ClientAuthentication source} {call : Signing.ServerCall}
    {emission : ServerFinishedEmission call} {principal session : Nat}
    (context : HandshakeContext model authentication emission principal session) :
    (source.dhQuery (Agreement.serverPrivate call.before call.group)).localPrivate ≠
      Agreement.serverPrivate call.before call.group := context.exchange.private_ne

theorem paired_finished_agreement {model : HaclStar.Model} (ffi : model.Corresponds)
    {config : Client.Config} {view : Client.State} {source : ClientKeySource config view}
    (authentication : ClientAuthentication source) {call : Signing.ServerCall}
    (emission : ServerFinishedEmission call) {principal session : Nat}
    (paired : Agreement.Pairing source emission.signing)
    (context : HandshakeContext model authentication emission principal session) :
    context.unknown source.shared ∧ source.shared = emission.signing.sharedSecret ∧
      authentication.authentication.finishedBefore.transcript =
        emission.signing.transcript ++ emission.signing.verify.encoded ∧
      authentication.authentication.finishedMessage = emission.message := by
  have shared := paired.shared_eq ffi context.agreement (context.paired paired)
  have unknownShared := context.dhIntegrity _ context.dhQueried
    (source.dhQuery_accepted ffi _ (paired_peer_generated ffi paired))
    context.exchange.independentInputs context.localSecret context.peerSecret
  have samePrefix : source.initial.state.transcript = call.transcriptPrefix :=
    paired.initialHello.transcript.trans paired.transcriptPrefix.symm
  have finishedKey := authentication.finished_key_eq_server emission shared
    paired.serverMessage samePrefix paired.suite principal session
  have finishedSecret := authentication.finished_secret ffi unknownShared context.finishedHkdf
  obtain ⟨fullTranscript, tag, _⟩ := client_finished_matches_source authentication.finished
    emission context.finishedIntegrity context.finishedBinding context.finishedQueried
    finishedSecret context.finishedRegistered context.finishedSeparated context.finishedSource
    context.finishedDesignated finishedKey
  have message := client_finished_message_eq authentication.finished emission tag
  exact ⟨unknownShared, shared, fullTranscript, message⟩

theorem client_paired_delivery_origin {model : HaclStar.Model} (ffi : model.Corresponds)
    {config : Client.Config} {delivery : Client.Delivery config} (session : ClientDelivery delivery)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop} (signing : ServerSigning keyPair)
    (transcript : signing.emission.transcript = session.authentication.authentication.signatureBefore.transcript)
    (context : ClientPeerContext model session signing) :
    ApplicationOrigin context.prior (signing.identity session.generation)
      delivery.keys delivery.record delivery.plaintext.fragment := by
  obtain ⟨paired⟩ := Agreement.client_server_pair session.source signing.reachable
    signing.finished.signing (session.authentication.signed_prefix transcript)
  obtain ⟨unknownShared, shared, fullTranscript, message⟩ := paired_finished_agreement ffi
    session.authentication signing.finished paired context.toHandshakeContext
  have sameKey := session.key_eq_server signing.finished shared paired.suite fullTranscript message
  have receiving : KeyAssignment.mk (signing.identity session.generation) delivery.keys.key ∈
      context.assignments := by
    rw [sameKey]
    exact context.epochRegistered
  have secret := client_key_secret ffi session.source session.generation session.refines
    unknownShared context.applicationHkdf
  exact client_delivery_origin delivery ffi
    ⟨context.prior, context.assignments, context.queries, context.unknown,
      context.integrity, context.separated, context.registered, receiving, context.queried, secret⟩

/-- Signature integrity selects the producer; DH, HKDF, Finished, and AEAD
integrity then establish the origin of this executable delivery. -/
theorem client_authenticated_delivery {model : HaclStar.Model} (ffi : model.Corresponds)
    {config : Client.Config} {delivery : Client.Delivery config} (session : ClientDelivery delivery)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signings : List (ServerSigning keyPair)) (queries : List SignatureQuery)
    (uncompromised : TLS13.X509.PublicKey → Prop)
    (integrity : SignatureIntegrity (signings.map ServerSigning.event) queries uncompromised)
    (binding : TranscriptBinding (signings.map ServerSigning.event) queries)
    (queried : session.authentication.signature.query ∈ queries)
    (secret : uncompromised session.authentication.signature.query.publicKey)
    (contexts : ∀ signing ∈ signings,
      signing.publicKey = session.authentication.signature.query.publicKey →
      signing.emission.transcript = session.authentication.authentication.signatureBefore.transcript →
      ClientPeerContext model session signing) :
    ∃ signing ∈ signings, ∃ context : ClientPeerContext model session signing,
      signing.publicKey = session.authentication.signature.query.publicKey ∧
      ApplicationOrigin context.prior (signing.identity session.generation)
        delivery.keys delivery.record delivery.plaintext.fragment := by
  obtain ⟨signing, member, key, transcript⟩ := client_signing_source session.authentication
    signings queries uncompromised integrity binding queried secret
  let context := contexts signing member key transcript
  exact ⟨signing, member, context, key, client_paired_delivery_origin ffi session signing transcript context⟩

theorem trafficGeneration_value_eq {model : HaclStar.Model} {first second : KeyDerivation}
    (same : first.value model = second.value model) (suite : first.suite = second.suite) (generation : Nat) :
    (trafficGeneration first generation).value model =
      (trafficGeneration second generation).value model := by
  induction generation with
  | zero => exact same
  | succ n ih => simp only [trafficGeneration, KeyDerivation.label, KeyDerivation.value, ih, trafficGeneration_suite, suite]

theorem generation_refines {first second : KeyDerivation} {generation : Nat}
    {keys : Record.TrafficKeys}
    (same : first.value .native = second.value .native) (suite : first.suite = second.suite)
    (refines : KeyRefines (trafficGeneration first generation) keys) :
    KeyRefines (trafficGeneration second generation) keys := by
  have equal := trafficGeneration_value_eq same suite generation
  refine ⟨refines.1.trans equal, refines.2.1.trans ?_, ?_⟩
  · simp only [aeadKeyDerivation, KeyDerivation.label, KeyDerivation.value, equal, trafficGeneration_suite, suite]
  · simpa only [trafficGeneration_suite, suite] using refines.2.2

def ClientSigning.identity {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signing : ClientSigning keyPair) (generation : Nat) : EpochIdentity :=
  ⟨signing.principal, .client, signing.session, generation⟩

def ClientSigning.epoch {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signing : ClientSigning keyPair) (generation : Nat) : KeyAssignment :=
  ⟨signing.identity generation,
    (aeadKeyDerivation (trafficGeneration (Agreement.clientSendingDerivation signing.source)
      generation)).value .native⟩

structure ServerPeerContext (model : HaclStar.Model)
    {config : Server.Config} {delivery : Server.Authentication.Delivery config}
    (session : ServerDelivery delivery) {policy : Server.ClientAuthPolicy}
    (peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop} (signing : ClientSigning keyPair)
    (authentication : ClientAuthentication signing.source)
    (bridge : Agreement.ServerPairing peer signing.source) where
  serverPrincipal : Nat
  serverSession : Nat
  handshake : HandshakeContext model authentication bridge.finished serverPrincipal serverSession
  applicationHkdf : PrimitiveSecrecy model handshake.unknown
    ((aeadKeyDerivation (trafficGeneration (Agreement.clientSendingDerivation signing.source)
      session.generation)).operations model)
  prior : List Record.Encryption
  assignments : List KeyAssignment
  queries : List (Record.TrafficKeys × Record.RawRecord)
  integrity : ModelQueryIntegrity model prior handshake.unknown queries
  separated : FiniteKeySeparation assignments
  registered : RegisteredEncryptions assignments prior
  epochRegistered : signing.epoch session.generation ∈ assignments
  queried : (delivery.keys, delivery.record) ∈ queries
  schedule : List Record.RegisteredSeal
  position : Nat
  priorSeals : Record.PriorSealHistory schedule position prior

theorem server_paired_delivery_origin {model : HaclStar.Model} (ffi : model.Corresponds)
    {config : Server.Config} {delivery : Server.Authentication.Delivery config}
    (session : ServerDelivery delivery) {policy : Server.ClientAuthPolicy}
    (peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop} (signing : ClientSigning keyPair)
    (authentication : ClientAuthentication signing.source)
    (bridge : Agreement.ServerPairing peer signing.source)
    (context : ServerPeerContext model session peer signing authentication bridge) :
    ApplicationOrigin context.prior (signing.identity session.generation)
      delivery.keys delivery.record delivery.plaintext.fragment := by
  obtain ⟨unknownShared, shared, transcript, message⟩ :=
    paired_finished_agreement ffi authentication bridge.finished bridge.paired context.handshake
  rw [authentication.before] at transcript
  rw [authentication.message] at message
  have selected := bridge.receiving_refines session.source.selected shared transcript message
  have initial : KeyRefines session.source.initialDerivation session.source.initialKeys :=
    deriveTrafficKeys_refines session.source.initialDerived
  have same := initial.1.symm.trans selected.1
  have refines := generation_refines same (initial.2.2.symm.trans selected.2.2) session.refines
  have secret : context.handshake.unknown delivery.keys.key := by
    apply KeyRefines.secret_key ffi refines ?_ context.applicationHkdf
    rw [trafficGeneration_root]
    exact unknownShared
  have receiving : KeyAssignment.mk (signing.identity session.generation) delivery.keys.key ∈
      context.assignments := by
    rw [refines.2.1]
    exact context.epochRegistered
  exact server_delivery_origin delivery ffi
    ⟨context.prior, context.assignments, context.queries, context.handshake.unknown,
      context.integrity, context.separated, context.registered, receiving, context.queried, secret⟩

theorem server_authenticated_delivery {model : HaclStar.Model} (ffi : model.Corresponds)
    {config : Server.Config} {delivery : Server.Authentication.Delivery config}
    (session : ServerDelivery delivery) {policy : Server.ClientAuthPolicy}
    (peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signings : List (ClientSigning keyPair)) (queries : List SignatureQuery)
    (uncompromised : TLS13.X509.PublicKey → Prop)
    (integrity : SignatureIntegrity (signings.map ClientSigning.event) queries uncompromised)
    (binding : TranscriptBinding (signings.map ClientSigning.event) queries)
    (queried : peer.query ∈ queries) (secret : uncompromised peer.query.publicKey)
    (contexts : ∀ signing ∈ signings, signing.publicKey = peer.query.publicKey →
      signing.event.transcript = peer.signatureBefore.transcript →
      ∀ authentication : ClientAuthentication signing.source,
      ∀ bridge : Agreement.ServerPairing peer signing.source,
        ServerPeerContext model session peer signing authentication bridge) :
    ∃ signing ∈ signings, ∃ authentication : ClientAuthentication signing.source,
      ∃ bridge : Agreement.ServerPairing peer signing.source,
      ∃ context : ServerPeerContext model session peer signing authentication bridge,
        signing.publicKey = peer.query.publicKey ∧
        ApplicationOrigin context.prior (signing.identity session.generation)
          delivery.keys delivery.record delivery.plaintext.fragment := by
  obtain ⟨signing, member, key, transcript⟩ := server_signing_source peer
    signings queries uncompromised integrity binding queried secret
  obtain ⟨authentication⟩ := client_authentication signing.source
  obtain ⟨bridge⟩ := Agreement.server_client_pair peer signing.source signing.emission transcript
  let context := contexts signing member key transcript authentication bridge
  exact ⟨signing, member, authentication, bridge, context, key,
    server_paired_delivery_origin ffi session peer signing authentication bridge context⟩

/-- A delivered application fragment is exactly one earlier successful seal's
input, with the same directional epoch and serialized record. -/
def SealedApplicationOrigin (schedule : List Record.RegisteredSeal) (position : Nat)
    (identity : EpochIdentity) (keys : Record.TrafficKeys) (record : Record.RawRecord)
    (bytes : ByteArray) : Prop :=
  ∃ registered ∈ schedule.take position,
    registered.sender = identity.principal ∧ registered.role = identity.role ∧
    registered.session = identity.session ∧ registered.epoch = identity.epoch ∧
    registered.source.keys.key = keys.key ∧ registered.source.contentType = .applicationData ∧
    bytes = registered.source.fragment ∧
    registered.source.wire = record.header ++ record.fragment ∧ registered.source.keys.suite = keys.suite

theorem application_seal_origin {schedule : List Record.RegisteredSeal} {position : Nat}
    {prior : List Record.Encryption} {identity : EpochIdentity} {keys : Record.TrafficKeys}
    {record : Record.RawRecord} {bytes : ByteArray}
    (history : Record.PriorSealHistory schedule position prior)
    (origin : ApplicationOrigin prior identity keys record bytes) :
    SealedApplicationOrigin schedule position identity keys record bytes := by
  obtain ⟨event, member, offset, principal, role, session, epoch, key, _, header, ciphertext,
    found, decoded, fragment, suite⟩ := origin
  obtain ⟨registered, registeredMember, equal, contentType, bytes, wire⟩ :=
    history.origins.application_source member found decoded fragment
  rw [header, ciphertext] at wire
  subst event
  exact ⟨registered, registeredMember, principal, role, session, epoch, key, contentType, bytes, wire, suite⟩

/-- For a single matching CertificateVerify exchange the finite signature
assumptions follow by inspection of the only event and the only query. -/
private theorem singleton_signature {event : SignatureEmission} {query : SignatureQuery}
    (role : event.role = query.role) (scheme : event.scheme = query.scheme)
    (key : event.publicKey = query.publicKey) (transcript : event.transcript = query.transcript)
    (hash : event.hash = query.hash) :
    SignatureIntegrity [event] [query] (fun pk => pk = event.publicKey) ∧
      TranscriptBinding [event] [query] := by
  constructor
  · intro candidate member _ _
    obtain rfl := List.mem_singleton.mp member
    exact ⟨event, List.mem_singleton_self _, scheme, key, by rw [role, transcript, hash]⟩
  · intro emitted member candidate queried _
    obtain rfl := List.mem_singleton.mp member
    obtain rfl := List.mem_singleton.mp queried
    exact ⟨hash, transcript⟩

structure ClientSecurity (model : HaclStar.Model)
    {config : Client.Config} {delivery : Client.Delivery config} (session : ClientDelivery delivery) where
  keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop
  signings : List (ServerSigning keyPair)
  queries : List SignatureQuery
  uncompromised : TLS13.X509.PublicKey → Prop
  integrity : SignatureIntegrity (signings.map ServerSigning.event) queries uncompromised
  binding : TranscriptBinding (signings.map ServerSigning.event) queries
  queried : session.authentication.signature.query ∈ queries
  secret : uncompromised session.authentication.signature.query.publicKey
  contexts : ∀ signing ∈ signings,
    signing.publicKey = session.authentication.signature.query.publicKey →
    signing.emission.transcript = session.authentication.authentication.signatureBefore.transcript →
    ClientPeerContext model session signing

/-- The canonical ServerHello in the signed transcript fixes the negotiated
hash used by the client at CertificateVerify. -/
private theorem client_signature_hash {config : Client.Config} {delivery : Client.Delivery config}
    (session : ClientDelivery delivery) {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
    (signing : ServerSigning keyPair)
    (transcript : signing.emission.transcript = session.authentication.authentication.signatureBefore.transcript) :
    signing.event.hash = session.authentication.signature.query.hash := by
  let auth := session.authentication.authentication
  obtain ⟨initial, before, message, next, started, _, accepted, canonical, _, _, _, suite, following,
    _, layout⟩ := (auth.signatureHistory.hello_selection (by rw [auth.signaturePhase]; decide)
      (by rw [auth.signaturePhase]; decide)).start_origin
  obtain ⟨hello⟩ := Client.start_hello_source started
  rw [hello.transcript, ByteArray.append_assoc] at layout
  obtain ⟨_, _, encoded⟩ := Agreement.server_signed_hellos signing.reachable signing.emission
    hello.canonical canonical (Agreement.clientHello_messageType hello) (transcript.trans layout).symm
  obtain ⟨_, _, parsed, _, _, _, _, chosen⟩ := client_hello_shared accepted
  rw [encoded] at parsed
  rw [Handshake.encodeServerHello_parsed_suite signing.emission.helloEncoded parsed,
    CipherSuite.code_roundtrip] at chosen
  exact congrArg CipherSuite.hash ((Option.some.inj chosen).trans suite.symm)

/-- A matching honest server signing and its peer context suffice for a
singleton registry. The key-pair relation alone does not specify a scheme. -/
theorem clientSecurity_nonempty {model : HaclStar.Model} {config : Client.Config}
    {delivery : Client.Delivery config} (session : ClientDelivery delivery)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop} (signing : ServerSigning keyPair)
    (key : signing.publicKey = session.authentication.signature.query.publicKey)
    (scheme : signing.event.scheme = session.authentication.signature.query.scheme)
    (transcript : signing.emission.transcript = session.authentication.authentication.signatureBefore.transcript)
    (context : ClientPeerContext model session signing) : Nonempty (ClientSecurity model session) := by
  obtain ⟨integrity, binding⟩ := singleton_signature (event := signing.event)
    (query := session.authentication.signature.query) rfl scheme key transcript
    (client_signature_hash session signing transcript)
  refine ⟨⟨keyPair, [signing], [session.authentication.signature.query], fun pk => pk = signing.publicKey,
    integrity, binding, List.mem_singleton_self _, key.symm, ?_⟩⟩
  intro candidate member _ _
  have eq := List.mem_singleton.mp member
  subst candidate
  exact context

def ClientOrigin {model : HaclStar.Model} {config : Client.Config}
    {delivery : Client.Delivery config} {session : ClientDelivery delivery}
    (security : ClientSecurity model session) : Prop :=
  ∃ signing ∈ security.signings, ∃ context : ClientPeerContext model session signing,
    signing.publicKey = session.authentication.signature.query.publicKey ∧
    ApplicationOrigin context.prior (signing.identity session.generation)
      delivery.keys delivery.record delivery.plaintext.fragment ∧
    SealedApplicationOrigin context.schedule context.position (signing.identity session.generation)
      delivery.keys delivery.record delivery.plaintext.fragment

theorem client_origin {model : HaclStar.Model} (ffi : model.Corresponds)
    {config : Client.Config} {delivery : Client.Delivery config} (session : ClientDelivery delivery)
    (security : ClientSecurity model session) : ClientOrigin security := by
  obtain ⟨signing, member, context, key, origin⟩ := client_authenticated_delivery ffi session
    security.signings security.queries security.uncompromised security.integrity security.binding
    security.queried security.secret security.contexts
  exact ⟨signing, member, context, key, origin, application_seal_origin context.priorSeals origin⟩

/-- Every byte returned by a successful fragmented run belongs to its ordered
actual record reads, whose policies and peer-output origins are established
under finite cryptographic and execution assumptions. -/
theorem client_run_authenticated {config : Client.Config} {initial out : Client.Output}
    {ops : List Client.Op} (started : Client.start config = .ok initial)
    (executed : Client.run initial.state ops = .ok out) :
    ∃ deliveries : List (Client.Delivery config), out.plaintext = Client.deliveryBytes deliveries ∧
      ∀ delivery ∈ deliveries, ∃ session : ClientDelivery delivery,
        (∀ policy, config.peerAuth = some policy →
          Nonempty (Peers.ClientIdentity session.authentication.authentication policy)) ∧
        ∀ model, model.Corresponds → ∀ security : ClientSecurity model session, ClientOrigin security := by
  obtain ⟨deliveries, bytes⟩ := Client.start_run_deliveries started executed
  refine ⟨deliveries, bytes, ?_⟩
  intro delivery _
  obtain ⟨session⟩ := client_delivery delivery
  exact ⟨session, fun _ configured => Peers.client_policy_identity
    session.authentication.authentication configured, fun _ ffi security => client_origin ffi session security⟩

/-- The exact record history fixes the queries covered by one signature
registry, including reads that contributed zero bytes. -/
theorem client_run_authenticated_shared {config : Client.Config} {initial out : Client.Output}
    {ops : List Client.Op} (started : Client.start config = .ok initial)
    (executed : Client.run initial.state ops = .ok out) :
    ∃ deliveries : List (Client.Delivery config),
      Client.RunDeliveries started ops deliveries ∧
      out.plaintext = Client.deliveryBytes deliveries ∧
      ∀ (model : HaclStar.Model), model.Corresponds →
      ∀ {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
        (signings : List (ServerSigning keyPair)) (queries : List SignatureQuery)
        (uncompromised : TLS13.X509.PublicKey → Prop),
      SignatureIntegrity (signings.map ServerSigning.event) queries uncompromised →
      TranscriptBinding (signings.map ServerSigning.event) queries →
      (∀ delivery ∈ deliveries, ∃ session : ClientDelivery delivery,
        session.authentication.signature.query ∈ queries ∧
        uncompromised session.authentication.signature.query.publicKey ∧
        Nonempty (∀ signing ∈ signings,
          signing.publicKey = session.authentication.signature.query.publicKey →
          signing.emission.transcript = session.authentication.authentication.signatureBefore.transcript →
          ClientPeerContext model session signing)) →
      ∀ delivery ∈ deliveries, ∃ session : ClientDelivery delivery,
        (∀ policy, config.peerAuth = some policy →
          Nonempty (Peers.ClientIdentity session.authentication.authentication policy)) ∧
        session.authentication.signature.query ∈ queries ∧
        uncompromised session.authentication.signature.query.publicKey ∧
        ∃ signing ∈ signings, ∃ context : ClientPeerContext model session signing,
          signing.publicKey = session.authentication.signature.query.publicKey ∧
          ApplicationOrigin context.prior (signing.identity session.generation)
            delivery.keys delivery.record delivery.plaintext.fragment ∧
          SealedApplicationOrigin context.schedule context.position (signing.identity session.generation)
            delivery.keys delivery.record delivery.plaintext.fragment := by
  obtain ⟨deliveries, trace, bytes⟩ := Client.start_run_deliveries_exact started executed
  refine ⟨deliveries, trace, bytes, ?_⟩
  intro model ffi keyPair signings queries uncompromised integrity binding covered delivery member
  obtain ⟨session, queried, secret, ⟨contexts⟩⟩ := covered delivery member
  exact ⟨session, fun _ configured => Peers.client_policy_identity session.authentication.authentication
    configured, queried, secret, client_origin ffi session
      ⟨keyPair, signings, queries, uncompromised, integrity, binding, queried, secret, contexts⟩⟩

structure ServerSecurity (model : HaclStar.Model)
    {config : Server.Config} {delivery : Server.Authentication.Delivery config}
    (session : ServerDelivery delivery) {policy : Server.ClientAuthPolicy}
    (peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy) where
  keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop
  signings : List (ClientSigning keyPair)
  queries : List SignatureQuery
  uncompromised : TLS13.X509.PublicKey → Prop
  integrity : SignatureIntegrity (signings.map ClientSigning.event) queries uncompromised
  binding : TranscriptBinding (signings.map ClientSigning.event) queries
  queried : peer.query ∈ queries
  secret : uncompromised peer.query.publicKey
  contexts : ∀ signing ∈ signings, signing.publicKey = peer.query.publicKey →
    signing.event.transcript = peer.signatureBefore.transcript →
    ∀ authentication : ClientAuthentication signing.source,
    ∀ bridge : Agreement.ServerPairing peer signing.source,
      ServerPeerContext model session peer signing authentication bridge

open Server.Authentication in
/-- Any live server transcript that is a prefix of the signed client
transcript has the same negotiated suite. Certificate processing extends
the prefix without changing the suite. -/
private theorem server_signature_suite {config : Server.Config} {state : Server.State}
    (history : History (Server.start config) state) (configured : config.clientAuth.isSome = true)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop} (signing : ClientSigning keyPair) :
    ∀ {suffix : ByteArray}, ((view state).phase = .waitingClientFinished ∨
      (view state).transcript ≠ ByteArray.empty) →
    signing.event.transcript = (view state).transcript ++ suffix →
    signing.source.finishedBefore.suite = (view state).suite := by
  induction history with
  | refl =>
    intro _ live
    rcases live with phase | nonempty
    · cases phase
    · exact (nonempty rfl).elim
  | tail prior event ih =>
    cases event with
    | unchanged same _ => rw [← same]; exact ih
    | opened => exact ih
    | keyUpdate _ called => rw [acceptKeyUpdate_view called]; exact ih
    | hello called canonical =>
      intro suffix _ transcript
      simp only [view] at transcript
      rcases (hello_frame called).2.1 with retry | waiting
      · obtain ⟨hash, _, framed, kind, bytes⟩ := hello_retry_prefix called retry
        obtain ⟨hello⟩ := Client.start_hello_source signing.source.started
        simp only [ClientSigning.event, signing.source.transcript, hello.transcript, bytes,
          ByteArray.append_assoc] at transcript
        have eq := (Agreement.canonical_prefix_unique hello.canonical framed transcript).1
        have different : Handshake.clientHelloType ≠ Handshake.messageHashType := by decide
        exact (different ((Agreement.clientHello_messageType hello).symm.trans
          ((congrArg Handshake.Message.msgType eq).trans kind))).elim
      · have policy := (prior.tail (.hello called canonical)).configured_policy (by rw [waiting]; decide)
        obtain ⟨hello⟩ := hello_negotiated prior called canonical waiting (by rw [policy]; exact configured)
        obtain ⟨finished⟩ := hello.call.finished_emission
        have enabled : hello.call.after.clientAuth = config.clientAuth :=
          (congrArg Server.State.clientAuth hello.retained).symm.trans policy
        have flight := finished.transcript
        rw [← finished.policy, enabled, configured] at flight
        simp only [Bool.true_or, ↓reduceIte] at flight
        have retained := congrArg Server.State.transcript hello.retained
        simp only [view] at retained
        rw [retained, flight] at transcript
        obtain ⟨paired⟩ := Agreement.client_server_pair_extended signing.source
          ⟨config, hello.original, hello.prepared, hello.history, hello.context⟩ finished.signing
          (clientAppended := signing.source.finishedMessage.encoded ++ signing.emission.certificate.encoded)
          (serverAppended := finished.signing.verify.encoded ++ (finished.message.encoded ++ suffix))
          (by simpa only [ClientSigning.event, ByteArray.append_assoc] using transcript)
        exact paired.suite.trans ((Server.completeClientHello_frame_shared hello.call.completed).2.1.symm.trans
          (congrArg Server.State.suite hello.retained).symm)
    | certificate phase called _ =>
      intro _ _ transcript
      simp only [view] at transcript
      cases certificateAccepted_checks called with
      | certificate _ _ _ checked =>
        cases checked <;> rw [ByteArray.append_assoc] at transcript <;> exact ih (.inl phase) transcript
      | signature _ _ _ checked =>
        cases checked; rw [ByteArray.append_assoc] at transcript; exact ih (.inl phase) transcript
    | requested phase absent _ =>
      rw [← prior.configured_policy (by rw [phase]; decide), absent] at configured
      cases configured
    | finished _ called _ =>
      intro _ live
      cases acceptClientFinished_checks called
      rcases live with phase | nonempty
      · cases phase
      · exact (nonempty rfl).elim

open Server.Authentication in
private theorem server_waiting_view {config : Server.Config} {state : Server.State}
    (history : History (Server.start config) state) :
    state.phase = .waitingClientHello → view state = view (Server.start config) := by
  induction history with
  | refl => exact fun _ => rfl
  | tail prior event ih =>
    intro phase
    cases event with
    | unchanged same _ => exact same.symm.trans (ih ((congrArg Server.State.phase same).trans phase))
    | opened => exact ih phase
    | keyUpdate prior called =>
      have current := (congrArg Server.State.phase (acceptKeyUpdate_view called)).trans prior
      cases current.symm.trans phase
    | hello called _ =>
      rcases (hello_frame called).2.1 with p | p <;> rw [p] at phase <;> cases phase
    | certificate prior called _ => cases ((authentication_frame called).1.trans prior).symm.trans phase
    | requested prior _ called => cases ((requested_frame called).1.trans prior).symm.trans phase
    | finished _ called _ => cases acceptClientFinished_checks called; cases phase

private theorem finished_size {hash : TLS13.KeySchedule.Hash} {tag : ByteArray} {msg : Handshake.Message}
    (encoded : Handshake.encodeFinished tag hash = .ok msg) : msg.encoded.size = 4 + hash.length := by
  rw [Handshake.size_encoded (encoded_finished_frame encoded)]
  unfold Handshake.encodeFinished at encoded
  split at encoded
  · rename_i size
    rw [eq_of_beq size]
  · cases encoded

section ServerContext

open Server.Authentication

variable {config : Server.Config} {delivery : Server.Authentication.Delivery config}
    {session : ServerDelivery delivery} {policy : Server.ClientAuthPolicy}
    {peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy}
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop} {signing : ClientSigning keyPair}
    (first second : Agreement.ServerPairing peer signing.source)

/-- The paired ClientHello excludes a retry, whose first frame would be a
synthetic message hash. Thus the server has its original private inputs. -/
private theorem bridge_initial :
    view first.negotiated.original = view (Server.start config) := by
  apply server_waiting_view first.negotiated.history
  obtain ⟨message, canonical, _, initial | retry, _⟩ := first.negotiated.context
  · exact initial.1
  · obtain ⟨hash, _, framed, kind, bytes⟩ := first.negotiated.history.retry_prefix retry.1
    have transcript := first.paired.transcriptPrefix.symm
    rw [retry.2, bytes, ByteArray.append_assoc] at transcript
    have eq := (Agreement.canonical_prefix_unique first.paired.initialHello.canonical framed
      (left := ByteArray.empty) (by rw [ByteArray.append_empty, transcript])).1
    have different : Handshake.clientHelloType ≠ Handshake.messageHashType := by decide
    exact (different ((Agreement.clientHello_messageType first.paired.initialHello).symm.trans
      ((congrArg Handshake.Message.msgType eq).trans kind))).elim

private theorem bridge_view :
    view first.negotiated.call.before = view second.negotiated.call.before := by
  have initial := (bridge_initial first).trans (bridge_initial second).symm
  have suite := first.paired.suite.symm.trans second.paired.suite
  rw [first.negotiated.prepared, second.negotiated.prepared, suite]
  exact congrArg (fun (state : Server.State) => { state with suite := second.negotiated.call.before.suite }) initial

private theorem bridge_hello :
    first.negotiated.call.hello = second.negotiated.call.hello := by
  have encoded := first.paired.initialHello.transcript.symm.trans second.paired.initialHello.transcript
  have eq := (Agreement.canonical_prefix_unique first.paired.initialHello.canonical
    second.paired.initialHello.canonical (left := ByteArray.empty) (right := ByteArray.empty)
    (by rw [encoded])).1
  have parsed := first.paired.clientParsed
  rw [eq] at parsed
  exact Except.ok.inj (parsed.symm.trans second.paired.clientParsed)

private theorem bridge_exchange :
    first.finished.signing.sharedSecret = second.finished.signing.sharedSecret := by
  have exchange : Signing.ServerExchange (view first.negotiated.call.before)
      first.negotiated.call.hello first.negotiated.call.group
      first.finished.signing.publicShare first.finished.signing.sharedSecret := first.finished.signing.exchange
  rw [bridge_view first second, bridge_hello first second, first.paired.group.symm.trans second.paired.group] at exchange
  exact (Prod.mk.inj (Except.ok.inj (exchange.symm.trans second.finished.signing.exchange))).2

private theorem bridge_private :
    Agreement.serverPrivate first.negotiated.call.before first.negotiated.call.group =
      Agreement.serverPrivate second.negotiated.call.before second.negotiated.call.group := by
  have preserved (state : Server.State) (group : Handshake.NamedGroup) :
      Agreement.serverPrivate (view state) group = Agreement.serverPrivate state group := by
    cases group <;> rfl
  rw [← preserved, bridge_view first second, preserved, first.paired.group.symm.trans second.paired.group]

/-- Changing the witness of pairing preserves both endpoint inputs, both
public shares and both computed shared secrets. -/
private theorem bridge_pair (paired : Agreement.Pairing signing.source second.finished.signing) :
    first.paired.pair = paired.pair := by
  have selected := first.paired.selectedClient
  have group := first.paired.group.symm.trans second.paired.group
  rw [bridge_hello first second, group] at selected
  have publicKey := Option.some.inj (selected.symm.trans paired.selectedClient)
  unfold Agreement.Pairing.pair
  rw [bridge_private first second, publicKey,
    first.paired.serverPublic.symm.trans paired.serverPublic, bridge_exchange first second, group]

private theorem bridge_flight :
    peer.certificateBefore.transcript =
      (first.finished.signing.transcript ++ first.finished.signing.verify.encoded) ++ first.finished.message.encoded := by
  have enabled : first.negotiated.call.after.clientAuth = some policy :=
    (congrArg Server.State.clientAuth first.negotiated.retained).symm.trans peer.certificatePolicy
  have bytes := first.finished.transcript
  rw [← first.finished.policy, enabled] at bytes
  simp only [Option.isSome_some, Bool.true_or, ↓reduceIte] at bytes
  have retained := congrArg Server.State.transcript first.negotiated.retained
  exact retained.trans bytes

/-- The two witnesses end in the same server flight. Since the suite fixes
the length of Finished, the preceding transcript agrees byte for byte. -/
private theorem bridge_event (principal id : Nat) :
    first.finished.event principal id = second.finished.event principal id := by
  have suite := first.paired.suite.symm.trans second.paired.suite
  have size := finished_size first.finished.encoded
  rw [suite, ← finished_size second.finished.encoded] at size
  have bytes := (ByteArray.append_eq_append_iff_of_size_eq_right size).mp
    ((bridge_flight first).symm.trans (bridge_flight second))
  have samePrefix := first.paired.transcriptPrefix.trans
    (first.paired.initialHello.transcript.symm.trans (second.paired.initialHello.transcript.trans
      second.paired.transcriptPrefix.symm))
  simp only [ServerFinishedEmission.event, suite, bytes.1, bridge_exchange first second, samePrefix,
    first.paired.serverMessage.symm.trans second.paired.serverMessage]

private theorem finished_query (a b : ClientAuthentication signing.source) :
    a.finished.query = b.finished.query := by
  have before := a.before.trans b.before.symm
  have message := a.message.trans b.message.symm
  have left := a.finished.selected
  rw [before] at left
  have secret := Option.some.inj (left.symm.trans b.finished.selected)
  have parsed := a.finished.parsed
  rw [before, message] at parsed
  have data := Except.ok.inj (parsed.symm.trans b.finished.parsed)
  simp only [ClientFinished.query, before, secret, data]

/-- Reuse the very same indexed DH, Finished and record registries when a
different proof of the handshake supplies the authentication and pairing. -/
private def bridge_context {model : HaclStar.Model}
    (a b : ClientAuthentication signing.source)
    (context : ServerPeerContext model session peer signing a first) :
    ServerPeerContext model session peer signing b second :=
  { context with handshake := {
      context.handshake with
      paired := fun pair => by
        rw [← bridge_pair first second pair]
        exact context.handshake.paired first.paired
      dhQueried := by rw [← bridge_private first second]; exact context.handshake.dhQueried
      exchange := by rw [← bridge_private first second]; exact context.handshake.exchange
      localSecret := by rw [← bridge_private first second]; exact context.handshake.localSecret
      peerSecret := by rw [← bridge_private first second]; exact context.handshake.peerSecret
      finishedQueried := by rw [← finished_query a b]; exact context.handshake.finishedQueried
      finishedDesignated := context.handshake.finishedDesignated.trans (bridge_event first second _ _) } }

end ServerContext

/-- One honest client signing and a single context for its paired handshake
suffice even though `ServerSecurity` covers all witnesses of that pairing. -/
theorem serverSecurity_nonempty {model : HaclStar.Model} {config : Server.Config}
    {delivery : Server.Authentication.Delivery config} (session : ServerDelivery delivery)
    {policy : Server.ClientAuthPolicy}
    (peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy)
    {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop} (signing : ClientSigning keyPair)
    (key : signing.publicKey = peer.query.publicKey)
    (transcript : signing.event.transcript = peer.signatureBefore.transcript)
    {authentication : ClientAuthentication signing.source}
    {bridge : Agreement.ServerPairing peer signing.source}
    (context : ServerPeerContext model session peer signing authentication bridge) :
    Nonempty (ServerSecurity model session peer) := by
  have policyEq := peer.certificateHistory.configured_policy (by rw [peer.certificatePhase]; decide)
  have configured : config.clientAuth.isSome = true := by rw [← policyEq, peer.certificatePolicy]; rfl
  have nonempty : peer.signatureBefore.transcript ≠ ByteArray.empty := by
    intro empty
    obtain ⟨hello⟩ := Client.start_hello_source signing.source.started
    simp only [ClientSigning.event, signing.source.transcript, hello.transcript, empty,
      ByteArray.append_assoc] at transcript
    have decoded := Handshake.decodeOne_frame hello.canonical
      (signing.source.helloMessage.encoded ++ (Client.transcriptMessages signing.source.following ++
        (signing.source.finishedMessage.encoded ++ signing.emission.certificate.encoded)))
    rw [transcript] at decoded
    cases decoded
  have suite := server_signature_suite peer.signatureHistory configured signing (.inr nonempty)
    (suffix := ByteArray.empty) (by rw [ByteArray.append_empty, transcript]; rfl)
  obtain ⟨integrity, binding⟩ := singleton_signature (event := signing.event) (query := peer.query)
    rfl rfl key transcript (congrArg CipherSuite.hash suite)
  refine ⟨⟨keyPair, [signing], [peer.query], fun pk => pk = signing.publicKey,
    integrity, binding, List.mem_singleton_self _, key.symm, ?_⟩⟩
  intro candidate member _ _
  have eq := List.mem_singleton.mp member
  subst candidate
  intro other paired
  exact bridge_context bridge paired authentication other context

def ServerOrigin {model : HaclStar.Model} {config : Server.Config}
    {delivery : Server.Authentication.Delivery config} {session : ServerDelivery delivery}
    {policy : Server.ClientAuthPolicy}
    {peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy}
    (security : ServerSecurity model session peer) : Prop :=
  ∃ signing ∈ security.signings, ∃ authentication : ClientAuthentication signing.source,
    ∃ bridge : Agreement.ServerPairing peer signing.source,
    ∃ context : ServerPeerContext model session peer signing authentication bridge,
      signing.publicKey = peer.query.publicKey ∧
      ApplicationOrigin context.prior (signing.identity session.generation)
        delivery.keys delivery.record delivery.plaintext.fragment ∧
      SealedApplicationOrigin context.schedule context.position (signing.identity session.generation)
        delivery.keys delivery.record delivery.plaintext.fragment

theorem server_origin {model : HaclStar.Model} (ffi : model.Corresponds)
    {config : Server.Config} {delivery : Server.Authentication.Delivery config}
    (session : ServerDelivery delivery) {policy : Server.ClientAuthPolicy}
    (peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy)
    (security : ServerSecurity model session peer) : ServerOrigin security := by
  obtain ⟨signing, member, authentication, bridge, context, key, origin⟩ :=
    server_authenticated_delivery ffi session peer security.signings security.queries
      security.uncompromised security.integrity security.binding security.queried
      security.secret security.contexts
  exact ⟨signing, member, authentication, bridge, context, key, origin,
    application_seal_origin context.priorSeals origin⟩

private theorem server_run_authenticated_exact {config : Server.Config} {out : Server.Output}
    {ops : List Server.Op} (executed : Server.run (Server.start config) ops = .ok out)
    {policy : Server.ClientAuthPolicy} (configured : config.clientAuth = some policy)
    (required : policy.required = true) :
    ∃ deliveries : List (Server.Authentication.Delivery config),
      Server.Authentication.RunDeliveries config ops deliveries ∧
      out.plaintext = Server.Authentication.deliveryBytes deliveries ∧
      ∀ delivery ∈ deliveries, ∃ session : ServerDelivery delivery,
        ∃ peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy,
          ∀ model, model.Corresponds → ∀ security : ServerSecurity model session peer, ServerOrigin security := by
  obtain ⟨deliveries, trace, bytes⟩ := Server.Authentication.start_run_deliveries_exact executed
  refine ⟨deliveries, trace, bytes, ?_⟩
  intro delivery _
  obtain ⟨session⟩ := server_delivery delivery
  obtain ⟨peer⟩ := server_authentication_required session.source configured required
  exact ⟨session, peer, fun _ ffi security => server_origin ffi session peer security⟩

/-- Required client authentication is classified at the same Finished source
that installed each read epoch, including subsequent KeyUpdate generations. -/
theorem server_run_authenticated {config : Server.Config} {out : Server.Output}
    {ops : List Server.Op} (executed : Server.run (Server.start config) ops = .ok out)
    {policy : Server.ClientAuthPolicy} (configured : config.clientAuth = some policy)
    (required : policy.required = true) :
    ∃ deliveries : List (Server.Authentication.Delivery config),
      out.plaintext = Server.Authentication.deliveryBytes deliveries ∧
      ∀ delivery ∈ deliveries, ∃ session : ServerDelivery delivery,
        ∃ peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy,
          ∀ model, model.Corresponds → ∀ security : ServerSecurity model session peer, ServerOrigin security := by
  obtain ⟨deliveries, _, bytes, evidence⟩ := server_run_authenticated_exact executed configured required
  exact ⟨deliveries, bytes, evidence⟩

/-- Required client authentication for every application read in execution
order with one shared client signing history and log of verifier queries. -/
theorem server_run_authenticated_shared {config : Server.Config} {out : Server.Output}
    {ops : List Server.Op} (executed : Server.run (Server.start config) ops = .ok out)
    {policy : Server.ClientAuthPolicy} (configured : config.clientAuth = some policy)
    (required : policy.required = true) :
    ∃ deliveries : List (Server.Authentication.Delivery config),
      Server.Authentication.RunDeliveries config ops deliveries ∧
      out.plaintext = Server.Authentication.deliveryBytes deliveries ∧
      ∀ (model : HaclStar.Model), model.Corresponds →
      ∀ {keyPair : Tls.Signing.Key → TLS13.X509.PublicKey → Prop}
        (signings : List (ClientSigning keyPair)) (queries : List SignatureQuery)
        (uncompromised : TLS13.X509.PublicKey → Prop),
      SignatureIntegrity (signings.map ClientSigning.event) queries uncompromised →
      TranscriptBinding (signings.map ClientSigning.event) queries →
      (∀ delivery ∈ deliveries, ∃ session : ServerDelivery delivery,
        ∃ peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy,
          peer.query ∈ queries ∧ uncompromised peer.query.publicKey ∧
          Nonempty (∀ signing ∈ signings, signing.publicKey = peer.query.publicKey →
            signing.event.transcript = peer.signatureBefore.transcript →
            ∀ authentication : ClientAuthentication signing.source,
            ∀ bridge : Agreement.ServerPairing peer signing.source,
              ServerPeerContext model session peer signing authentication bridge)) →
      ∀ delivery ∈ deliveries, ∃ session : ServerDelivery delivery,
        ∃ peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy,
          peer.query ∈ queries ∧ uncompromised peer.query.publicKey ∧
          ∃ signing ∈ signings, ∃ authentication : ClientAuthentication signing.source,
          ∃ bridge : Agreement.ServerPairing peer signing.source,
          ∃ context : ServerPeerContext model session peer signing authentication bridge,
            signing.publicKey = peer.query.publicKey ∧
            ApplicationOrigin context.prior (signing.identity session.generation)
              delivery.keys delivery.record delivery.plaintext.fragment ∧
            SealedApplicationOrigin context.schedule context.position (signing.identity session.generation)
              delivery.keys delivery.record delivery.plaintext.fragment := by
  obtain ⟨deliveries, trace, bytes, _⟩ := server_run_authenticated_exact executed configured required
  refine ⟨deliveries, trace, bytes, ?_⟩
  intro model ffi keyPair signings queries uncompromised integrity binding covered delivery member
  obtain ⟨session, peer, queried, secret, ⟨contexts⟩⟩ := covered delivery member
  exact ⟨session, peer, queried, secret, server_origin ffi session peer
    ⟨keyPair, signings, queries, uncompromised, integrity, binding, queried, secret, contexts⟩⟩

theorem ServerDelivery.retained_certificates {config : Server.Config}
    {delivery : Server.Authentication.Delivery config} (session : ServerDelivery delivery) :
    delivery.before.peerCertificates = session.source.established.peerCertificates := by
  have retained := congrArg Server.State.peerCertificates session.source.retained
  exact retained

/-- An optional empty certificate or an unconfigured policy remains anonymous.
Only the credential-bearing branch claims an authenticated client origin. -/
theorem server_run_classified {config : Server.Config} {out : Server.Output}
    {ops : List Server.Op} (executed : Server.run (Server.start config) ops = .ok out) :
    ∃ deliveries : List (Server.Authentication.Delivery config),
      out.plaintext = Server.Authentication.deliveryBytes deliveries ∧
      ∀ delivery ∈ deliveries, ∃ session : ServerDelivery delivery,
        (config.clientAuth = none → delivery.before.peerCertificates = #[]) ∧
        ∀ policy, config.clientAuth = some policy →
          (policy.required = false ∧ delivery.before.peerCertificates = #[]) ∨
          ∃ peer : Peers.ServerEvidence.Peer config session.source.finishedBefore policy,
            ∀ model, model.Corresponds →
              ∀ security : ServerSecurity model session peer, ServerOrigin security := by
  obtain ⟨deliveries, bytes⟩ := Server.Authentication.start_run_deliveries executed
  refine ⟨deliveries, bytes, ?_⟩
  intro delivery _
  obtain ⟨session⟩ := server_delivery delivery
  refine ⟨session, ?_, ?_⟩
  · intro disabled
    exact session.retained_certificates.trans ((server_completion session.source).unconfigured disabled)
  · intro policy configured
    rcases server_authentication_classified session.source configured with anonymous | authenticated
    · exact .inl ⟨anonymous.1, session.retained_certificates.trans anonymous.2⟩
    · obtain ⟨peer⟩ := authenticated
      exact .inr ⟨peer, fun _ ffi security => server_origin ffi session peer security⟩

end Tls.Authentication.Session
