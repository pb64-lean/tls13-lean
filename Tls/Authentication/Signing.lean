module

public import Tls.Authentication.Cryptography
public import Tls.Client
public import Tls.Server
import all Tls.Authentication.Cryptography
import all Tls.Client
import all Tls.Server
import all TLS13.X509.Signature

public section

namespace Tls.Authentication.Signing

open TLS13.X509

/-- One successful server flight construction by the executable endpoint. -/
structure ServerCall where
  before : Server.State
  hello : Handshake.ClientHello
  group : Handshake.NamedGroup
  transcriptPrefix : ByteArray
  after : Server.State
  wire : ByteArray
  completed : Server.completeClientHello before hello group transcriptPrefix = .ok (after, wire)

/-- The selected exchange operation of a server flight. -/
def ServerExchange (state : Server.State) (hello : Handshake.ClientHello)
    (group : Handshake.NamedGroup) (publicShare sharedSecret : ByteArray) : Prop :=
  Server.keyExchange state hello group = .ok (publicShare, sharedSecret)

def serverAlpn (state : Server.State) (hello : Handshake.ClientHello) : Option String :=
  Server.selectAlpn state.alpnProtocols hello.alpnProtocols

def ServerRequest (state : Server.State) (bytes : ByteArray) : Prop :=
  Server.certificateRequestFlight state = .ok bytes

/-- Exact certificate-signing inputs of one successful server flight. -/
structure ServerEmission (call : ServerCall) where
  publicShare : ByteArray
  sharedSecret : ByteArray
  hello : Handshake.Message
  extensions : Handshake.Message
  request : ByteArray
  certificate : Handshake.Message
  verify : Handshake.Message
  transcript : ByteArray
  signature : ByteArray
  exchange : ServerExchange call.before call.hello call.group publicShare sharedSecret
  helloEncoded : Handshake.encodeServerHello call.before.serverRandom
    call.hello.legacySessionId call.group publicShare = .ok hello
  extensionsEncoded : Handshake.encodeEncryptedExtensions (serverAlpn call.before call.hello) =
    .ok extensions
  requestEncoded : ServerRequest call.before request
  certificateEncoded : Handshake.encodeCertificate call.before.certificateChain = .ok certificate
  transcriptEq : transcript =
    (((call.transcriptPrefix ++ hello.encoded) ++ extensions.encoded) ++ request) ++ certificate.encoded
  signed : signature = HaclStar.Signature.ed25519Sign call.before.signingKey
    (Role.signedContent .server transcript)
  verifyEncoded : Handshake.encodeCertificateVerify Handshake.ed25519 signature = .ok verify

private theorem bind_ok {ε α β : Type} {action : Except ε α}
    {next : α → Except ε β} {returned : β}
    (success : (action >>= next) = .ok returned) :
    ∃ value, action = .ok value ∧ next value = .ok returned := by
  cases action with
  | error error => cases success
  | ok value => exact ⟨value, rfl, success⟩

private theorem guard_ok {ε α : Type} {condition : Prop} [Decidable condition]
    {error : ε} {next : PUnit → Except ε α} {returned : α}
    (success : (if condition then (pure PUnit.unit : Except ε PUnit) >>= next
      else (throw error : Except ε PUnit) >>= next) = .ok returned) :
    condition ∧ next () = .ok returned := by
  split at success
  · exact ⟨‹_›, success⟩
  · cases success

private theorem server_liftHandshake_ok {α : Type} {source : Except String α} {value : α}
    (success : Server.liftHandshake source = .ok value) : source = .ok value := by
  cases source with
  | error error => cases success
  | ok result => cases success; rfl

private theorem client_liftHandshake_ok {α : Type} {source : Except String α} {value : α}
    (success : Client.liftHandshake source = .ok value) : source = .ok value := by
  cases source with
  | error error => cases success
  | ok result => cases success; rfl

private theorem server_content {transcript content : ByteArray}
    (encoded : Signature.serverCertificateVerifyContent (HaclStar.sha256 transcript) = .ok content) :
    content = Role.signedContent .server transcript := by
  unfold Signature.serverCertificateVerifyContent at encoded
  split at encoded
  · simp only [pure_bind] at encoded
    cases encoded
    rfl
  · cases encoded

private theorem client_content {transcript content : ByteArray}
    (encoded : Signature.clientCertificateVerifyContent (HaclStar.sha256 transcript) = .ok content) :
    content = Role.signedContent .client transcript := by
  unfold Signature.clientCertificateVerifyContent at encoded
  split at encoded
  · simp only [pure_bind] at encoded
    cases encoded
    rfl
  · cases encoded

theorem ServerCall.emission (call : ServerCall) : Nonempty (ServerEmission call) := by
  have success := call.completed
  unfold Server.completeClientHello at success
  simp only [pure_bind] at success
  obtain ⟨⟨publicShare, sharedSecret⟩, exchange, success⟩ := bind_ok success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨hello, helloEncoded, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨extensions, extensionsEncoded, success⟩ := bind_ok success
  obtain ⟨request, requestEncoded, success⟩ := bind_ok success
  obtain ⟨certificate, certificateEncoded, success⟩ := bind_ok success
  split at success
  · rename_i content encoded
    obtain ⟨_, success⟩ := guard_ok success
    obtain ⟨verify, verifyEncoded, _⟩ := bind_ok success
    exact ⟨{
      publicShare, sharedSecret, hello, extensions, request, certificate, verify
      transcript := (((call.transcriptPrefix ++ hello.encoded) ++ extensions.encoded) ++ request) ++
        certificate.encoded
      signature := HaclStar.Signature.ed25519Sign call.before.signingKey content
      exchange
      helloEncoded := server_liftHandshake_ok helloEncoded
      extensionsEncoded := server_liftHandshake_ok extensionsEncoded
      requestEncoded
      certificateEncoded := server_liftHandshake_ok certificateEncoded
      transcriptEq := rfl
      signed := congrArg (HaclStar.Signature.ed25519Sign call.before.signingKey)
        (server_content encoded)
      verifyEncoded := server_liftHandshake_ok verifyEncoded }⟩
  · cases success

theorem ServerEmission.verifier_message {call : ServerCall} (emission : ServerEmission call) :
    Handshake.parseCertificateVerify emission.verify = .ok {
      algorithm := Handshake.ed25519, signature := emission.signature,
      encoded := emission.verify.encoded } :=
  Handshake.encodeCertificateVerify_parse emission.verifyEncoded

/-- The executable client authentication-flight call. -/
def ClientAuthentication (state : Client.State) (transcript bytes : ByteArray) : Prop :=
  Client.clientAuthentication state transcript = .ok bytes

/-- Exact certificate-signing inputs of an authenticated client flight. -/
structure ClientEmission (state : Client.State) (transcriptPrefix bytes : ByteArray) where
  identity : Identity
  certificate : Handshake.Message
  verify : Handshake.Message
  signature : ByteArray
  requested : state.certificateRequested = true
  permitted : state.clientSignaturePermitted = true
  selected : state.identity = some identity
  certificateEncoded : Handshake.encodeClientCertificate identity.certificateChain = .ok certificate
  signed : signature = HaclStar.Signature.ed25519Sign identity.signingKey
    (Role.signedContent .client (transcriptPrefix ++ certificate.encoded))
  verifyEncoded : Handshake.encodeCertificateVerify Handshake.ed25519 signature = .ok verify
  bytesEq : bytes = certificate.encoded ++ verify.encoded

inductive ClientFlight (state : Client.State) (transcriptPrefix : ByteArray) : ByteArray → Prop where
  | notRequested (notRequested : state.certificateRequested = false) :
      ClientFlight state transcriptPrefix ByteArray.empty
  | anonymous {certificate : Handshake.Message}
      (requested : state.certificateRequested = true)
      (noIdentity : (if state.clientSignaturePermitted then state.identity else none) = none)
      (encoded : Handshake.encodeClientCertificate #[] = .ok certificate) :
      ClientFlight state transcriptPrefix certificate.encoded
  | signed {bytes : ByteArray} (emission : ClientEmission state transcriptPrefix bytes) :
      ClientFlight state transcriptPrefix bytes

theorem client_authentication_flight {state : Client.State} {transcriptPrefix bytes : ByteArray}
    (success : ClientAuthentication state transcriptPrefix bytes) :
    ClientFlight state transcriptPrefix bytes := by
  unfold ClientAuthentication Client.clientAuthentication at success
  dsimp only at success
  split at success
  · rename_i notRequested
    cases success
    exact .notRequested (by simpa using notRequested)
  · rename_i requested
    simp only [pure_bind] at success
    obtain ⟨certificate, certificateEncoded, success⟩ := bind_ok success
    cases selected : (if state.clientSignaturePermitted then state.identity else none) with
    | none =>
      simp only [selected] at success certificateEncoded
      cases success
      exact .anonymous (by simpa using requested) selected
        (client_liftHandshake_ok certificateEncoded)
    | some identity =>
      simp only [selected] at success certificateEncoded
      obtain ⟨content, encoded, success⟩ := bind_ok success
      obtain ⟨verify, verifyEncoded, success⟩ := bind_ok success
      cases success
      have permitted : state.clientSignaturePermitted = true := by
        split at selected
        · assumption
        · cases selected
      have identitySelected : state.identity = some identity := by
        simpa only [permitted, ↓reduceIte] using selected
      exact .signed {
        identity, certificate, verify
        signature := HaclStar.Signature.ed25519Sign identity.signingKey content
        requested := by simpa using requested
        permitted
        selected := identitySelected
        certificateEncoded := client_liftHandshake_ok certificateEncoded
        signed := congrArg (HaclStar.Signature.ed25519Sign identity.signingKey)
          (client_content (client_liftHandshake_ok encoded))
        verifyEncoded := client_liftHandshake_ok verifyEncoded
        bytesEq := rfl }

/-- One successful client Finished flight construction. -/
structure ClientCall where
  before : Client.State
  finished : Handshake.Message
  after : Client.State
  wire : ByteArray
  completed : Client.completeServerHandshake before finished = .ok (after, wire)

theorem ClientCall.authentication (call : ClientCall) :
    ∃ bytes, ClientAuthentication call.before (call.before.transcript ++ call.finished.encoded) bytes ∧
      ClientFlight call.before (call.before.transcript ++ call.finished.encoded) bytes := by
  have success := call.completed
  unfold Client.completeServerHandshake at success
  simp only [pure_bind] at success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨bytes, authentication, _⟩ := bind_ok success
  exact ⟨bytes, authentication, client_authentication_flight authentication⟩

theorem ClientEmission.verifier_message {state : Client.State} {transcriptPrefix bytes : ByteArray}
    (emission : ClientEmission state transcriptPrefix bytes) :
    Handshake.parseCertificateVerify emission.verify = .ok {
      algorithm := Handshake.ed25519, signature := emission.signature,
      encoded := emission.verify.encoded } :=
  Handshake.encodeCertificateVerify_parse emission.verifyEncoded

end Tls.Authentication.Signing
