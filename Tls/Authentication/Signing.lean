module
import all HaclStar.ECDSA

public import Tls.Authentication.Cryptography
public import Tls.Client
public import Tls.Server
public import Tls.Signing.Laws
import all Tls.Authentication.Cryptography
import all Tls.Client
import all Tls.Server
import all TLS13.X509.Signature

set_option backward.do.legacy true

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

noncomputable def serverAlpn (state : Server.State) (hello : Handshake.ClientHello) : Option String :=
  Server.selectAlpn state.alpnProtocols hello.alpnProtocolBytes

def ServerRequest (state : Server.State) (bytes : ByteArray) : Prop :=
  Server.certificateRequestFlight state = .ok bytes

def ServerCredential (state : Server.State) (hello : Handshake.ClientHello)
    (spki : SubjectPublicKeyInfo) : Prop :=
  Server.checkCertificateConfig state hello = .ok spki

/-- Exact certificate-signing inputs of one successful server flight. -/
structure ServerEmission (call : ServerCall) where
  key : Tls.Signing.Key
  spki : SubjectPublicKeyInfo
  scheme : Tls.Signing.Scheme
  publicShare : ByteArray
  sharedSecret : ByteArray
  hello : Handshake.Message
  extensions : Handshake.Message
  request : ByteArray
  certificate : Handshake.Message
  verify : Handshake.Message
  transcript : ByteArray
  signature : ByteArray
  keySelected : call.before.signingKey = some key
  credential : ServerCredential call.before call.hello spki
  schemeSelected : Server.checkSignatureOffer call.before call.hello spki = .ok scheme
  exchange : ServerExchange call.before call.hello call.group publicShare sharedSecret
  helloEncoded : Handshake.encodeServerHello call.before.serverRandom
    call.hello.legacySessionId call.group publicShare call.before.suite.code = .ok hello
  alpnSatisfied : call.before.requireAlpn = true →
    (serverAlpn call.before call.hello).isSome = true
  extensionsEncoded : Handshake.encodeEncryptedExtensions (serverAlpn call.before call.hello) =
    .ok extensions
  requestEncoded : ServerRequest call.before request
  certificateEncoded : Handshake.encodeCertificate call.before.certificateChain = .ok certificate
  transcriptEq : transcript =
    (((call.transcriptPrefix ++ hello.encoded) ++ extensions.encoded) ++ request) ++ certificate.encoded
  signed : Tls.Signing.sign key scheme
    (Role.signedContent .server transcript call.before.suite.hash)
    call.before.signingEntropy call.before.allowWeakRSA = .ok signature
  verifyEncoded : Handshake.encodeCertificateVerify scheme.code signature = .ok verify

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

private theorem server_content {transcript content : ByteArray} {hash : TLS13.KeySchedule.Hash}
    (encoded : Signature.serverCertificateVerifyContent (hash.digest transcript) hash = .ok content) :
    content = Role.signedContent .server transcript hash := by
  unfold Signature.serverCertificateVerifyContent at encoded
  split at encoded
  · simp only [pure_bind] at encoded
    cases encoded
    rfl
  · cases encoded

private theorem client_content {transcript content : ByteArray} {hash : TLS13.KeySchedule.Hash}
    (encoded : Signature.clientCertificateVerifyContent (hash.digest transcript) hash = .ok content) :
    content = Role.signedContent .client transcript hash := by
  unfold Signature.clientCertificateVerifyContent at encoded
  split at encoded
  · simp only [pure_bind] at encoded
    cases encoded
    rfl
  · cases encoded

theorem ServerCall.emission (call : ServerCall) : Nonempty (ServerEmission call) := by
  have success := call.completed
  unfold Server.completeClientHello at success
  obtain ⟨⟨publicShare, sharedSecret⟩, exchange, success⟩ := bind_ok success
  unfold Server.completeCertificateFlight at success
  simp only [pure_bind] at success
  obtain ⟨alpn, success⟩ := guard_ok success
  obtain ⟨spki, credential, success⟩ := bind_ok success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨scheme, schemeSelected, success⟩ := bind_ok success
  have keyPresent : ∃ key, call.before.signingKey = some key := by
    cases keySelected : call.before.signingKey with
    | none => simp only [keySelected] at success; cases success
    | some key => exact ⟨key, rfl⟩
  obtain ⟨key, keySelected⟩ := keyPresent
  simp only [keySelected] at success
  obtain ⟨hello, helloEncoded, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨extensions, extensionsEncoded, success⟩ := bind_ok success
  obtain ⟨request, requestEncoded, success⟩ := bind_ok success
  obtain ⟨certificate, certificateEncoded, success⟩ := bind_ok success
  split at success
  · rename_i content encoded
    obtain ⟨signature, signed, success⟩ := bind_ok success
    obtain ⟨verify, verifyEncoded, _⟩ := bind_ok success
    exact ⟨{
      key, spki, scheme, credential, keySelected, schemeSelected
      publicShare, sharedSecret, hello, extensions, request, certificate, verify
      transcript := (((call.transcriptPrefix ++ hello.encoded) ++ extensions.encoded) ++ request) ++
        certificate.encoded
      signature
      exchange
      helloEncoded := server_liftHandshake_ok helloEncoded
      alpnSatisfied := by
        intro required
        simpa [required, serverAlpn] using alpn
      extensionsEncoded := server_liftHandshake_ok extensionsEncoded
      requestEncoded
      certificateEncoded := server_liftHandshake_ok certificateEncoded
      transcriptEq := rfl
      signed := by simpa only [server_content encoded] using Server.signClientFlight_ok signed
      verifyEncoded := server_liftHandshake_ok verifyEncoded }⟩
  · cases success

theorem ServerEmission.verifier_message {call : ServerCall} (emission : ServerEmission call) :
    Handshake.parseCertificateVerify emission.verify = .ok {
      algorithm := emission.scheme.code, signature := emission.signature,
      encoded := emission.verify.encoded } :=
  Handshake.encodeCertificateVerify_parse emission.verifyEncoded

/-- The actual server signing call produced a bounded TLS signature. -/
theorem ServerEmission.signature_bound {call : ServerCall} (emission : ServerEmission call) :
    emission.signature.size ≤ emission.key.signatureBound := Tls.Signing.sign_bound emission.signed

/-- P-256 signing-origin evidence names the precise native nonce, scalar
output, and strict verifier parse of the transmitted DER bytes. -/
theorem ServerEmission.p256_native {call : ServerCall} (emission : ServerEmission call)
    {scalar : ByteArray} (selected : emission.key = .p256 scalar) :
    ∃ nonce raw,
      call.before.signingEntropy.nonce.orElse (fun _ => Tls.Signing.rfc6979Nonce .p256 scalar
        (HaclStar.sha256 (Role.signedContent .server emission.transcript call.before.suite.hash))) = some nonce ∧
      Tls.Signing.validNonce nonce = true ∧
      HaclStar.Signature.ecdsaP256Sha256Sign scalar
        (Role.signedContent .server emission.transcript call.before.suite.hash) nonce = some raw ∧
      TLS13.X509.Signature.parseECDSAP256Signature emission.signature =
        .ok (raw.extract 0 32, raw.extract 32 64) := by
  have signed := emission.signed
  rw [selected] at signed
  obtain ⟨nonce, raw, captured, valid, native, encoded⟩ := Tls.Signing.sign_p256 signed
  exact ⟨nonce, raw, captured, valid, native, Tls.Signing.encode_roundtrip encoded⟩

/-- Larger ECDSA identities retain the actual independent signature digest,
owned nonce and native result parsed from the transmitted DER signature. -/
theorem ServerEmission.p384_native {call : ServerCall} (emission : ServerEmission call)
    {scalar : ByteArray} (selected : emission.key = .p384 scalar) :
    ∃ nonce raw,
      call.before.signingEntropy.nonce.orElse (fun _ => Tls.Signing.rfc6979Nonce .p384 scalar
        (HaclStar.sha384 (Role.signedContent .server emission.transcript call.before.suite.hash))) = some nonce ∧
      HaclStar.ECDSA.validScalar .p384 nonce = true ∧
      HaclStar.ECDSA.signDigest .p384 scalar
        (HaclStar.sha384 (Role.signedContent .server emission.transcript call.before.suite.hash)) nonce = some raw ∧
      TLS13.X509.Signature.parseECDSASignature .p384 emission.signature =
        .ok (raw.extract 0 48, raw.extract 48 96) := by
  have signed := emission.signed
  rw [selected] at signed
  obtain ⟨nonce, raw, captured, valid, _, native, encoded⟩ := Tls.Signing.sign_p384 signed
  exact ⟨nonce, raw, captured, valid, native, Tls.Signing.encode_ecdsa_roundtrip encoded⟩

theorem ServerEmission.p521_native {call : ServerCall} (emission : ServerEmission call)
    {scalar : ByteArray} (selected : emission.key = .p521 scalar) :
    ∃ nonce raw,
      call.before.signingEntropy.nonce.orElse (fun _ => Tls.Signing.rfc6979Nonce .p521 scalar
        (HaclStar.sha512 (Role.signedContent .server emission.transcript call.before.suite.hash))) = some nonce ∧
      HaclStar.ECDSA.validScalar .p521 nonce = true ∧
      HaclStar.ECDSA.signDigest .p521 scalar
        (HaclStar.sha512 (Role.signedContent .server emission.transcript call.before.suite.hash)) nonce = some raw ∧
      TLS13.X509.Signature.parseECDSASignature .p521 emission.signature =
        .ok (raw.extract 0 66, raw.extract 66 132) := by
  have signed := emission.signed
  rw [selected] at signed
  obtain ⟨nonce, raw, captured, valid, _, native, encoded⟩ := Tls.Signing.sign_p521 signed
  exact ⟨nonce, raw, captured, valid, native, Tls.Signing.encode_ecdsa_roundtrip encoded⟩

/-- RSA origin names the exact selected hash, public encoding, explicit salt
and blinding consumed by the successful native operation. -/
theorem ServerEmission.rsa_native {call : ServerCall} (emission : ServerEmission call)
    {material : HaclStar.RSA.Key} (selected : emission.key = .rsa material) :
    ∃ hash pool blind encoded input,
      emission.scheme.rsaHash? = some hash ∧ call.before.signingEntropy.nonce = some pool ∧
      pool.size = 64 ∧ call.before.signingEntropy.blind = some blind ∧
      TLS13.X509.RSA.encodePSS hash
        (hash.digest (Role.signedContent .server emission.transcript call.before.suite.hash))
        (pool.extract 0 hash.length) (Tls.Signing.rsaBits material - 1) = .ok encoded ∧
      TLS13.X509.RSA.i2osp (TLS13.X509.RSA.os2ip encoded) material.n.size = .ok input ∧
      HaclStar.RSA.privateOp material input blind = some emission.signature ∧
      emission.signature.size = material.n.size := by
  have called := emission.signed
  rw [selected] at called
  exact Tls.Signing.sign_rsa called

/-- The executable client authentication-flight call. -/
def ClientAuthentication (state : Client.State) (transcript bytes : ByteArray) : Prop :=
  Client.clientAuthentication state transcript = .ok bytes

/-- Exact certificate-signing inputs of an authenticated client flight. -/
structure ClientEmission (state : Client.State) (transcriptPrefix bytes : ByteArray) where
  identity : Identity
  scheme : Tls.Signing.Scheme
  certificate : Handshake.Message
  verify : Handshake.Message
  signature : ByteArray
  requested : state.certificateRequested = true
  selected : state.identity = some identity
  schemeSelected : Tls.Signing.selectScheme identity.signingKey
    (Tls.Signing.compatibleOffers identity.subjectPublicKeyInfo state.clientSignatureAlgorithms) = some scheme
  certificateEncoded : Handshake.encodeClientCertificate identity.certificateChain = .ok certificate
  signed : Tls.Signing.sign identity.signingKey scheme
    (Role.signedContent .client (transcriptPrefix ++ certificate.encoded) state.suite.hash)
    state.clientSigningEntropy = .ok signature
  verifyEncoded : Handshake.encodeCertificateVerify scheme.code signature = .ok verify
  bytesEq : bytes = certificate.encoded ++ verify.encoded

inductive ClientFlight (state : Client.State) (transcriptPrefix : ByteArray) : ByteArray → Prop where
  | notRequested (notRequested : state.certificateRequested = false) :
      ClientFlight state transcriptPrefix ByteArray.empty
  | anonymous {certificate : Handshake.Message}
      (requested : state.certificateRequested = true)
      (noIdentity : state.clientCredential? = none)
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
    cases selected : state.clientCredential? with
    | none =>
      simp only [selected] at success certificateEncoded
      cases success
      exact .anonymous (by simpa using requested) selected
        (client_liftHandshake_ok certificateEncoded)
    | some pair =>
      obtain ⟨identity, scheme⟩ := pair
      simp only [selected] at success certificateEncoded
      obtain ⟨content, encoded, success⟩ := bind_ok success
      obtain ⟨signature, signed, success⟩ := bind_ok success
      obtain ⟨verify, verifyEncoded, success⟩ := bind_ok success
      cases success
      unfold Client.State.clientCredential? at selected
      obtain ⟨_, identitySelected, selected⟩ := Option.bind_eq_some_iff.mp selected
      obtain ⟨_, schemeSelected, selected⟩ := Option.bind_eq_some_iff.mp selected
      cases selected
      exact .signed {
        identity, scheme, certificate, verify, signature
        requested := by simpa using requested
        selected := identitySelected
        schemeSelected
        certificateEncoded := client_liftHandshake_ok certificateEncoded
        signed := by
          simpa only [client_content (client_liftHandshake_ok encoded)] using
            client_liftHandshake_ok signed
        verifyEncoded := client_liftHandshake_ok verifyEncoded
        bytesEq := rfl }

/-- The signed client scheme was offered by the server and permitted by the
selected identity. -/
theorem ClientEmission.scheme_offered {state : Client.State} {transcriptPrefix bytes : ByteArray}
    (emission : ClientEmission state transcriptPrefix bytes) :
    state.clientSignatureAlgorithms.contains emission.scheme.code = true ∧
    emission.identity.signingKey.supports emission.scheme = true :=
  ⟨Tls.Signing.compatibleOffers_subset (Tls.Signing.selectScheme_offered emission.schemeSelected),
    Tls.Signing.sign_supported emission.signed⟩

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
      algorithm := emission.scheme.code, signature := emission.signature,
      encoded := emission.verify.encoded } :=
  Handshake.encodeCertificateVerify_parse emission.verifyEncoded

end Tls.Authentication.Signing
