module

public import Tls.Authentication.Primitives
public import TLS13.X509.Signature
public import Tls.Record.Authentication
public import Tls.Authentication.Bytes
import all TLS13.X509.Signature
import all Init.Data.String.Defs

set_option backward.do.legacy true

public section

namespace Tls.Authentication

open TLS13.X509

def Role.signaturePrefix : Role → ByteArray
  | .client => ((ByteArray.mk (Array.replicate 64 0x20)) ++
      "TLS 1.3, client CertificateVerify".toUTF8).push 0
  | .server => ((ByteArray.mk (Array.replicate 64 0x20)) ++
      "TLS 1.3, server CertificateVerify".toUTF8).push 0

def Role.signedContent (role : Role) (transcript : ByteArray)
    (hash : TLS13.KeySchedule.Hash := .sha256) : ByteArray :=
  role.signaturePrefix ++ hash.digest transcript

theorem Role.signaturePrefix_injective {left right : Role}
    (same : left.signaturePrefix = right.signaturePrefix) : left = right := by
  have different : Role.signaturePrefix .client ≠ Role.signaturePrefix .server := by
    intro equal
    have data := congrArg ByteArray.data equal
    simp only [Role.signaturePrefix, ByteArray.data_push, Array.push_inj_left,
      ByteArray.data_append, Array.append_right_inj] at data
    have bytes := ByteArray.ext data
    have strings := String.toByteArray_inj.mp bytes
    exact (by decide : "TLS 1.3, client CertificateVerify" ≠ "TLS 1.3, server CertificateVerify") strings
  cases left <;> cases right
  · rfl
  · exact False.elim (different same)
  · exact False.elim (different same.symm)
  · rfl

theorem Role.signedContent_parts {left right : Role} {first second : ByteArray}
    {firstHash secondHash : TLS13.KeySchedule.Hash}
    (same : left.signedContent first firstHash = right.signedContent second secondHash) :
    left = right ∧ firstHash.digest first = secondHash.digest second := by
  have lengths : left.signaturePrefix.size = right.signaturePrefix.size := by
    cases left <;> cases right <;> decide
  have roles := Role.signaturePrefix_injective (ByteArray.append_inj_left same lengths)
  cases roles
  exact ⟨rfl, (ByteArray.append_right_inj left.signaturePrefix).mp same⟩

def serverSignatureScheme : Signature.CertificateVerifyScheme → Signature.Scheme :=
  Signature.CertificateVerifyScheme.signatureScheme

theorem server_verification_checks_signed_content (scheme : Signature.CertificateVerifyScheme)
    (spki : SubjectPublicKeyInfo) (transcript signature : ByteArray)
    (hash : TLS13.KeySchedule.Hash) (accepted : Signature.verifyServerCertificateVerify scheme spki
      (hash.digest transcript) signature hash = true) :
    Signature.verify (serverSignatureScheme scheme) spki.key (Role.signedContent .server transcript hash) signature = true := by
  unfold Signature.verifyServerCertificateVerify at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · rename_i content encoded
      unfold Signature.serverCertificateVerifyContent at encoded
      split at encoded
      · simp only [pure_bind] at encoded
        cases encoded
        cases scheme <;> exact accepted
      · cases encoded

theorem client_verification_checks_signed_content (scheme : Signature.CertificateVerifyScheme)
    (spki : SubjectPublicKeyInfo)
    (transcript signature : ByteArray)
    (hash : TLS13.KeySchedule.Hash) (accepted : Signature.verifyClientCertificateVerify spki
      (hash.digest transcript) signature hash scheme = true) :
    Signature.verify scheme.signatureScheme spki.key
      (Role.signedContent .client transcript hash) signature = true := by
  have verified := (Bool.and_eq_true_iff.mp accepted).2
  split at verified
  · cases verified
  · rename_i content encoded
    unfold Signature.clientCertificateVerifyContent at encoded
    split at encoded
    · simp only [pure_bind] at encoded
      cases encoded
      exact verified
    · cases encoded

/-- An honest signing event in one finite execution history. `origin` records
the actual signing operation; the public principal-to-key mapping is separate. -/
structure SignatureEmission where
  principal : Nat
  session : Nat
  role : Role
  scheme : Signature.Scheme
  publicKey : PublicKey
  transcript : ByteArray
  signature : ByteArray
  hash : TLS13.KeySchedule.Hash := .sha256

structure SignatureQuery where
  role : Role
  scheme : Signature.Scheme
  publicKey : PublicKey
  transcript : ByteArray
  signature : ByteArray
  hash : TLS13.KeySchedule.Hash := .sha256

def SignatureQuery.Accepted (query : SignatureQuery) : Prop :=
  Signature.verify query.scheme query.publicKey (query.role.signedContent query.transcript query.hash) query.signature = true

/-- Signature unforgeability, restricted to the finite verifier queries and
uncompromised keys of this execution. It identifies the exact signed bytes. -/
def SignatureIntegrity (history : List SignatureEmission) (queries : List SignatureQuery)
    (uncompromised : PublicKey → Prop) : Prop :=
  ∀ query ∈ queries, uncompromised query.publicKey → query.Accepted →
    ∃ event ∈ history, event.scheme = query.scheme ∧ event.publicKey = query.publicKey ∧
      event.role.signedContent event.transcript event.hash = query.role.signedContent query.transcript query.hash

/-- No collision among the transcript digests compared in this finite run.
No global injectivity of either hash over arbitrary byte arrays is assumed. -/
def TranscriptBinding (history : List SignatureEmission) (queries : List SignatureQuery) : Prop :=
  ∀ event ∈ history, ∀ query ∈ queries,
    event.hash.digest event.transcript = query.hash.digest query.transcript →
      event.hash = query.hash ∧ event.transcript = query.transcript

/-- Interpretation of the signing events as actual honest primitive calls. -/
def SigningOrigins (origin : Nat → Nat → Signature.Scheme → PublicKey → ByteArray → ByteArray → Prop)
    (history : List SignatureEmission) : Prop :=
  ∀ event ∈ history, origin event.principal event.session event.scheme event.publicKey
    (event.role.signedContent event.transcript event.hash) event.signature

/-- An accepted TLS signature identifies a signing session with the same role,
key, and complete transcript, under finite-run integrity assumptions. -/
theorem signature_has_peer_origin {history : List SignatureEmission} {queries : List SignatureQuery}
    {uncompromised : PublicKey → Prop} {query : SignatureQuery}
    (integrity : SignatureIntegrity history queries uncompromised)
    (binding : TranscriptBinding history queries)
    (queried : query ∈ queries) (secret : uncompromised query.publicKey)
    (accepted : query.Accepted) :
    ∃ event ∈ history, event.scheme = query.scheme ∧ event.publicKey = query.publicKey ∧
      event.role = query.role ∧ event.transcript = query.transcript ∧ event.hash = query.hash := by
  obtain ⟨event, member, scheme, key, content⟩ := integrity query queried secret accepted
  obtain ⟨role, digest⟩ := Role.signedContent_parts content
  have bound := binding event member query queried digest
  exact ⟨event, member, scheme, key, role, bound.2, bound.1⟩

/-- The credential-to-principal mapping is an explicit trust-policy premise;
it is not inferred from an unauthenticated subject name. -/
theorem signature_authenticates_principal
    {history : List SignatureEmission} {queries : List SignatureQuery}
    {uncompromised : PublicKey → Prop} {query : SignatureQuery}
    {owns : Nat → PublicKey → Prop} {principal : Nat}
    {origin : Nat → Nat → Signature.Scheme → PublicKey → ByteArray → ByteArray → Prop}
    (integrity : SignatureIntegrity history queries uncompromised)
    (binding : TranscriptBinding history queries)
    (queried : query ∈ queries) (secret : uncompromised query.publicKey)
    (accepted : query.Accepted)
    (sources : SigningOrigins origin history)
    (emissions : ∀ event ∈ history, owns event.principal event.publicKey)
    (unique : ∀ candidate, owns candidate query.publicKey → candidate = principal) :
    ∃ event ∈ history, event.principal = principal ∧ event.role = query.role ∧
      event.scheme = query.scheme ∧ event.publicKey = query.publicKey ∧
      event.transcript = query.transcript ∧
      origin principal event.session query.scheme query.publicKey
        (query.role.signedContent query.transcript query.hash) event.signature := by
  obtain ⟨event, member, scheme, key, role, transcript, hash⟩ :=
    signature_has_peer_origin integrity binding queried secret accepted
  have owner : owns event.principal query.publicKey := key ▸ emissions event member
  have mapped := unique event.principal owner
  have source := sources event member
  rw [mapped, scheme, key, role, transcript, hash] at source
  exact ⟨event, member, mapped, role, scheme, key, transcript, source⟩

end Tls.Authentication
