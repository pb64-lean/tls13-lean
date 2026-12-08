module

public import TLS13.X509.Hostname
import all TLS13.X509.Hostname
import Std.Tactic

set_option backward.do.legacy true

public section

namespace TLS13.X509.Hostname

/-- Remove the optional final root-label separator from a DNS reference. -/
noncomputable def normalizedDNSName (host : String) : String :=
  let bytes := host.toUTF8
  if bytes.get! (bytes.size - 1) == 0x2e then
    String.fromUTF8! (bytes.extract 0 (bytes.size - 1))
  else host

/-- The reference-name syntax accepted for DNS identities. -/
def DNSReference (host : String) : Prop :=
  validDNSReference host = true

/-- The selected certificate identity, preserving the SAN preference and
the separation between IP addresses and DNS names. -/
inductive IdentityMatch (host : String) (leaf : Certificate) : Prop
  | ip {address san} :
      parseIPLiteral host = some address →
      leaf.tbsCertificate.extensions.subjectAltName = some san →
      address ∈ san.value.ipAddresses →
      IdentityMatch host leaf
  | dnsSAN {san name} :
      parseIPLiteral host = none →
      DNSReference (normalizedDNSName host) →
      leaf.tbsCertificate.extensions.subjectAltName = some san →
      name ∈ san.value.dnsNames →
      dnsNameMatches name (normalizedDNSName host) = true →
      IdentityMatch host leaf
  | commonName {name} :
      parseIPLiteral host = none →
      DNSReference (normalizedDNSName host) →
      leaf.tbsCertificate.extensions.subjectAltName = none →
      leaf.tbsCertificate.subject.commonNames[0]? = some name →
      dnsNameMatches name (normalizedDNSName host) = true →
      IdentityMatch host leaf

/-- An accepted nonempty ASCII reference and its selected certificate identity. -/
structure IdentityEvidence (host : String) (leaf : Certificate) : Prop where
  nonempty : host.isEmpty = false
  ascii : ∀ octet ∈ host.toUTF8.data, octet < 0x80
  noNul : ∀ octet ∈ host.toUTF8.data, octet ≠ 0
  identity : IdentityMatch host leaf

private theorem except_bind_success {ε α β : Type} {action : Except ε α}
    {next : α → Except ε β} {returned : β}
    (success : (action >>= next) = .ok returned) :
    ∃ value, action = .ok value ∧ next value = .ok returned := by
  cases action with
  | error error => cases success
  | ok value => exact ⟨value, rfl, success⟩

private theorem validateHost_identity {host checked : String}
    (success : validateHost host = .ok checked) :
    checked = host ∧ host.isEmpty = false ∧
      (∀ octet ∈ host.toUTF8.data, octet < 0x80) ∧
      (∀ octet ∈ host.toUTF8.data, octet ≠ 0) := by
  unfold validateHost at success
  dsimp only at success
  split at success
  · cases success
  rename_i nonempty
  simp only [pure_bind] at success
  split at success
  · cases success
  rename_i noNul
  split at success
  · cases success
  rename_i ascii
  cases success
  refine ⟨rfl, by simpa using nonempty, ?_, ?_⟩
  · have all : host.toUTF8.data.all (· < 0x80) = true := by
      simpa [isASCII] using ascii
    intro octet member
    obtain ⟨index, bound, value⟩ := Array.mem_iff_getElem.mp member
    exact value ▸ of_decide_eq_true (Array.all_eq_true.mp all index bound)
  · intro octet member zero
    apply noNul
    obtain ⟨index, bound, value⟩ := Array.mem_iff_getElem.mp member
    exact Array.any_eq_true.mpr ⟨index, bound, beq_iff_eq.mpr (value.trans zero)⟩

private theorem normalizeDNSHost_identity {host normalized : String}
    (success : normalizeDNSHost host = .ok normalized) :
    normalized = normalizedDNSName host := by
  change (if (normalizedDNSName host).isEmpty then
    Except.error Failure.invalidHost else Except.ok (normalizedDNSName host)) =
      Except.ok normalized at success
  split at success
  · cases success
  · cases success
    rfl

theorem verifyHostname_identity {host : String} {leaf : Certificate}
    (success : verifyHostname host leaf = .ok ()) :
    IdentityEvidence host leaf := by
  unfold verifyHostname at success
  obtain ⟨checked, validated, success⟩ := except_bind_success success
  obtain ⟨equal, nonempty, ascii, noNul⟩ := validateHost_identity validated
  subst checked
  refine ⟨nonempty, ascii, noNul, ?_⟩
  cases parsed : parseIPLiteral host with
  | some address =>
    simp only [parsed] at success
    cases extension : leaf.tbsCertificate.extensions.subjectAltName with
    | none => simp [extension] at success
    | some san =>
      simp only [extension] at success
      split at success
      · rename_i matching
        obtain ⟨index, bound, matched⟩ := Array.any_eq_true.mp matching
        have equal : san.value.ipAddresses[index] = address :=
          ByteArray.ext (eq_of_beq (show
            (san.value.ipAddresses[index].data == address.data) = true from matched))
        exact .ip parsed extension (equal ▸ Array.getElem_mem ..)
      · cases success
  | none =>
    simp only [parsed] at success
    obtain ⟨normalized, normalizedAt, success⟩ := except_bind_success success
    have equal := normalizeDNSHost_identity normalizedAt
    subst normalized
    split at success
    · rename_i reference
      simp only [pure_bind] at success
      cases extension : leaf.tbsCertificate.extensions.subjectAltName with
      | some san =>
        simp only [extension] at success
        split at success
        · rename_i matching
          obtain ⟨index, bound, matched⟩ := Array.any_eq_true.mp matching
          exact .dnsSAN parsed reference extension (Array.getElem_mem ..) matched
        · cases success
      | none =>
        simp only [extension] at success
        cases first : leaf.tbsCertificate.subject.commonNames[0]? with
        | none => simp [first] at success
        | some name =>
          simp only [first] at success
          split at success
          · exact .commonName parsed reference extension first ‹_›
          · cases success
    · cases success

end TLS13.X509.Hostname
