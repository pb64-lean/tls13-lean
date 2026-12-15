module

public import Tls.Client
import all Tls.Client
import all Tls.Handshake
import all Tls.Identity
import Std.Tactic

set_option backward.do.legacy true

public section

namespace Tls.Client

/-- Certificate decoding performed by the client, preserving wire order. -/
def CertificateDecoding (entries : Array Handshake.CertificateEntry)
    (parsed : Array TLS13.X509.Certificate) : Prop :=
  entries.mapM (fun entry => decodeCertificate entry.der) = .ok parsed

private theorem except_bind_success {ε α β : Type} {action : Except ε α}
    {next : α → Except ε β} {returned : β}
    (success : (action >>= next) = .ok returned) :
    ∃ value, action = .ok value ∧ next value = .ok returned := by
  cases action with
  | error error => cases success
  | ok value => exact ⟨value, rfl, success⟩

private theorem list_mapM_related {ε α β : Type} (decode : α → Except ε β)
    (input : List α) {output : List β}
    (success : input.mapM decode = .ok output) :
    output.length = input.length ∧ ∀ index (source : index < input.length)
      (target : index < output.length), decode input[index] = .ok output[index] := by
  induction input generalizing output with
  | nil =>
    simp only [List.mapM_nil] at success
    cases success
    simp
  | cons head tail ih =>
    rw [List.mapM_cons] at success
    obtain ⟨decoded, first, success⟩ := except_bind_success success
    obtain ⟨rest, remaining, success⟩ := except_bind_success success
    cases success
    obtain ⟨length, related⟩ := ih remaining
    refine ⟨by simpa using length, ?_⟩
    intro index source target
    cases index with
    | zero => exact first
    | succ index =>
      exact related index (by simpa using source) (by simpa using target)

private theorem array_mapM_related {ε α β : Type} (decode : α → Except ε β)
    (input : Array α) {output : Array β}
    (success : input.mapM decode = .ok output) :
    output.size = input.size ∧ ∀ index (source : index < input.size)
      (target : index < output.size), decode input[index] = .ok output[index] := by
  rw [Array.mapM_eq_mapM_toList] at success
  cases decoded : input.toList.mapM decode with
  | error error => rw [decoded] at success; cases success
  | ok values =>
    simp only [decoded] at success
    cases success
    simpa using list_mapM_related decode input.toList decoded

private theorem decodeCertificate_source {der : ByteArray}
    {certificate : TLS13.X509.Certificate}
    (success : decodeCertificate der = .ok certificate) :
    TLS13.X509.Certificate.decode der = .ok certificate := by
  unfold decodeCertificate Identity.decodeCertificate at success
  cases decoded : TLS13.X509.Certificate.decode der with
  | error error => simp [decoded] at success
  | ok parsed =>
    by_cases version : (parsed.tbsCertificate.version == .v3) = true
    · simp only [decoded, version, ite_true] at success
      cases success
      rfl
    · simp [decoded, version] at success

theorem CertificateDecoding.entries {entries : Array Handshake.CertificateEntry}
    {parsed : Array TLS13.X509.Certificate} (decoded : CertificateDecoding entries parsed) :
    parsed.size = entries.size ∧ ∀ index (source : index < entries.size)
      (target : index < parsed.size),
      TLS13.X509.Certificate.decode entries[index].der = .ok parsed[index] := by
  obtain ⟨length, related⟩ := array_mapM_related
    (fun entry : Handshake.CertificateEntry => decodeCertificate entry.der) entries decoded
  exact ⟨length, fun index source target => decodeCertificate_source (related index source target)⟩

theorem parseCertificate_leaf {message : Handshake.Message}
    {certificate : Handshake.Certificate}
    (success : Handshake.parseCertificate message = .ok certificate) :
    0 < certificate.entries.size ∧
      certificate.leafDer = certificate.entries[0]!.der := by
  unfold Handshake.parseCertificate Handshake.parseCertificateWithLimit at success
  split at success
  · split at success
    · cases success
    · split at success
      · split at success
        · cases success
        · split at success
          · cases success
          · split at success
            · cases success
            · split at success
              · cases success
              · rename_i nonempty
                cases success
                refine ⟨?_, rfl⟩
                change ¬(_ == 0) = true at nonempty
                simp only [beq_iff_eq] at nonempty
                dsimp only
                omega
      · cases success
  · cases success

theorem CertificateDecoding.leaf {message : Handshake.Message}
    {certificate : Handshake.Certificate} {parsed : Array TLS13.X509.Certificate}
    (handshake : Handshake.parseCertificate message = .ok certificate)
    (decoded : CertificateDecoding certificate.entries parsed) :
    0 < parsed.size ∧ parsed[0]? = some parsed[0]! ∧
      TLS13.X509.Certificate.decode certificate.leafDer = .ok parsed[0]! ∧
      parsed[0]!.encoded = certificate.leafDer := by
  obtain ⟨nonempty, leaf⟩ := parseCertificate_leaf handshake
  obtain ⟨length, entries⟩ := decoded.entries
  have populated : 0 < parsed.size := by omega
  have source := entries 0 nonempty populated
  have certificateSource : TLS13.X509.Certificate.decode certificate.leafDer =
      .ok parsed[0]! := by
    rw [leaf]
    simpa only [getElem!_pos, nonempty, populated] using source
  refine ⟨populated, ?_, certificateSource,
    TLS13.X509.Certificate.decode_encoded certificateSource⟩
  simp only [Array.getElem?_eq_getElem populated, getElem!_pos, populated]

end Tls.Client
