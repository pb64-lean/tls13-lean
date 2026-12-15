module

public import Tls.Signing
public import TLS13.X509.RSA.Laws
import all Tls.Signing
import all TLS13.X509.Signature
import all HaclStar.ECDSA

set_option backward.do.legacy true

public section

namespace Tls.Signing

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

/-- Every published signature has exactly the original fixed-width scalars
under the verifier's strict DER parser. This includes range/canonicality checks
performed by that executable parser; it assumes nothing about the native signer. -/
theorem encode_ecdsa_roundtrip {curve : HaclStar.ECDSA.Curve} {raw encoded : ByteArray}
    (success : encodeECDSASignature curve raw = .ok encoded) :
    TLS13.X509.Signature.parseECDSASignature curve encoded =
      .ok (raw.extract 0 curve.scalarBytes, raw.extract curve.scalarBytes (2 * curve.scalarBytes)) := by
  unfold encodeECDSASignature at success
  simp only [pure_bind] at success
  generalize rawECDSASignature curve raw = result at success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨⟨r, s⟩, parsed, success⟩ := bind_ok success
  obtain ⟨same, success⟩ := guard_ok success
  cases success
  have same := Bool.and_eq_true_iff.mp same
  have rEq : r = raw.extract 0 curve.scalarBytes := ByteArray.ext (eq_of_beq same.1)
  have sEq : s = raw.extract curve.scalarBytes (2 * curve.scalarBytes) := ByteArray.ext (eq_of_beq same.2)
  simpa only [rEq, sEq] using parsed

theorem encode_ecdsa_bound {curve : HaclStar.ECDSA.Curve} {raw encoded : ByteArray}
    (success : encodeECDSASignature curve raw = .ok encoded) : encoded.size ≤ curve.derBound := by
  unfold encodeECDSASignature at success
  simp only [pure_bind] at success
  generalize rawECDSASignature curve raw = result at success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨bounded, success⟩ := guard_ok success
  obtain ⟨⟨r, s⟩, _, success⟩ := bind_ok success
  obtain ⟨_, success⟩ := guard_ok success
  cases success
  exact bounded

theorem encode_ecdsa_source_width {curve : HaclStar.ECDSA.Curve} {raw encoded : ByteArray}
    (success : encodeECDSASignature curve raw = .ok encoded) : raw.size = 2 * curve.scalarBytes := by
  unfold encodeECDSASignature at success
  simp only [pure_bind] at success
  generalize rawECDSASignature curve raw = result at success
  obtain ⟨width, _⟩ := guard_ok success
  simpa using width

theorem encode_roundtrip {raw encoded : ByteArray}
    (success : encodeP256Signature raw = .ok encoded) :
    TLS13.X509.Signature.parseECDSAP256Signature encoded =
      .ok (raw.extract 0 32, raw.extract 32 64) :=
  encode_ecdsa_roundtrip success

theorem encode_bound {raw encoded : ByteArray}
    (success : encodeP256Signature raw = .ok encoded) : encoded.size ≤ 72 :=
  encode_ecdsa_bound success

theorem encode_source_width {raw encoded : ByteArray}
    (success : encodeP256Signature raw = .ok encoded) : raw.size = 64 :=
  encode_ecdsa_source_width success

theorem sign_key_width {key : Key} {scheme : Scheme} {content signature : ByteArray}
    {entropy : Entropy} {allowWeakRSA : Bool}
    (success : sign key scheme content entropy allowWeakRSA = .ok signature) :
    key.inputValid = true := by
  unfold sign at success
  simp only [pure_bind] at success
  obtain ⟨width, _⟩ := guard_ok success
  simpa using width

theorem sign_supported {key : Key} {scheme : Scheme} {content signature : ByteArray}
    {entropy : Entropy} {allowWeakRSA : Bool}
    (success : sign key scheme content entropy allowWeakRSA = .ok signature) :
    key.supports scheme = true := by
  unfold sign at success
  simp only [pure_bind] at success
  obtain ⟨_, success⟩ := guard_ok success
  exact (guard_ok success).1

theorem sign_raw {key : Key} {scheme : Scheme} {content signature : ByteArray}
    {entropy : Entropy} {allowWeakRSA : Bool}
    (success : sign key scheme content entropy allowWeakRSA = .ok signature) :
    signRaw key scheme content entropy allowWeakRSA = .ok signature := by
  unfold sign at success
  simp only [pure_bind] at success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨result, called, success⟩ := bind_ok success
  obtain ⟨_, success⟩ := guard_ok success
  cases success
  exact called

theorem sign_ed25519 {key content signature : ByteArray} {scheme : Scheme}
    {entropy : Entropy} {allowWeakRSA : Bool}
    (success : sign (.ed25519 key) scheme content entropy allowWeakRSA = .ok signature) :
    signature = HaclStar.Signature.ed25519Sign key content ∧ signature.size = 64 := by
  have success := sign_raw success
  unfold signRaw at success
  simp only [pure_bind] at success
  obtain ⟨width, success⟩ := guard_ok success
  cases success
  exact ⟨rfl, by simpa using width⟩

/-- Every ECDSA success identifies the exact nonce source, independent
signature hash and checked native result consumed by the DER publisher. -/
theorem sign_ecdsa {curve : HaclStar.ECDSA.Curve} {key content signature : ByteArray}
    {entropy : Entropy} (success : signECDSA curve key content entropy = .ok signature) :
    ∃ nonce raw,
      entropy.nonce.orElse (fun _ => rfc6979Nonce curve key (curve.signingHash.digest content)) = some nonce ∧
      HaclStar.ECDSA.validScalar curve nonce = true ∧
      (curve.signingHash.digest content).size = curve.signingHash.length ∧
      (if curve = .p256 then
        validNonce nonce = true ∧ HaclStar.Signature.ecdsaP256Sha256Sign key content nonce = some raw
      else HaclStar.ECDSA.signDigest curve key (curve.signingHash.digest content) nonce = some raw) ∧
      encodeECDSASignature curve raw = .ok signature := by
  unfold signECDSA at success
  simp only [pure_bind] at success
  obtain ⟨width, success⟩ := guard_ok success
  by_cases p256 : curve = .p256
  · simp only [ite_eq_left p256] at success ⊢
    cases selected : entropy.nonce.orElse (fun _ => rfc6979Nonce curve key (curve.signingHash.digest content)) with
    | none => simp only [selected] at success; cases success
    | some nonce =>
      simp only [selected] at success
      obtain ⟨valid, success⟩ := guard_ok success
      obtain ⟨scalar, checked⟩ := Bool.and_eq_true_iff.mp valid
      cases called : HaclStar.Signature.ecdsaP256Sha256Sign key content nonce with
      | none => simp only [called] at success; cases success
      | some raw =>
        simp only [called, bind_pure] at success
        exact ⟨nonce, raw, rfl, scalar, by simpa using width, ⟨checked, called⟩, success⟩
  · simp only [ite_eq_right p256] at success ⊢
    cases source : entropy.nonce with
    | some nonce =>
      simp only [source] at success
      obtain ⟨valid, success⟩ := guard_ok success
      cases called : HaclStar.ECDSA.signDigest curve key (curve.signingHash.digest content) nonce with
      | none => simp only [called] at success; cases success
      | some raw =>
        simp only [called] at success
        exact ⟨nonce, raw, rfl, valid, by simpa using width, called, success⟩
    | none =>
      cases selected : rfc6979Sign curve key (curve.signingHash.digest content) with
      | none => simp only [source, selected] at success; cases success
      | some signed =>
        simp only [source, selected] at success
        have called := signed.signed
        rw [ite_eq_right p256] at called
        have valid := (HaclStar.ECDSA.signDigest_source called).2.2.1
        exact ⟨signed.nonce, signed.raw, by simp [rfc6979Nonce, selected], valid,
          by simpa using width, called, success⟩

/-- A successful P-256 call identifies the actual nonce and native r||s,
and the strict DER publication step that consumed that exact native result. -/
theorem sign_p256 {key content signature : ByteArray} {scheme : Scheme}
    {entropy : Entropy} {allowWeakRSA : Bool}
    (success : sign (.p256 key) scheme content entropy allowWeakRSA = .ok signature) :
    ∃ scalar raw,
      entropy.nonce.orElse (fun _ => rfc6979Nonce .p256 key (HaclStar.sha256 content)) = some scalar ∧
      validNonce scalar = true ∧
      HaclStar.Signature.ecdsaP256Sha256Sign key content scalar = some raw ∧
      encodeP256Signature raw = .ok signature := by
  obtain ⟨nonce, raw, captured, _, _, called, encoded⟩ :=
    sign_ecdsa (curve := .p256) (key := key) (content := content) (entropy := entropy) (sign_raw success)
  rw [ite_eq_left rfl] at called
  exact ⟨nonce, raw, captured, called.1, called.2, encoded⟩

theorem sign_p384 {key content signature : ByteArray} {scheme : Scheme}
    {entropy : Entropy} {allowWeakRSA : Bool}
    (success : sign (.p384 key) scheme content entropy allowWeakRSA = .ok signature) :
    ∃ nonce raw,
      entropy.nonce.orElse (fun _ => rfc6979Nonce .p384 key (HaclStar.sha384 content)) = some nonce ∧
      HaclStar.ECDSA.validScalar .p384 nonce = true ∧
      (HaclStar.ECDSA.Hash.sha384.digest content).size = 48 ∧
      HaclStar.ECDSA.signDigest .p384 key (HaclStar.ECDSA.Hash.sha384.digest content) nonce = some raw ∧
      encodeECDSASignature .p384 raw = .ok signature :=
  sign_ecdsa (curve := .p384) (key := key) (content := content) (entropy := entropy) (sign_raw success)

theorem sign_p521 {key content signature : ByteArray} {scheme : Scheme}
    {entropy : Entropy} {allowWeakRSA : Bool}
    (success : sign (.p521 key) scheme content entropy allowWeakRSA = .ok signature) :
    ∃ nonce raw,
      entropy.nonce.orElse (fun _ => rfc6979Nonce .p521 key (HaclStar.sha512 content)) = some nonce ∧
      HaclStar.ECDSA.validScalar .p521 nonce = true ∧
      (HaclStar.ECDSA.Hash.sha512.digest content).size = 64 ∧
      HaclStar.ECDSA.signDigest .p521 key (HaclStar.ECDSA.Hash.sha512.digest content) nonce = some raw ∧
      encodeECDSASignature .p521 raw = .ok signature :=
  sign_ecdsa (curve := .p521) (key := key) (content := content) (entropy := entropy) (sign_raw success)

theorem sign_bound {key : Key} {scheme : Scheme} {content signature : ByteArray}
    {entropy : Entropy} {allowWeakRSA : Bool}
    (success : sign key scheme content entropy allowWeakRSA = .ok signature) :
    signature.size ≤ key.signatureBound := by
  unfold sign at success
  simp only [pure_bind] at success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨_, success⟩ := guard_ok success
  obtain ⟨result, _, success⟩ := bind_ok success
  obtain ⟨bound, success⟩ := guard_ok success
  cases success
  exact bound

theorem scheme_exact (scheme : Scheme) :
    (scheme = .ed25519 ∧ scheme.code = 0x0807 ∧ scheme.signatureScheme = .ed25519) ∨
    (scheme = .ecdsaSecp256r1Sha256 ∧ scheme.code = 0x0403 ∧ scheme.signatureScheme = .ecdsaP256Sha256) ∨
    (scheme = .ecdsaSecp384r1Sha384 ∧ scheme.code = 0x0503 ∧ scheme.signatureScheme = .ecdsa .sha384) ∨
    (scheme = .ecdsaSecp521r1Sha512 ∧ scheme.code = 0x0603 ∧ scheme.signatureScheme = .ecdsa .sha512) ∨
    (scheme = .rsaPssRsaeSha256 ∧ scheme.code = 0x0804 ∧ scheme.signatureScheme = .rsaPSSSha256 32) ∨
    (scheme = .rsaPssRsaeSha384 ∧ scheme.code = 0x0805 ∧ scheme.signatureScheme = .rsaPSSSha384 48) ∨
    (scheme = .rsaPssRsaeSha512 ∧ scheme.code = 0x0806 ∧ scheme.signatureScheme = .rsaPSSSha512 64) ∨
    (scheme = .rsaPssPssSha256 ∧ scheme.code = 0x0809 ∧ scheme.signatureScheme = .rsaPSSSha256 32) ∨
    (scheme = .rsaPssPssSha384 ∧ scheme.code = 0x080a ∧ scheme.signatureScheme = .rsaPSSSha384 48) ∨
    (scheme = .rsaPssPssSha512 ∧ scheme.code = 0x080b ∧ scheme.signatureScheme = .rsaPSSSha512 64) := by
  cases scheme <;> simp [TLS13.X509.Signature.CertificateVerifyScheme.code,
    TLS13.X509.Signature.CertificateVerifyScheme.signatureScheme]

/-- Selection can only publish the code of an actual peer offer. -/
theorem selectScheme_offered {key : Key} {offers : Array UInt16} {scheme : Scheme}
    (selected : selectScheme key offers = some scheme) :
    offers.contains scheme.code = true := by
  have decoded_code {code : UInt16} {value : Scheme}
      (decoded : schemeOfCode? code = some value) : value.code = code := by
    exact eq_of_beq (List.find?_some (p := fun scheme : Scheme => scheme.code == code) decoded)
  obtain ⟨code, member, chosen⟩ := List.exists_of_findSome?_eq_some selected
  obtain ⟨value, decoded, chosen⟩ := Option.bind_eq_some_iff.mp chosen
  split at chosen
  · cases chosen
    apply Array.contains_iff_mem.mpr
    rw [decoded_code decoded]
    simpa using member
  · cases chosen

theorem selectScheme_supported {key : Key} {offers : Array UInt16} {scheme : Scheme}
    (selected : selectScheme key offers = some scheme) : key.supports scheme = true := by
  obtain ⟨code, _, chosen⟩ := List.exists_of_findSome?_eq_some selected
  obtain ⟨value, _, chosen⟩ := Option.bind_eq_some_iff.mp chosen
  split at chosen
  · cases chosen; assumption
  · cases chosen

/-- P-224 is a loadable certificate key, but no TLS 1.3 CertificateVerify
scheme admits it. TLS 1.2 has its own curve-independent signature selection. -/
theorem supports_p224 (scalar : ByteArray) (scheme : Scheme) :
    (Key.p224 scalar).supports scheme = false := by
  cases scheme <;> rfl

theorem selectScheme_p224 (scalar : ByteArray) (offers : Array UInt16) :
    selectScheme (.p224 scalar) offers = none := by
  cases selected : selectScheme (.p224 scalar) offers with
  | none => rfl
  | some scheme =>
    have supported := selectScheme_supported selected
    rw [supports_p224] at supported
    cases supported

theorem compatible_p224 (scalar : ByteArray) (spki : TLS13.X509.SubjectPublicKeyInfo) :
    (Key.p224 scalar).compatible spki = true ↔
      (spki.algorithm.oid == TLS13.X509.OID.ecPublicKey) = true ∧
      ∃ point, spki.key = .p224 point := by
  cases selected : spki.key <;> simp [Key.compatible, selected]

/-- The selected candidate has no earlier compatible peer offer. -/
theorem selectScheme_first {key : Key} {offers : Array UInt16} {scheme : Scheme}
    (selected : selectScheme key offers = some scheme) :
    ∃ earlier code later, offers.toList = earlier ++ code :: later ∧
      (schemeOfCode? code >>= fun candidate =>
        if key.supports candidate then some candidate else none) = some scheme ∧
      ∀ prior ∈ earlier, (schemeOfCode? prior >>= fun candidate =>
        if key.supports candidate then some candidate else none) = none :=
  List.findSome?_eq_some_iff.mp selected

/-- The successful RSA path identifies its actual full salt pool, selected
digest, encoded representative, independent blinding and native output. -/
theorem sign_rsa {key : HaclStar.RSA.Key} {scheme : Scheme} {content signature : ByteArray}
    {entropy : Entropy} {allowWeakRSA : Bool}
    (success : sign (.rsa key) scheme content entropy allowWeakRSA = .ok signature) :
    ∃ hash pool blind encoded input,
      scheme.rsaHash? = some hash ∧ entropy.nonce = some pool ∧ pool.size = 64 ∧
      entropy.blind = some blind ∧
      TLS13.X509.RSA.encodePSS hash (hash.digest content) (pool.extract 0 hash.length)
        (rsaBits key - 1) = .ok encoded ∧
      TLS13.X509.RSA.i2osp (TLS13.X509.RSA.os2ip encoded) key.n.size = .ok input ∧
      HaclStar.RSA.privateOp key input blind = some signature ∧ signature.size = key.n.size := by
  have success := sign_raw success
  unfold signRaw at success
  simp only [pure_bind] at success
  obtain ⟨_, success⟩ := guard_ok success
  cases hashSelected : scheme.rsaHash? with
  | none => simp only [hashSelected] at success; cases success
  | some hash =>
    simp only [hashSelected] at success
    obtain ⟨_, success⟩ := guard_ok success
    cases poolSelected : entropy.nonce with
    | none => simp only [poolSelected] at success; cases success
    | some pool =>
      simp only [poolSelected] at success
      obtain ⟨poolWidth, success⟩ := guard_ok success
      cases blindSelected : entropy.blind with
      | none => simp only [blindSelected] at success; cases success
      | some blind =>
        simp only [blindSelected] at success
        obtain ⟨encoded, encoding, success⟩ := bind_ok success
        obtain ⟨input, represented, success⟩ := bind_ok success
        cases native : HaclStar.RSA.privateOp key input blind with
        | none => simp only [native] at success; cases success
        | some result =>
          simp only [native] at success
          obtain ⟨width, success⟩ := guard_ok success
          cases success
          exact ⟨hash, pool, blind, encoded, input, rfl, rfl,
            by simpa using poolWidth, rfl, encoding, represented, native,
            by simpa using width⟩

theorem sign_rsa_salt_width {key : HaclStar.RSA.Key} {scheme : Scheme}
    {content signature : ByteArray} {entropy : Entropy} {allowWeakRSA : Bool}
    (success : sign (.rsa key) scheme content entropy allowWeakRSA = .ok signature) :
    ∃ hash pool, scheme.rsaHash? = some hash ∧ entropy.nonce = some pool ∧
      (pool.extract 0 hash.length).size = hash.length := by
  obtain ⟨hash, pool, _, encoded, _, selected, captured, _, _, encoding, _⟩ := sign_rsa success
  exact ⟨hash, pool, selected, captured, (TLS13.X509.RSA.encode_checks encoding).2.1⟩

end Tls.Signing
