module

public import HaclStar.ECDSA

public section

/-! NIST ECDH for TLS key exchange. Lean checks the group, scalar and SEC 1
encoding shape. The native primitives validate peer points and return the
fixed-width affine x coordinate. P-256 uses HACL*. P-384 and P-521 use
Fiat-Crypto fields and complete homogeneous projective curve formulas. -/

namespace HaclStar.ECDH

open HaclStar.ECDSA

namespace Native

@[extern "tls13_ecdh"]
opaque ecdh (curve : UInt8) (scalar point : @& ByteArray) : Option ByteArray

end Native

def deriveSharedSecret (curve : Curve) (scalar point : ByteArray) : Option ByteArray :=
  match curve with
  | .p224 => none
  | .p256 => HaclStar.P256.ecdh scalar point
  | .p384 | .p521 => Native.ecdh curve.tag scalar point

def ecdh (curve : Curve) (scalar point : ByteArray) : Option ByteArray :=
  if validScalar curve scalar && validPointShape curve point then
    (deriveSharedSecret curve scalar point).bind fun secret =>
      if secret.size == curve.scalarBytes then some secret else none
  else none

theorem ecdh_source {curve : Curve} {scalar point secret : ByteArray}
    (derived : ecdh curve scalar point = some secret) :
    validScalar curve scalar = true ∧ validPointShape curve point = true ∧
      deriveSharedSecret curve scalar point = some secret := by
  unfold ecdh at derived
  split at derived
  · rename_i guarded
    obtain ⟨output, source, selected⟩ := Option.bind_eq_some_iff.mp derived
    split at selected
    · cases selected
      exact ⟨(Bool.and_eq_true_iff.mp guarded).1, (Bool.and_eq_true_iff.mp guarded).2, source⟩
    · cases selected
  · cases derived

theorem ecdh_width {curve : Curve} {scalar point secret : ByteArray}
    (derived : ecdh curve scalar point = some secret) : secret.size = curve.scalarBytes := by
  unfold ecdh at derived
  split at derived
  · obtain ⟨output, _, selected⟩ := Option.bind_eq_some_iff.mp derived
    split at selected
    · cases selected
      exact eq_of_beq (by assumption)
    · cases selected
  · cases derived

theorem ecdh_native_source {curve : Curve} {scalar point secret : ByteArray}
    (larger : curve ≠ .p256) (derived : ecdh curve scalar point = some secret) :
    Native.ecdh curve.tag scalar point = some secret := by
  have source := (ecdh_source derived).2.2
  cases curve with
  | p224 => cases source
  | p256 => exact False.elim (larger rfl)
  | p384 => exact source
  | p521 => exact source

/-- P-224 is a certificate-signature curve, not an implemented TLS exchange
group. Even well-shaped inputs cannot introduce it through this shared API. -/
theorem p224_rejected (scalar point : ByteArray) :
    ecdh .p224 scalar point = none := by
  simp [ecdh, deriveSharedSecret]

end HaclStar.ECDH
