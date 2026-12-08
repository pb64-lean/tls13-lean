module

public import HaclStar.P256
public import HaclStar.Sha256

public section

/-!
Checked NIST ECDSA primitives for TLS and X.509. Curve and digest selection
are independent. The native signer takes an explicit nonce, self-verifies the
result, and returns fixed-width `r || s`. It uses Fiat-Crypto field arithmetic
and HACL* scalar arithmetic. Callers own private scalars and nonce generation.
-/

namespace HaclStar.ECDSA

inductive Curve where
  | p256 | p384 | p521 | p224
  deriving Repr, BEq, DecidableEq, Inhabited

def Curve.tag : Curve → UInt8
  | .p256 => 0 | .p384 => 1 | .p521 => 2 | .p224 => 3

def Curve.bits : Curve → Nat
  | .p256 => 256 | .p384 => 384 | .p521 => 521 | .p224 => 224

@[expose] def Curve.scalarBytes : Curve → Nat
  | .p256 => 32 | .p384 => 48 | .p521 => 66 | .p224 => 28

def Curve.pointBytes (curve : Curve) : Nat := 1 + 2 * curve.scalarBytes

def Curve.order : Curve → Nat
  | .p224 => 0xffffffffffffffffffffffffffff16a2e0b8f03e13dd29455c5c2a3d
  | .p256 => 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
  | .p384 => 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
  | .p521 => 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

def Curve.derBound : Curve → Nat
  | .p256 => 72 | .p384 => 104 | .p521 => 139 | .p224 => 64

def Curve.name : Curve → String
  | .p256 => "P-256" | .p384 => "P-384" | .p521 => "P-521" | .p224 => "P-224"

inductive Hash where
  | sha256 | sha384 | sha512
  deriving Repr, BEq, DecidableEq, Inhabited

def Hash.length : Hash → Nat
  | .sha256 => 32 | .sha384 => 48 | .sha512 => 64

def Hash.digest : Hash → ByteArray → ByteArray
  | .sha256 => HaclStar.sha256
  | .sha384 => HaclStar.sha384
  | .sha512 => HaclStar.sha512

def Curve.signingHash : Curve → Hash
  | .p224 | .p256 => .sha256 | .p384 => .sha384 | .p521 => .sha512

def scalarValue (bytes : ByteArray) : Nat :=
  bytes.foldl (fun value byte => value * 256 + byte.toNat) 0

/-- Exact representation and range checks, without native public-key work or
reduction modulo the order. The compiled guard uses fixed-width native
arithmetic on private inputs. Entropy rejection sampling belongs to the caller. -/
@[extern "tls13_ecdsa_valid_scalar"]
def validScalar (curve : Curve) (scalar : @& ByteArray) : Bool :=
  scalar.size == curve.scalarBytes && 0 < scalarValue scalar && scalarValue scalar < curve.order

def validPointShape (curve : Curve) (point : ByteArray) : Bool :=
  point.size == curve.pointBytes && point[0]? == some 4

/-- Prime fields and curve constants from the NIST named-curve definitions.
All supported curves use the equation y² = x³ - 3x + b. -/
def Curve.prime : Curve → Nat
  | .p224 => 2^224 - 2^96 + 1
  | .p256 => 2^256 - 2^224 + 2^192 + 2^96 - 1
  | .p384 => 2^384 - 2^128 - 2^96 + 2^32 - 1
  | .p521 => 2^521 - 1

def Curve.b : Curve → Nat
  | .p224 => 0xb4050a850c04b3abf54132565044b0b7d7bfd8ba270b39432355ffb4
  | .p256 => 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  | .p384 => 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
  | .p521 => 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00

/-- Reject malformed or off-curve public coordinates before a parsed peer
certificate is admitted, including certificates that are not the leaf. -/
def validPoint (curve : Curve) (point : ByteArray) : Bool :=
  let x := scalarValue (point.extract 1 (1 + curve.scalarBytes))
  let y := scalarValue (point.extract (1 + curve.scalarBytes) point.size)
  validPointShape curve point && x < curve.prime && y < curve.prime &&
    (y*y + 3*x) % curve.prime == (x*x*x + curve.b) % curve.prime

def validDigest (digest : ByteArray) : Bool :=
  digest.size == 32 || digest.size == 48 || digest.size == 64

namespace Native

@[extern "tls13_ecdsa_public_key"]
opaque publicKey (curve : UInt8) (scalar : @& ByteArray) : Option ByteArray

@[extern "tls13_ecdsa_sign_digest"]
opaque signDigest (curve : UInt8) (scalar digest nonce : @& ByteArray) : Option ByteArray

@[extern "tls13_ecdsa_sign_handshake_digest"]
opaque signHandshakeDigest (curve : UInt8) (scalar digest nonce : @& ByteArray) : Option ByteArray

@[extern "tls13_ecdsa_verify_digest"]
opaque verifyDigest (curve : UInt8) (point digest r s : @& ByteArray) : Bool

end Native

def derivePublicKey (curve : Curve) (scalar : ByteArray) : Option ByteArray :=
  match curve with
  | .p256 => HaclStar.P256.publicKey scalar
  | .p224 | .p384 | .p521 => Native.publicKey curve.tag scalar

def publicKey (curve : Curve) (scalar : ByteArray) : Option ByteArray :=
  if validScalar curve scalar then
    (derivePublicKey curve scalar).bind fun point =>
      if validPointShape curve point then some point else none
  else none

private def checkedSignature (curve : Curve) (raw : ByteArray) : Option ByteArray :=
  if raw.size == 2 * curve.scalarBytes &&
      validScalar curve (raw.extract 0 curve.scalarBytes) &&
      validScalar curve (raw.extract curve.scalarBytes raw.size) then some raw else none

private theorem checkedSignature_some {curve : Curve} {result raw : ByteArray}
    (selected : checkedSignature curve result = some raw) :
    result = raw ∧ raw.size = 2 * curve.scalarBytes ∧
      validScalar curve (raw.extract 0 curve.scalarBytes) = true ∧
      validScalar curve (raw.extract curve.scalarBytes raw.size) = true := by
  unfold checkedSignature at selected
  split at selected
  · rename_i valid
    cases selected
    simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc, true_and] using valid
  · cases selected

/-- Sign a SHA-2 digest on P-224, P-384 or P-521 with a caller-supplied nonce.
The specialized P-256 TLS 1.3 signer belongs to `HaclStar.Signature`. -/
def signDigest (curve : Curve) (scalar digest nonce : ByteArray) : Option ByteArray :=
  if curve != .p256 && validScalar curve scalar && validScalar curve nonce && validDigest digest then
    (Native.signDigest curve.tag scalar digest nonce).bind (checkedSignature curve)
  else none

def verifyDigest (curve : Curve) (point digest r s : ByteArray) : Bool :=
  validPointShape curve point && validDigest digest && validScalar curve r &&
    validScalar curve s && Native.verifyDigest curve.tag point digest r s

/-- TLS 1.2 permits SHA-1 and SHA-2 handshake digests. -/
def validHandshakeDigest (digest : ByteArray) : Bool :=
  digest.size == 20 || validDigest digest

/-- Sign a TLS 1.2 handshake digest on any supported NIST curve. -/
def signHandshakeDigest (curve : Curve) (scalar digest nonce : ByteArray) : Option ByteArray :=
  if validScalar curve scalar && validScalar curve nonce && validHandshakeDigest digest then
    (Native.signHandshakeDigest curve.tag scalar digest nonce).bind (checkedSignature curve)
  else none

theorem signHandshakeDigest_width {curve : Curve} {scalar digest nonce raw : ByteArray}
    (signed : signHandshakeDigest curve scalar digest nonce = some raw) :
    raw.size = 2 * curve.scalarBytes := by
  unfold signHandshakeDigest at signed
  split at signed
  · obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp signed
    exact (checkedSignature_some selected).2.1
  · cases signed

theorem signHandshakeDigest_source {curve : Curve} {scalar digest nonce raw : ByteArray}
    (signed : signHandshakeDigest curve scalar digest nonce = some raw) :
    validScalar curve scalar = true ∧ validScalar curve nonce = true ∧
      validHandshakeDigest digest = true ∧
      Native.signHandshakeDigest curve.tag scalar digest nonce = some raw := by
  unfold signHandshakeDigest at signed
  split at signed
  · rename_i checked
    obtain ⟨result, called, selected⟩ := Option.bind_eq_some_iff.mp signed
    obtain ⟨rfl, _⟩ := checkedSignature_some selected
    simp only [Bool.and_eq_true] at checked
    exact ⟨checked.1.1, checked.1.2, checked.2, called⟩
  · cases signed

def verifyHandshakeDigest (curve : Curve) (point digest r s : ByteArray) : Bool :=
  validPointShape curve point && validHandshakeDigest digest && validScalar curve r &&
    validScalar curve s && Native.verifyDigest curve.tag point digest r s

theorem verifyHandshakeDigest_source {curve : Curve} {point digest r s : ByteArray}
    (verified : verifyHandshakeDigest curve point digest r s = true) :
    validPointShape curve point = true ∧ validHandshakeDigest digest = true ∧
      validScalar curve r = true ∧ validScalar curve s = true ∧
      Native.verifyDigest curve.tag point digest r s = true := by
  simpa only [verifyHandshakeDigest, Bool.and_eq_true, and_assoc] using verified

theorem validPoint_shape {curve : Curve} {point : ByteArray}
    (valid : validPoint curve point = true) : validPointShape curve point = true := by
  simp only [validPoint, Bool.and_eq_true] at valid
  exact valid.1.1.1

def verify (curve : Curve) (hash : Hash) (point message r s : ByteArray) : Bool :=
  let digest := hash.digest message
  digest.size == hash.length && verifyDigest curve point digest r s

theorem scalar_valid {curve : Curve} {scalar : ByteArray}
    (valid : validScalar curve scalar = true) :
    scalar.size = curve.scalarBytes ∧ 0 < scalarValue scalar ∧ scalarValue scalar < curve.order := by
  have checks : (scalar.size = curve.scalarBytes ∧ 0 < scalarValue scalar) ∧
      scalarValue scalar < curve.order := by
    simpa only [validScalar, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using valid
  exact ⟨checks.1.1, checks.1.2, checks.2⟩

theorem publicKey_shape {curve : Curve} {scalar point : ByteArray}
    (derived : publicKey curve scalar = some point) :
    validScalar curve scalar = true ∧ validPointShape curve point = true := by
  unfold publicKey at derived
  split at derived
  · rename_i valid
    obtain ⟨output, _, selected⟩ := Option.bind_eq_some_iff.mp derived
    split at selected
    · cases selected; exact ⟨valid, by assumption⟩
    · cases selected
  · cases derived

theorem signDigest_width {curve : Curve} {scalar digest nonce raw : ByteArray}
    (signed : signDigest curve scalar digest nonce = some raw) : raw.size = 2 * curve.scalarBytes := by
  unfold signDigest at signed
  split at signed
  · obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp signed
    exact (checkedSignature_some selected).2.1
  · cases signed

/-- Accepted signing output retains the exact checked native call and all
caller-input guards; no native correctness or total-success premise is used. -/
theorem signDigest_source {curve : Curve} {scalar digest nonce raw : ByteArray}
    (signed : signDigest curve scalar digest nonce = some raw) :
    curve ≠ .p256 ∧ validScalar curve scalar = true ∧ validScalar curve nonce = true ∧
      validDigest digest = true ∧ Native.signDigest curve.tag scalar digest nonce = some raw := by
  unfold signDigest at signed
  split at signed
  · rename_i checked
    obtain ⟨result, called, selected⟩ := Option.bind_eq_some_iff.mp signed
    obtain ⟨rfl, _⟩ := checkedSignature_some selected
    simp only [Bool.and_eq_true] at checked
    have unequal : curve ≠ .p256 := by
      intro equal
      cases equal
      cases checked.1.1.1
    exact ⟨unequal, checked.1.1.2, checked.1.2, checked.2, called⟩
  · cases signed

theorem verifyDigest_source {curve : Curve} {point digest r s : ByteArray}
    (verified : verifyDigest curve point digest r s = true) :
    validPointShape curve point = true ∧ validDigest digest = true ∧
      validScalar curve r = true ∧ validScalar curve s = true ∧
      Native.verifyDigest curve.tag point digest r s = true := by
  have checks := Bool.and_eq_true_iff.mp verified
  have scalars := Bool.and_eq_true_iff.mp checks.1
  have scalarInputs := Bool.and_eq_true_iff.mp scalars.1
  have inputs := Bool.and_eq_true_iff.mp scalarInputs.1
  exact ⟨inputs.1, inputs.2, scalarInputs.2, scalars.2, checks.2⟩

theorem publicKey_width {curve : Curve} {scalar point : ByteArray}
    (derived : publicKey curve scalar = some point) : point.size = curve.pointBytes :=
  eq_of_beq (Bool.and_eq_true_iff.mp (publicKey_shape derived).2).1

/-- Successful public derivation retains the actual primitive call, in addition
to the executable scalar and point-shape guards. -/
theorem publicKey_source {curve : Curve} {scalar point : ByteArray}
    (derived : publicKey curve scalar = some point) :
    validScalar curve scalar = true ∧ derivePublicKey curve scalar = some point ∧
      validPointShape curve point = true := by
  unfold publicKey at derived
  split at derived
  · rename_i guarded
    obtain ⟨output, called, selected⟩ := Option.bind_eq_some_iff.mp derived
    split at selected
    · cases selected
      exact ⟨guarded, called, by assumption⟩
    · cases selected
  · cases derived

/-- Both returned scalars pass the same exact-width, nonzero and order checks
as caller inputs. This applies to every curve, including P-224. -/
theorem signDigest_scalars {curve : Curve} {scalar digest nonce raw : ByteArray}
    (signed : signDigest curve scalar digest nonce = some raw) :
    validScalar curve (raw.extract 0 curve.scalarBytes) = true ∧
      validScalar curve (raw.extract curve.scalarBytes raw.size) = true := by
  unfold signDigest at signed
  split at signed
  · obtain ⟨result, _, selected⟩ := Option.bind_eq_some_iff.mp signed
    exact (checkedSignature_some selected).2.2
  · cases signed

end HaclStar.ECDSA
