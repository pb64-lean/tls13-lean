module

public section

/-!
Signature verification and signing through HACL*.

The wrappers validate every fixed-size input before entering C. P-256 uses a
SEC 1 uncompressed public key and separate fixed-width ECDSA scalars; Ed25519
uses its native 32-byte public key and 64-byte signature encodings.

Signing takes a private key. Ed25519 is deterministic (RFC 8032) and cannot
fail on valid lengths, so it returns a `ByteArray` directly — a 64-byte
signature on success, or an empty `ByteArray` if `privateKey` is not 32 bytes.
ECDSA P-256 takes an explicit per-message nonce and returns `Option ByteArray`,
`none` when a length is wrong or HACL rejects the scalar/nonce as out of range.
-/

namespace HaclStar
namespace Signature

/-- Verify ECDSA P-256 with SHA-256. `publicKey` is `04 || x || y`; `r` and
`s` are exactly 32-byte, big-endian scalars. -/
@[extern "tls13_hacl_p256_ecdsa_sha256_verify"]
opaque ecdsaP256Sha256
    (publicKey message r s : @& ByteArray) : Bool

@[extern "tls13_hacl_ed25519_verify"]
private opaque ed25519Native
    (publicKey message signature : @& ByteArray) : Bool

/-- Check the canonical y coordinate and reject all points of order dividing
eight. HACL* checks curve membership during verification. The sign bit can
be ignored here since both encodings of x = 0 (y = ±1) are rejected.

The order-four points have y = 0. An order-eight point doubles to one of
these, so x² + y² = 0 by Edwards doubling. Substituting into
y² - x² = 1 + d x² y² with d = -121665/121666 gives the final test. -/
def admissibleEd25519Key (publicKey : ByteArray) : Bool :=
  publicKey.size == 32 &&
    let p := 2^255 - 19
    let y := publicKey.data.foldr (fun byte acc => acc * 256 + byte.toNat) 0 % 2^255
    let y2 := y * y % p
    y < p && y != 0 && y2 != 1 &&
      (2 * 121666 * y2) % p != (121666 + 121665 * y2 * y2) % p

/-- Verify an RFC 8032 Ed25519 signature with a non-small-order public key. -/
def ed25519 (publicKey message signature : ByteArray) : Bool :=
  admissibleEd25519Key publicKey && ed25519Native publicKey message signature

theorem ed25519_key {publicKey message signature : ByteArray}
    (verified : ed25519 publicKey message signature = true) :
    admissibleEd25519Key publicKey = true := by
  exact (Bool.and_eq_true_iff.mp verified).1

/-- Sign `message` with a 32-byte Ed25519 `privateKey` (RFC 8032). Returns the
64-byte signature, or an empty `ByteArray` if `privateKey` is not 32 bytes. -/
@[extern "tls13_hacl_ed25519_sign"]
opaque ed25519Sign
    (privateKey message : @& ByteArray) : ByteArray

/-- Sign `message` (SHA-256) with a 32-byte P-256 `privateKey` scalar and a
32-byte per-message `nonce`. Returns the 64-byte `r || s` signature, or `none`
if a length is wrong or the scalar/nonce is out of range. -/
@[extern "tls13_hacl_p256_ecdsa_sha256_sign"]
opaque ecdsaP256Sha256Sign
    (privateKey message nonce : @& ByteArray) : Option ByteArray

end Signature
end HaclStar
