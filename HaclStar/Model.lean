module

public import HaclStar.Aead
public import HaclStar.Curve25519
public import HaclStar.P256
public import HaclStar.Hkdf
public import HaclStar.Hmac
public import HaclStar.Sha256
public import HaclStar.Signature

public section

namespace HaclStar

/-- Byte-level interpretation of the native primitives used by the handshake. -/
structure Model where
  sha256 : ByteArray → ByteArray
  hmac : ByteArray → ByteArray → ByteArray
  extract : ByteArray → ByteArray → ByteArray
  expand : ByteArray → ByteArray → UInt32 → ByteArray
  x25519Base : ByteArray → ByteArray
  x25519 : ByteArray → ByteArray → Option ByteArray
  p256Public : ByteArray → Option ByteArray
  p256 : ByteArray → ByteArray → Option ByteArray
  ed25519 : ByteArray → ByteArray → ByteArray → Bool
  ecdsa : ByteArray → ByteArray → ByteArray → ByteArray → Bool
  signEd25519 : ByteArray → ByteArray → ByteArray
  signEcdsa : ByteArray → ByteArray → ByteArray → Option ByteArray
  encrypt : ByteArray → ByteArray → ByteArray → ByteArray → ByteArray
  decrypt : ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray

/-- FFI correspondence is separate from secrecy, unforgeability, and entropy
assumptions. This equality alone gives no cryptographic security guarantee. -/
structure Model.Corresponds (model : Model) : Prop where
  sha256 : model.sha256 = HaclStar.sha256
  hmac : model.hmac = hmacSha256
  extract : model.extract = Hkdf.extractSha256
  expand : model.expand = Hkdf.expandSha256
  x25519Base : model.x25519Base = X25519.base
  x25519 : model.x25519 = X25519.ecdh
  p256Public : model.p256Public = P256.publicKey
  p256 : model.p256 = P256.ecdh
  ed25519 : model.ed25519 = Signature.ed25519
  ecdsa : model.ecdsa = Signature.ecdsaP256Sha256
  signEd25519 : model.signEd25519 = Signature.ed25519Sign
  signEcdsa : model.signEcdsa = Signature.ecdsaP256Sha256Sign
  encrypt : model.encrypt = ChaCha20Poly1305.encrypt
  decrypt : model.decrypt = ChaCha20Poly1305.decrypt

def Model.native : Model where
  sha256 := HaclStar.sha256
  hmac := hmacSha256
  extract := Hkdf.extractSha256
  expand := Hkdf.expandSha256
  x25519Base := X25519.base
  x25519 := X25519.ecdh
  p256Public := P256.publicKey
  p256 := P256.ecdh
  ed25519 := Signature.ed25519
  ecdsa := Signature.ecdsaP256Sha256
  signEd25519 := Signature.ed25519Sign
  signEcdsa := Signature.ecdsaP256Sha256Sign
  encrypt := ChaCha20Poly1305.encrypt
  decrypt := ChaCha20Poly1305.decrypt

theorem Model.native_corresponds : Model.native.Corresponds :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end HaclStar
