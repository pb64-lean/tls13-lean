module

public import HaclStar.Aead
public import HaclStar.AesGcm
public import HaclStar.Curve25519
public import HaclStar.P256
public import HaclStar.Hkdf
public import HaclStar.Hmac
public import HaclStar.Sha256
public import HaclStar.Signature
public import HaclStar.RSA
public import HaclStar.ECDSA
public import HaclStar.ECDH
public import HaclStar.MLKEM768

public section

namespace HaclStar

/-- Byte-level interpretation of the native primitives used by the handshake. -/
structure Model where
  sha256 : ByteArray → ByteArray
  hmac : ByteArray → ByteArray → ByteArray
  extract : ByteArray → ByteArray → ByteArray
  expand : ByteArray → ByteArray → UInt32 → ByteArray
  sha384 : ByteArray → ByteArray
  sha512 : ByteArray → ByteArray
  hmac384 : ByteArray → ByteArray → ByteArray
  extract384 : ByteArray → ByteArray → ByteArray
  expand384 : ByteArray → ByteArray → UInt32 → ByteArray
  x25519Base : ByteArray → ByteArray
  x25519 : ByteArray → ByteArray → Option ByteArray
  p256Public : ByteArray → Option ByteArray
  p256 : ByteArray → ByteArray → Option ByteArray
  ed25519 : ByteArray → ByteArray → ByteArray → Bool
  ecdsa : ByteArray → ByteArray → ByteArray → ByteArray → Bool
  signEd25519 : ByteArray → ByteArray → ByteArray
  signEcdsa : ByteArray → ByteArray → ByteArray → Option ByteArray
  rsaPrivate : RSA.Key → ByteArray → ByteArray → Option ByteArray
  ecPublic : ECDSA.Curve → ByteArray → Option ByteArray
  ecSign : ECDSA.Curve → ByteArray → ByteArray → ByteArray → Option ByteArray
  ecVerify : ECDSA.Curve → ByteArray → ByteArray → ByteArray → ByteArray → Bool
  ecdh : ECDSA.Curve → ByteArray → ByteArray → Option ByteArray
  mlkemKeygen : ByteArray → Option MLKEM768.KeyPair
  mlkemEncapsulate : ByteArray → ByteArray → Option MLKEM768.Encapsulation
  mlkemDecapsulate : ByteArray → ByteArray → Option ByteArray
  encrypt : ByteArray → ByteArray → ByteArray → ByteArray → ByteArray
  decrypt : ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray
  aesEncrypt : AesGcm.KeySize → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray
  aesDecrypt : AesGcm.KeySize → ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray

/-- FFI correspondence is separate from secrecy, unforgeability, and entropy
assumptions. This equality alone gives no cryptographic security guarantee. -/
structure Model.Corresponds (model : Model) : Prop where
  sha256 : model.sha256 = HaclStar.sha256
  hmac : model.hmac = hmacSha256
  extract : model.extract = Hkdf.extractSha256
  expand : model.expand = Hkdf.expandSha256
  sha384 : model.sha384 = HaclStar.sha384
  sha512 : model.sha512 = HaclStar.sha512
  hmac384 : model.hmac384 = hmacSha384
  extract384 : model.extract384 = Hkdf.extractSha384
  expand384 : model.expand384 = Hkdf.expandSha384
  x25519Base : model.x25519Base = X25519.base
  x25519 : model.x25519 = X25519.ecdh
  p256Public : model.p256Public = P256.publicKey
  p256 : model.p256 = P256.ecdh
  ed25519 : model.ed25519 = Signature.ed25519
  ecdsa : model.ecdsa = Signature.ecdsaP256Sha256
  signEd25519 : model.signEd25519 = Signature.ed25519Sign
  signEcdsa : model.signEcdsa = Signature.ecdsaP256Sha256Sign
  rsaPrivate : model.rsaPrivate = RSA.privateOp
  ecPublic : model.ecPublic = ECDSA.publicKey
  ecSign : model.ecSign = ECDSA.signDigest
  ecVerify : model.ecVerify = ECDSA.verifyDigest
  ecdh : model.ecdh = ECDH.ecdh
  mlkemKeygen : model.mlkemKeygen = MLKEM768.keygen
  mlkemEncapsulate : model.mlkemEncapsulate = MLKEM768.encapsulate
  mlkemDecapsulate : model.mlkemDecapsulate = MLKEM768.decapsulate
  encrypt : model.encrypt = ChaCha20Poly1305.encrypt
  decrypt : model.decrypt = ChaCha20Poly1305.decrypt
  aesEncrypt : model.aesEncrypt = AesGcm.encrypt
  aesDecrypt : model.aesDecrypt = AesGcm.decrypt

def Model.native : Model where
  sha256 := HaclStar.sha256
  hmac := hmacSha256
  extract := Hkdf.extractSha256
  expand := Hkdf.expandSha256
  sha384 := HaclStar.sha384
  sha512 := HaclStar.sha512
  hmac384 := hmacSha384
  extract384 := Hkdf.extractSha384
  expand384 := Hkdf.expandSha384
  x25519Base := X25519.base
  x25519 := X25519.ecdh
  p256Public := P256.publicKey
  p256 := P256.ecdh
  ed25519 := Signature.ed25519
  ecdsa := Signature.ecdsaP256Sha256
  signEd25519 := Signature.ed25519Sign
  signEcdsa := Signature.ecdsaP256Sha256Sign
  rsaPrivate := RSA.privateOp
  ecPublic := ECDSA.publicKey
  ecSign := ECDSA.signDigest
  ecVerify := ECDSA.verifyDigest
  ecdh := ECDH.ecdh
  mlkemKeygen := MLKEM768.keygen
  mlkemEncapsulate := MLKEM768.encapsulate
  mlkemDecapsulate := MLKEM768.decapsulate
  encrypt := ChaCha20Poly1305.encrypt
  decrypt := ChaCha20Poly1305.decrypt
  aesEncrypt := AesGcm.encrypt
  aesDecrypt := AesGcm.decrypt

theorem Model.native_corresponds : Model.native.Corresponds := by
  constructor <;> rfl

end HaclStar
