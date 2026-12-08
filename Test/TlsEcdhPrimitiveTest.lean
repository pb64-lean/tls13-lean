import HaclStar.ECDH
import HaclStar.Hex

open HaclStar
open HaclStar.ECDSA

/-! NIST CAVS 14.1 ECC CDH Primitive vectors (SP800-56A), as retained in the
pinned Go 1.24.8 crypto/ecdh/ecdh_test.go vectors table. Expected points and
secrets are fixed independent inputs; this test never regenerates them. The
malformed classes adapt that file's invalidPrivateKeys/invalidPublicKeys tables.
All private scalars in this file are public disposable test constants. -/

@[nospecialize] private def same [BEq α] (left right : α) : Bool := BEq.beq left right
local infix:50 (priority := high) " == " => same

private def check (value : Bool) (label : String) : IO Unit :=
  unless value do throw (IO.userError label)

private def need (value : Option α) (label : String) : IO α :=
  match value with
  | some value => pure value
  | none => throw (IO.userError label)

private def bytes (size : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate size value⟩

private def scalar (curve : Curve) (value : Nat) : ByteArray :=
  ⟨(Array.range curve.scalarBytes).map fun i =>
    ((value >>> (8 * (curve.scalarBytes - 1 - i))) &&& 255).toUInt8⟩

private structure ECDHVector where
  curve : Curve
  privateKey : String
  publicKey : String
  peerPublicKey : String
  sharedSecret : String

private def vectors : Array ECDHVector := #[
  { curve := .p256
    privateKey := "7d7dc5f71eb29ddaf80d6214632eeae03d9058af1fb6d22ed80badb62bc1a534"
    publicKey := "04ead218590119e8876b29146ff89ca61770c4edbbf97d38ce385ed281d8a6b23028af61281fd35e2fa7002523acc85a429cb06ee6648325389f59edfce1405141"
    peerPublicKey := "04700c48f77f56584c5cc632ca65640db91b6bacce3a4df6b42ce7cc838833d287db71e509e3fd9b060ddb20ba5c51dcc5948d46fbf640dfe0441782cab85fa4ac"
    sharedSecret := "46fc62106420ff012e54a434fbdd2d25ccc5852060561e68040dd7778997bd7b" },
  { curve := .p384
    privateKey := "3cc3122a68f0d95027ad38c067916ba0eb8c38894d22e1b15618b6818a661774ad463b205da88cf699ab4d43c9cf98a1"
    publicKey := "049803807f2f6d2fd966cdd0290bd410c0190352fbec7ff6247de1302df86f25d34fe4a97bef60cff548355c015dbb3e5fba26ca69ec2f5b5d9dad20cc9da711383a9dbe34ea3fa5a2af75b46502629ad54dd8b7d73a8abb06a3a3be47d650cc99"
    peerPublicKey := "04a7c76b970c3b5fe8b05d2838ae04ab47697b9eaf52e764592efda27fe7513272734466b400091adbf2d68c58e0c50066ac68f19f2e1cb879aed43a9969b91a0839c4c38a49749b661efedf243451915ed0905a32b060992b468c64766fc8437a"
    sharedSecret := "5f9d29dc5e31a163060356213669c8ce132e22f57c9a04f40ba7fcead493b457e5621e766c40a2e3d4d6a04b25e533f1" },
  { curve := .p521
    privateKey := "017eecc07ab4b329068fba65e56a1f8890aa935e57134ae0ffcce802735151f4eac6564f6ee9974c5e6887a1fefee5743ae2241bfeb95d5ce31ddcb6f9edb4d6fc47"
    publicKey := "0400602f9d0cf9e526b29e22381c203c48a886c2b0673033366314f1ffbcba240ba42f4ef38a76174635f91e6b4ed34275eb01c8467d05ca80315bf1a7bbd945f550a501b7c85f26f5d4b2d7355cf6b02117659943762b6d1db5ab4f1dbc44ce7b2946eb6c7de342962893fd387d1b73d7a8672d1f236961170b7eb3579953ee5cdc88cd2d"
    peerPublicKey := "0400685a48e86c79f0f0875f7bc18d25eb5fc8c0b07e5da4f4370f3a9490340854334b1e1b87fa395464c60626124a4e70d0f785601d37c09870ebf176666877a2046d01ba52c56fc8776d9e8f5db4f0cc27636d0b741bbe05400697942e80b739884a83bde99e0f6716939e632bc8986fa18dccd443a348b6c3e522497955a4f3c302f676"
    sharedSecret := "005fc70477c3e63bc3954bd0df3ea0d1f41ee21746ed95fc5e1fdf90930d5e136672d72cc770742d1711c3c3a4c334a0ad9759436a4d3c5bf6e74b9578fac148c831" }]

private def vectorAndMalformed (vector : ECDHVector) : IO Unit := do
  let curve := vector.curve
  let privateKey := Hex.decode! vector.privateKey
  let publicKey := Hex.decode! vector.publicKey
  let peer := Hex.decode! vector.peerPublicKey
  let secret := Hex.decode! vector.sharedSecret
  check (ECDSA.publicKey curve privateKey == some publicKey) s!"{curve.name} NIST public derivation"
  check (ECDH.ecdh curve privateKey peer == some secret) s!"{curve.name} NIST shared secret"
  check (secret.size == curve.scalarBytes) s!"{curve.name} fixed-width NIST secret"
  if curve == .p521 then
    check (secret[0]? == some 0) "P-521 leading-zero vector lost its zero"
  if curve != .p256 then
    check (ECDH.Native.ecdh curve.tag privateKey peer == some secret)
      s!"{curve.name} raw native NIST vector"

  let invalidScalars := #[ByteArray.empty, ⟨#[1]⟩,
    bytes (curve.scalarBytes-1) 1, bytes (curve.scalarBytes+1) 1, bytes 200 1,
    scalar curve 0, scalar curve curve.order, scalar curve (curve.order+1),
    bytes curve.scalarBytes 255]
  for bad in invalidScalars do
    check ((ECDH.ecdh curve bad peer).isNone) s!"{curve.name} invalid private input accepted"
    if curve != .p256 then
      check ((ECDH.Native.ecdh curve.tag bad peer).isNone)
        s!"{curve.name} raw native invalid private input accepted"

  let x := peer.extract 1 (1+curve.scalarBytes)
  let invalidPoints := #[ByteArray.empty, ⟨#[4]⟩, bytes 200 4, ⟨#[0]⟩,
    (⟨#[2]⟩ : ByteArray) ++ x, (⟨#[3]⟩ : ByteArray) ++ x,
    peer.set! 0 6, peer.set! 0 7, peer.extract 0 (peer.size-1), peer.push 0,
    (bytes curve.pointBytes 0).set! 0 4,
    (bytes curve.pointBytes 255).set! 0 4,
    peer.set! (peer.size-1) (peer[peer.size-1]! ^^^ 1)]
  for bad in invalidPoints do
    check ((ECDH.ecdh curve privateKey bad).isNone) s!"{curve.name} invalid public input accepted"
    if curve != .p256 then
      check ((ECDH.Native.ecdh curve.tag privateKey bad).isNone)
        s!"{curve.name} raw native invalid public input accepted"
  for other in vectors do
    if other.curve != curve then
      check ((ECDH.ecdh curve privateKey (Hex.decode! other.peerPublicKey)).isNone)
        "cross-curve point representation accepted"

  -- Known scalar 1 preserves the peer's x coordinate; small bilateral
  -- histories complement the independent expected NIST bytes above.
  check (ECDH.ecdh curve (scalar curve 1) peer == some x)
    s!"{curve.name} scalar-one point multiplication"
  for a in [1,2,3,17] do
    for b in [1,2,3,17] do
      let aKey := scalar curve a
      let bKey := scalar curve b
      let aPoint ← need (ECDSA.publicKey curve aKey) "small scalar public key"
      let bPoint ← need (ECDSA.publicKey curve bKey) "small scalar peer key"
      let ab ← need (ECDH.ecdh curve aKey bPoint) "small scalar ECDH"
      let ba ← need (ECDH.ecdh curve bKey aPoint) "small scalar reverse ECDH"
      check (ab == ba && ab.size == curve.scalarBytes) "bilateral ECDH mismatch or width"

def main : IO Unit := do
  for vector in vectors do vectorAndMalformed vector
  let p384 ← need vectors[1]? "missing P-384 vector"
  let scalar := Hex.decode! p384.privateKey
  let point := Hex.decode! p384.peerPublicKey
  check ((ECDH.Native.ecdh 0 scalar point).isNone) "native ECDH must not replace HACL P-256"
  check ((ECDH.Native.ecdh 255 scalar point).isNone) "unknown ECDH curve tag"
  IO.println "NIST ECDH vectors, exact widths, malformed inputs and bilateral histories passed"
