import HaclStar.ECDH
import HaclStar.Hex

open HaclStar HaclStar.ECDSA

/-! Fixed ECDSA vectors from OpenSSL 3.3.3 (EC_POINT_mul, ECDSA_do_sign_ex,
ECDSA_do_verify) and ECDH vectors from RFC 5903. All private keys and nonces
here are public test inputs. -/

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def fixed (width value : Nat) : ByteArray :=
  ⟨(Array.range width).map fun i => (value >>> (8 * (width - i - 1))).toUInt8⟩

private def digestBytes (size : Nat) : ByteArray :=
  ⟨(Array.range size).map fun i => (73 * i + size + 53).toUInt8⟩

private structure EcdsaVector where
  curve : Curve
  generator : String
  doubled : String
  key : String
  publicPoint : String
  wrappedPoint : String
  zeroSKey : String
  equalSummandKey : String
  signatures : Array (Nat × String)

/-- Each signature uses the explicit nonce n − (digestBytes.size² + 1). -/
private def signingVectors : Array EcdsaVector := #[
  { curve := .p224
    generator := "04" ++
      "b70e0cbd6bb4bf7f321390b94a03c1d356c21122343280d6115c1d21" ++
      "bd376388b5f723fb4c22dfe6cd4375a05a07476444d5819985007e34"
    doubled := "04" ++
      "706a46dc76dcb76798e60e6d89474788d16dc18032d268fd1a704fa6" ++
      "1c2b76a7bc25e7702a704fa986892849fca629487acf3709d2e4e8bb"
    key := "a857b69256fe77fe95f25982817832e89f9a9d3870753c809d075fa9"
    publicPoint := "04" ++
      "ec205b46e0feded866aec8179cbcb14d1b32b91ef77ab64dd64e83dd" ++
      "e1bc5da6bc2807c6abd6e098c686d3b0791035c7b6f9a049e480fd3b"
    wrappedPoint := "04" ++
      "ffffffffffffffffffffffffffff16a2e0b8f03e13dd29455c5c2a40" ++
      "06d2735eded7980d4853d5514ab5fade1311fc355a7589bfa859c42a"
    zeroSKey := "3c0f5f09422b78b9c52cade3ebcf9471ffef430462efaf61d6151e55"
    equalSummandKey := "97759635e3b23ad3e70d09333795ba8e606bf7851fea9fb6397b8c2e"
    signatures := #[
      (20, "db8651ec8ef6384098206c8c6de9f10286c01e5942a238fca0b04a0e" ++
        "2b9f044572d85ded50b380dad4610b036e4c6c3888820a8cdf7eb4c9"),
      (32, "30a6298cffd399462c04aa3a1894dd7827111bea0071fe0cf9ef51e4" ++
        "fa4f2ec4c17c85f5774df5c698d0d0eba8f5c5b994f044aeffdecd49"),
      (48, "d11653d7bead73db9299bedacdbfb5669b96d9b8908e8e276a4c9af5" ++
        "cdacd56eb25943fa28dd5cab838e73cd2e87bd15ceb12885bde6af9f"),
      (64, "2b9fb0bd7d30bdbb0f8c3b808a164d14907a93bcc638852316d6b417" ++
        "98a27893de02f7bb05390872fb1ed2fe444b92925bd80dfffedb5805")] },
  { curve := .p256
    generator := "04" ++
      "6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296" ++
      "4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5"
    doubled := "04" ++
      "7cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978" ++
      "07775510db8ed040293d9ac69f7430dbba7dade63ce982299e04b79d227873d1"
    key := "15856973dde1c3c514a0de36ad6027eae8f0b615553d1e99e9aa8e71fe1b11dc"
    publicPoint := "04" ++
      "45563f9739392de4ac0ba0d2fb63d81c9079e35ea31123ea879fcef2d68f0d22" ++
      "eb05228983e8dd8074b533f9b9e8974395fac8b5512e4bb67305f43e03300c08"
    wrappedPoint := "04" ++
      "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632554" ++
      "b7b0f3ef25bcb11057f7ba76eb0cd78ea285aba2e67538111ce200179e4a2dc0"
    zeroSKey := "b572449c3dab72244a8f7b431154eab7aef6f583134741e0670f29c0147347be"
    equalSummandKey := "422b986ae28426801ccb5dc26bb7db885b12871e7f582c5031e10aa0b841e55f"
    signatures := #[
      (20, "577ed7ad714c39bcd3834ff61567225ceb804e7da93d06fbe5d5482bc27bf322" ++
        "deda3ed4ecd1a42f32b11a60d987bc24aa0da4f3f9c6f13e22a31c6aecfd25f8"),
      (32, "039ec006cc2edd56b9dfea35bbcb38155aab73d69fcd08f53e4c47ef3ce46c88" ++
        "f58e22d603099b89cdbd4e5b5da5717a1615394ade72966f5f783a542d25e8af"),
      (48, "6811518aacd1e9edd460a74f1a5bbe60e8343ac96c2bad3f7392dc8c69327820" ++
        "d932798809e34b6f28dbaca59b08de77a2e3ad793506a40bbeb579cb0d90c31e"),
      (64, "0f75e9e96a5bff7f4d75cf78cbd28ac9a3a3c1ad61166c45c0c9a94242df2c4e" ++
        "65b4a86c6f49c3b7d9d169710553219535c3e9b8c5295e351910a1b27bc6452b")] },
  { curve := .p384
    generator := "04" ++
      "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7" ++
      "3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f"
    doubled := "04" ++
      "08d999057ba3d2d969260045c55b97f089025959a6f434d651d207d19fb96e9e4fe0e86ebe0e64f85b96a9c75295df61" ++
      "8e80f1fa5b1b3cedb7bfe8dffd6dba74b275d875bc6cc43e904e505f256ab4255ffd43e94d39e22d61501e700a940e80"
    key := "c91c083bed50336c23412714e2e20c06d14ee018d5e866b3cfac9b93a13e80834295d97959bb101fe1489f59f4770c35"
    publicPoint := "04" ++
      "7535c73db62625b4dd18006d054a53ef36595342ece625599d33472c5e7abc5871d5949e2c4cd6904db801e2e07b3409" ++
      "8822780ac7cb8b4848cbfafceeaa19192b8f1d5d1809a5ed19f47e184c052d4b66368b779b061db7569989a9df5b0dee"
    wrappedPoint := "04" ++
      "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52975" ++
      "98b248e2aa2e6b74c382b3a9db8b52ec8b9a069fa43839834605494060c35d0f782a95716dfa9755d908150fc118f5ba"
    zeroSKey := "3fcbaf7726755d0ee6196cdcf440485ea0fd86d18d9834aa13b2736540ad1181f91444e145db94eb9aa615638078a12d"
    equalSummandKey := "756c3edcd057a4fb0929f84a555d00fd9a06bfb58e0bf5a72706935c725cf1c0cc70788c3f112f7e37688de8edc09567"
    signatures := #[
      (20, "2144aacc14e2c7bcb8aae41dee57e864ac2e3b2367a19fb0af61efd9dfed880f3971fdff2d2e8e1b404918936efaf949" ++
        "37906f19f030dcf6657309ea502edacc8064c42ceb9e36f8a147f6a0205c2071f5596e9560f4719f515ef5669c4ab128"),
      (32, "5299572898e5fac9485877e15f36ce4e1fdddcbe8ef472c0f71c7fc2b453130871f17328d2e33c4a2a1bd4a69d4e8504" ++
        "a888a5eadd386c409613b19ac292fdd3c307038f7125d262de6b49c0e01585baab5c2018f43c734c3e1d7e01e7979a0f"),
      (48, "9e83890a42db7be456d3e60c702094e081eaea81f73eddd89f15157fae69ab72e4c2f01b2860d08af87bfb0346694ff3" ++
        "b75050950bfbc6b737cb67f1c0366f84b9070b3e070249258f7106dcde1bc8aed1b67e9424d96c74eff21c2aabae1644"),
      (64, "a7556c627c0435b4a5159e8fa4fb586ab4e0a5fd02cccd9deb11915cc7835dd538d715aeb447f83db49c0dd4c70db0cc" ++
        "adaa110b6d80ca33278d53cf8f8501da136f43674e7aaa356c47d1a06245bc3a5d50de6708f5cc47ee772f2783a1b065")] },
  { curve := .p521
    generator := "04" ++
      "00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66" ++
      "011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650"
    doubled := "04" ++
      "00433c219024277e7e682fcb288148c282747403279b1ccc06352c6e5505d769be97b3b204da6ef55507aa104a3a35c5af41cf2fa364d60fd967f43e3933ba6d783d" ++
      "00f4bb8cc7f86db26700a7f3eceeeed3f0b5c6b5107c4da97740ab21a29906c42dbbb3e377de9f251f6b93937fa99a3248f4eafcbe95edc0f4f71be356d661f41b02"
    key := "00a353d2ed244a27b55acab5099993ed3b548341f60a73342dc01084732bbf6eea981f20588d2376a826e5e4ad98df9a762622c38883f0a5f503868c98333d7dcb22"
    publicPoint := "04" ++
      "00cd2d933cd577b5b82253565963044af5f17334408ec5273ce1bb5b7faad0fa1474945b3eaf6889dcb0617d6bc6a30be899bc7348ccf51ba5bb41b75439c024e6a0" ++
      "00ea1d73a926580b0b12f05be4167bb1b7ba0350df52d1c4d5622b36e3c5bee693f428f25aafec25da14bbf52ec3d6f99e89de3566d12a116c2f1a8b20b368c87012"
    wrappedPoint := "04" ++
      "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e9138640a" ++
      "00a3fdf71a87029f50ae7208efce0410ed3129c20f5140ad2b59814b9f086f80b1888b712a205bb0b6fca452fa2f82ee6351e17aa37568dc150079d557690451d572"
    zeroSKey := "0165ab924292d7b69d02632a0b046dff9d7885efe248d11c926f24faa85eb5db3f9bbfb34b744e0804eb17fb5f67f32cc13484845566a8f433a522e571201164ccac"
    equalSummandKey := "00ea35f5f90a6b80f790967d1c7b5e35c4ec71945dfa50e86437634aac5222ebcb6996b86ea9e319e436cfe38b1245606ec3715eb53282bdf133b3de8e0bafdc885f"
    signatures := #[
      (20, "015f6300459b8d208edc5ef09747eb259638773727c2031ec7f248bf7a27985bbbe3fbe4e698ddf4013a4aa61d5c8f3d40239df5ed57f19a85e04d29e0b489e33321" ++
        "01f188282ad05b718762333224bc7babe26a7a93e3e085cd3f7045b4a4366cbcff09859516fe7c175b62f77c5bf1d5c94333c7b3887260d01790001558df151c598d"),
      (32, "00c6455260228b4d5bbaf2ff3ba63274cd1842ed6303d18c2048c80fb41422ea1ffb0e296b54cb6b64f859375cfac8e346374b7ec4b9100b7565262c0aa47b15b310" ++
        "00b88bc5497114df9e2381dd0392a3e920277333852ede3e7c24dd6d954acf98156587a2cee3504624c74eeca76bf78e1ee6d5d90398457dc20c57dc5a7978b9dcdb"),
      (48, "005240699c5005309baf4a2c5e0e27ea62aab2a55cdab7cbdc1135e02c25a962656e3d323749b96e731d168cc4a1d472f86542476f55204ebd4f6c724942bae07697" ++
        "01838d17e5aef3f1f4455b487bbf0c3f29cb2b94a45fa5f66fe957837d7478f03aa55db4cc1d62119a7be571a925ea03087c1c6b048ea66f8d66b1ee073cfae0ad68"),
      (64, "012e2be7c3f8cc523c60989ff36b1aff1c3a34194c270a552bdf337f0c19388c188876575ced9bd6b6b3afcdad16584b7b0ad36ca0c66d741667109c884a3c72b162" ++
        "0138e09eb39a99d5b4319c2b00bfc07f2a7a1414f7036227e2619637b35fa3c2f64955d78dda98b979442b803700eeaeae262f86520840c07594670b4be566bd4370")] }]

private def checkPublicKeys (v : EcdsaVector) : IO Unit := do
  let c := v.curve
  let w := c.scalarBytes
  let g := Hex.decode! v.generator
  let negG := g.extract 0 (1+w) ++ fixed w (c.prime - scalarValue (g.extract (1+w) g.size))
  for (value, expected) in #[(fixed w 1, g), (fixed w 2, Hex.decode! v.doubled),
      (fixed w (c.order-1), negG), (Hex.decode! v.key, Hex.decode! v.publicPoint)] do
    check s!"{c.name} public key at {Hex.encode value}" (publicKey c value == some expected)
    let rawExpected := if c == .p256 then none else some expected
    check s!"{c.name} native public-key contract" (Native.publicKey c.tag value == rawExpected)

/-- SHA-1 reaches the handshake API. The SHA-2 verifier accepts every curve,
while the generic SHA-2 signer covers the three curves outside HaclStar.P256. -/
private def checkSignatures (v : EcdsaVector) : IO Unit := do
  let c := v.curve
  let d := Hex.decode! v.key
  let q := Hex.decode! v.publicPoint
  let w := c.scalarBytes
  for (size, signatureHex) in v.signatures do
    let prefixLabel := s!"{c.name}/{size} bytes"
    let digest := digestBytes size
    let k := fixed w (c.order - (size*size + 1))
    let raw := Hex.decode! signatureHex
    let r := raw.extract 0 w
    let s := raw.extract w (2*w)
    check s!"{prefixLabel} native handshake signature"
      (Native.signHandshakeDigest c.tag d digest k == some raw)
    check s!"{prefixLabel} handshake signature" (signHandshakeDigest c d digest k == some raw)
    let expected := if c != .p256 && size != 20 then some raw else none
    check s!"{prefixLabel} native SHA-2 signer" (Native.signDigest c.tag d digest k == expected)
    check s!"{prefixLabel} SHA-2 signer" (signDigest c d digest k == expected)
    check s!"{prefixLabel} native verification" (Native.verifyDigest c.tag q digest r s)
    check s!"{prefixLabel} handshake verification" (verifyHandshakeDigest c q digest r s)
    check s!"{prefixLabel} SHA-2 verification" (verifyDigest c q digest r s == (size != 20))
    let changed := digest.set! 0 (digest[0]! ^^^ 1)
    check s!"{prefixLabel} tampered digest" (!Native.verifyDigest c.tag q changed r s)

/-- Encode a small integer in an admitted SHA-2 digest whose leftmost retained
bits give that integer. P-224 consumes only the first 28 bytes. -/
private def digestInteger (c : Curve) (z : Nat) : ByteArray :=
  match c with
  | .p224 => fixed 28 z ++ fixed 4 0
  | .p256 | .p521 => fixed 32 z
  | .p384 => fixed 48 z

private def checkArithmeticBoundaries (v : EcdsaVector) : IO Unit := do
  let c := v.curve
  let w := c.scalarBytes
  let one := fixed w 1
  let zeroDigest := fixed 32 0
  let g := Hex.decode! v.generator
  let wrapped := Hex.decode! v.wrappedPoint
  -- With z=0 and r=s, the verifier computes R=Q. OpenSSL constructed Q
  -- with x=n+r, so the final x-coordinate reduction is observable.
  let x := scalarValue (wrapped.extract 1 (1+w))
  let wrappedR := fixed w (x - c.order)
  check s!"{c.name} wraparound fixture" (x > c.order && x < c.prime)
  check s!"{c.name} verify x ≥ n" (verifyDigest c wrapped zeroDigest wrappedR wrappedR)

  let z1 := digestInteger c 1
  -- k=1 gives r=x(G), and the key d=−r⁻¹ gives z+rd=0. A retry
  -- with an implicit nonce would turn this failure into a valid signature.
  let badD := Hex.decode! v.zeroSKey
  check s!"{c.name} zero s, handshake signer" (Native.signHandshakeDigest c.tag badD z1 one).isNone
  check s!"{c.name} zero s, SHA-2 signer" (Native.signDigest c.tag badD z1 one).isNone
  -- Q=−G and z=r=s=1 make the two verification terms cancel.
  let negG := g.extract 0 (1+w) ++ fixed w (c.prime - scalarValue (g.extract (1+w) g.size))
  check s!"{c.name} verification sum at infinity" (!Native.verifyDigest c.tag negG z1 one one)
  -- For Q=[r⁻¹]G, z=s=1 and r=x(2G) mod n, both summands are G.
  let doubled := Hex.decode! v.doubled
  let r2 := fixed w (scalarValue (doubled.extract 1 (1+w)) % c.order)
  let eqD := Hex.decode! v.equalSummandKey
  let some eqQ := publicKey c eqD | throw (IO.userError s!"{c.name} equal-summand public key")
  check s!"{c.name} verification doubles equal summands" (Native.verifyDigest c.tag eqQ z1 r2 one)
  check s!"{c.name} self-verify with equal summands"
    (signHandshakeDigest c eqD z1 (fixed w 2) == some (r2 ++ one))

  if c != .p521 then
    let r := scalarValue (g.extract 1 (1+w)) % c.order
    for delta in [0, 1] do
      let digest := digestInteger c (c.order + delta)
      let s := fixed w ((r + delta) % c.order)
      let sig := fixed w r ++ s
      check s!"{c.name} signing digest n+{delta}" (signHandshakeDigest c one digest one == some sig)
      check s!"{c.name} verifying digest n+{delta}" (verifyDigest c g digest (fixed w r) s)

private def checkInputContracts (v : EcdsaVector) : IO Unit := do
  let c := v.curve
  let w := c.scalarBytes
  let key := Hex.decode! v.key
  let q := Hex.decode! v.publicPoint
  let digest := digestBytes 32
  let one := fixed w 1
  let some (_, sigHex) := v.signatures.find? (fun entry => entry.1 == 32)
    | throw (IO.userError "missing SHA-256 fixture")
  let sig := Hex.decode! sigHex
  let r := sig.extract 0 w
  let s := sig.extract w sig.size
  let badScalars := #[
    ("zero", fixed w 0), ("order", fixed w c.order), ("order+1", fixed w (c.order+1)),
    ("short", one.extract 1 w), ("long", one.push 0), ("empty", ByteArray.empty)]
  for (label, value) in badScalars do
    check s!"{c.name} {label} private scalar" (publicKey c value).isNone
    check s!"{c.name} native {label} private scalar" (Native.publicKey c.tag value).isNone
    check s!"{c.name} {label} handshake signing key" (Native.signHandshakeDigest c.tag value digest one).isNone
    check s!"{c.name} {label} handshake nonce" (Native.signHandshakeDigest c.tag key digest value).isNone
    check s!"{c.name} {label} SHA-2 signing key" (Native.signDigest c.tag value digest one).isNone
    check s!"{c.name} {label} SHA-2 nonce" (Native.signDigest c.tag key digest value).isNone
    check s!"{c.name} {label} verification r" (!Native.verifyDigest c.tag q digest value s)
    check s!"{c.name} {label} verification s" (!Native.verifyDigest c.tag q digest r value)
    check s!"{c.name} {label} ECDH key" (ECDH.Native.ecdh c.tag value q).isNone
  -- For Q=G and r=s=x(G), any all-zero digest has z=0 and would verify
  -- if the raw verifier skipped the length guard.
  let g := Hex.decode! v.generator
  let gr := fixed w (scalarValue (g.extract 1 (1+w)) % c.order)
  for size in [0, 19, 21, 28, 31, 33, 47, 49, 63, 65, 66] do
    let wrong := fixed size 0
    check s!"{c.name}/{size} handshake digest rejection" (Native.signHandshakeDigest c.tag key wrong one).isNone
    check s!"{c.name}/{size} SHA-2 digest rejection" (Native.signDigest c.tag key wrong one).isNone
    check s!"{c.name}/{size} verify digest rejection" (!Native.verifyDigest c.tag g wrong gr gr)
  let x := q.extract 1 (1+w)
  let y := q.extract (1+w) q.size
  let marker := q.extract 0 1
  let mut badPoints := #[
    ("x=p", marker ++ fixed w c.prime ++ y), ("y=p", marker ++ x ++ fixed w c.prime),
    ("off-curve (0,0)", marker ++ fixed (2*w) 0), ("infinity", fixed 1 0),
    ("compressed-even prefix", q.set! 0 2), ("compressed-odd prefix", q.set! 0 3),
    ("compressed point", (fixed 1 2) ++ x),
    ("short", q.extract 0 (q.size-1)), ("long", q.push 0), ("empty", ByteArray.empty)]
  if c == .p521 then
    badPoints := badPoints.push ("unused high x bit", q.set! 1 (q[1]! ||| 2))
    badPoints := badPoints.push ("unused high y bit", q.set! (1+w) (q[1+w]! ||| 2))
    let high := one.set! 0 2
    check "P-521 unused scalar bit" (Native.publicKey c.tag high).isNone
    check "P-521 unused nonce bit" (Native.signHandshakeDigest c.tag key digest high).isNone
    check "P-521 unused ECDH scalar bit" (ECDH.Native.ecdh c.tag high q).isNone
  for (label, point) in badPoints do
    check s!"{c.name} verify malformed point {label}" (!Native.verifyDigest c.tag point digest r s)
    check s!"{c.name} ECDH malformed point {label}" (ECDH.ecdh c key point).isNone
    check s!"{c.name} native ECDH malformed point {label}" (ECDH.Native.ecdh c.tag key point).isNone
  if c == .p224 || c == .p256 then
    check s!"{c.name} ECDH native tag rejection" (ECDH.Native.ecdh c.tag key q).isNone
  if c == .p224 then
    check "P-224 ECDH curve admission" (ECDH.ecdh c key q).isNone
  for tag in [(4 : UInt8), 255] do
    check s!"unknown tag {tag} public key" (Native.publicKey tag key).isNone
    check s!"unknown tag {tag} handshake signer" (Native.signHandshakeDigest tag key digest one).isNone
    check s!"unknown tag {tag} SHA-2 signer" (Native.signDigest tag key digest one).isNone
    check s!"unknown tag {tag} verifier" (!Native.verifyDigest tag q digest r s)
    check s!"unknown tag {tag} ECDH" (ECDH.Native.ecdh tag key q).isNone

/-- OpenSSL points Q with the first admissible small x, plus x(2Q) mod n.
Changing x to p+x preserves the field equation if the decoder silently reduces.
For z=0 and s=r/2, the verification equation gives R=2Q. -/
private def canonicalVectors : Array (Curve × Nat × String × String) := #[
  (.p224, 3,
    "7cac269c67bd55ea14efff4eadefe5e74978514af14c88fab46ec046",
    "cdfac0ebc334579974d0bba263bfe9f127b1e8cf69047070e6fc6ddc"),
  (.p256, 0,
    "66485c780e2f83d72433bd5d84a06bb6541c2af31dae871728bf856a174f93f4",
    "c2242be359879ecf8a92b8d979c6dc96d9005a00236ba20e7eb2465fe76829b4"),
  (.p384, 0,
    "3cf99ef04f51a5ea630ba3f9f960dd593a14c9be39fd2bd215d3b4b08aaaf86bbf927f2c46e52ab06fb742b8850e521e",
    "e4e7e016520123e12ff7f1681c4cbde6d59bc7d5f5eafbe9a2b16ba000df18cd02f115da375615bcfdd3019154164f90"),
  (.p521, 0,
    "012df13601594a883ef2d935e44bb90bf4d6619b74e52af7552f97769011c0719eb439cfab2a88d40fe59a2bed1f43557169a2d0a2ccd280c607b92bbf51ffe0b078",
    "0052bff1f2f480b9de913b25affcb046fb9d40736fc4c0a96814e0e4a5e19aaa80d3cad373012e2b52fdd4b900e88f472c09fec3edc0a6a15648e01d74b8c872bf02")]

private def checkCanonicalCoordinates : IO Unit := do
  for (c, x, yHex, rHex) in canonicalVectors do
    let w := c.scalarBytes
    let y := Hex.decode! yHex
    let r := Hex.decode! rHex
    let s := fixed w ((scalarValue r * ((c.order+1)/2)) % c.order)
    let q := fixed 1 4 ++ fixed w x ++ y
    let noncanonical := fixed 1 4 ++ fixed w (c.prime+x) ++ y
    let z := fixed 32 0
    check s!"{c.name} canonical small-x point" (Native.verifyDigest c.tag q z r s)
    check s!"{c.name} noncanonical p+x with valid field equation"
      (!Native.verifyDigest c.tag noncanonical z r s)
    if c == .p384 || c == .p521 then
      check s!"{c.name} finite point with all-zero x"
        (ECDH.Native.ecdh c.tag (fixed w 1) q == some (fixed w x))
      check s!"{c.name} noncanonical ECDH x"
        (ECDH.Native.ecdh c.tag (fixed w 1) noncanonical).isNone
    if c == .p521 then
      let yAlias := fixed 1 4 ++ fixed w x ++ fixed w (scalarValue y + c.prime)
      check "P-521 noncanonical p+y with valid field equation" (!Native.verifyDigest c.tag yAlias z r s)
      check "P-521 noncanonical ECDH y" (ECDH.Native.ecdh c.tag (fixed w 1) yAlias).isNone

private structure ExchangeVector where
  curve : Curve
  initiator : String
  initiatorPoint : String
  responder : String
  responderPoint : String
  shared : String

/-- RFC 5903, sections 8.2 and 8.3. Prepend SEC1's uncompressed tag to the
published coordinates and preserve the fixed-width secrets. -/
private def exchangeVectors : Array ExchangeVector := #[
  { curve := .p384
    initiator := "099f3c7034d4a2c699884d73a375a67f7624ef7c6b3c0f160647b67414dce655e35b538041e649ee3faef896783ab194"
    initiatorPoint := "04" ++
      "667842d7d180ac2cde6f74f37551f55755c7645c20ef73e31634fe72b4c55ee6de3ac808acb4bdb4c88732aee95f41aa" ++
      "9482ed1fc0eeb9cafc4984625ccfc23f65032149e0e144ada024181535a0f38eeb9fcff3c2c947dae69b4c634573a81c"
    responder := "41cb0779b4bdb85d47846725fbec3c9430fab46cc8dc5060855cc9bda0aa2942e0308312916b8ed2960e4bd55a7448fc"
    responderPoint := "04" ++
      "e558dbef53eecde3d3fccfc1aea08a89a987475d12fd950d83cfa41732bc509d0d1ac43a0336def96fda41d0774a3571" ++
      "dcfbec7aacf3196472169e838430367f66eebe3c6e70c416dd5f0c68759dd1fff83fa40142209dff5eaad96db9e6386c"
    shared := "11187331c279962d93d604243fd592cb9d0a926f422e47187521287e7156c5c4d603135569b9e9d09cf5d4a270f59746" },
  { curve := .p521
    initiator := "0037ade9319a89f4dabdb3ef411aaccca5123c61acab57b5393dce47608172a095aa85a30fe1c2952c6771d937ba9777f5957b2639bab072462f68c27a57382d4a52"
    initiatorPoint := "04" ++
      "0015417e84dbf28c0ad3c278713349dc7df153c897a1891bd98bab4357c9ecbee1e3bf42e00b8e380aeae57c2d107564941885942af5a7f4601723c4195d176ced3e" ++
      "017cae20b6641d2eeb695786d8c946146239d099e18e1d5a514c739d7cb4a10ad8a788015ac405d7799dc75e7b7d5b6cf2261a6a7f1507438bf01beb6ca3926f9582"
    responder := "0145ba99a847af43793fdd0e872e7cdfa16be30fdc780f97bccc3f078380201e9c677d600b343757a3bdbf2a3163e4c2f869cca7458aa4a4effc311f5cb151685eb9"
    responderPoint := "04" ++
      "00d0b3975ac4b799f5bea16d5e13e9af971d5e9b984c9f39728b5e5739735a219b97c356436adc6e95bb0352f6be64a6c2912d4ef2d0433ced2b6171640012d9460f" ++
      "015c68226383956e3bd066e797b623c27ce0eac2f551a10c2c724d9852077b87220b6536c5c408a1d2aebb8e86d678ae49cb57091f4732296579ab44fcd17f0fc56a"
    shared := "01144c7d79ae6956bc8edb8e7c787c4521cb086fa64407f97894e5e6b2d79b04d1427e73ca4baa240a34786859810c06b3c715a3a8cc3151f2bee417996d19f3ddea" }]

private def checkExchange (v : ExchangeVector) : IO Unit := do
  let c := v.curve
  let a := Hex.decode! v.initiator
  let b := Hex.decode! v.responder
  let aPoint := Hex.decode! v.initiatorPoint
  let bPoint := Hex.decode! v.responderPoint
  let ss := Hex.decode! v.shared
  -- P-521's initiator x starts with zero. Scalar one must preserve its width.
  let initiatorX := aPoint.extract 1 (1+c.scalarBytes)
  check s!"{c.name} scalar-one ECDH encoding"
    (ECDH.ecdh c (fixed c.scalarBytes 1) aPoint == some initiatorX)
  check s!"{c.name} RFC 5903 initiator public key" (publicKey c a == some aPoint)
  check s!"{c.name} RFC 5903 responder public key" (publicKey c b == some bPoint)
  for (key, peer) in #[(a, bPoint), (b, aPoint)] do
    check s!"{c.name} RFC 5903 native shared x" (ECDH.Native.ecdh c.tag key peer == some ss)
    check s!"{c.name} RFC 5903 shared x" (ECDH.ecdh c key peer == some ss)

def main : IO Unit := do
  for v in signingVectors do
    checkPublicKeys v
    checkSignatures v
    checkArithmeticBoundaries v
    checkInputContracts v
  checkCanonicalCoordinates
  for v in exchangeVectors do checkExchange v
  IO.println "NIST ECDSA and ECDH vectors and input contracts passed"
