import HaclStar.RSA

open HaclStar.RSA

/-- Encode exactly `width` big-endian bytes, including leading padding. -/
private def octets (width value : Nat) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity width
  for i in [0:width] do
    buf := buf.push (value >>> (8 * (width - 1 - i))).toUInt8
  return buf

private def unsigned (value : Nat) : ByteArray :=
  octets (value.log2 / 8 + 1) value

/-- Test-only RSA key material. OpenSSL generated the random primes. Python
computed `d = pow(e, -1, phi)`, `qInv = pow(q, -1, p)`, and the known answer
`pow(n // 5 + 17, d, n)`. Storing `(e*d-1)/phi` reconstructs d exactly. -/
private structure RsaVector where
  p : Nat
  q : Nat
  e : Nat
  phiMultiplier : Nat
  qInv : Nat
  expected : Nat

private def RsaVector.modulus (v : RsaVector) := v.p * v.q
private def RsaVector.exponent (v : RsaVector) :=
  (v.phiMultiplier * (v.p - 1) * (v.q - 1) + 1) / v.e
private def RsaVector.message (v : RsaVector) := v.modulus / 5 + 17
private def RsaVector.blind (v : RsaVector) := v.modulus / 7 + 13

private def RsaVector.crt (v : RsaVector) : CRT :=
  { p := unsigned v.p, q := unsigned v.q, dp := unsigned (v.exponent % (v.p - 1)),
    dq := unsigned (v.exponent % (v.q - 1)), qInv := unsigned v.qInv }

private def RsaVector.key (v : RsaVector) : Key :=
  { n := unsigned v.modulus, e := unsigned v.e, d := unsigned v.exponent, crt := some v.crt }

/-- q*qInv - 1 is a multiple of p, which gives the swapped CRT coefficient. -/
private def RsaVector.swapped (v : RsaVector) : RsaVector :=
  { v with p := v.q, q := v.p, qInv := v.q - (v.q * v.qInv - 1) / v.p }

private def toy : RsaVector := {
  p := 0x3d
  q := 0x35
  e := 17
  phiMultiplier := 15
  qInv := 0x26
  expected := 0xc3f
}

private def rsa1024 : RsaVector := {
  p := 0x1971d8f8c2acb58469e8ef940d04476d2bbf6e87d7fea9c25d4a16adc299c264ee3891c7ec45d35349e6a3a7bf43f973f15c8c435632b45cd525f487a4f9f54d9
  q := 0x6b4b81b06f8114d3ad34e9581c96ba132879d3ce3c143255812bbbfbaf90f77a155fb22b9adcdbea4ae900f36d3cc16d871b91d11ad31b3c72ca8d5a2a0a2e19
  e := 3
  phiMultiplier := 2
  qInv := 0x2349d2c2221307de2c2830ff4e0de7cded78e52259f5f4c4a3ba2c3ba17d7f50c04804b1db42cc9b34660c3bf00a1ee0880be63cee78c62edf1778d7e06582a6
  expected := 0x2f5def743cdd2d1ce96503001dec0674d44f13c018119c6c8ac6dc0a9ab17e7f9b6bfd019de610325bce090dcb2da9d23d2adcca9f77806e6ec30a99f9ce78c3ce3cfb6935ee3993d0506f3742b29aa6105e1f5a6b2cc14c8df6e1f115e012e96ed387810e5758065618deec36c9ee32102e64698be8cd63c56e01fe2a3d2b45
}

private def rsa2048 : RsaVector := {
  p := 0xc9de02907ee859b498dbc855517d00d72237851a709b9a79d5fac7c180a4af74f3d46c917bf5ce23250e083d39f4a5370fcb5751812e220453492f2ee18273052cead79c8067d9c9700af2c1931ea5d61b7b0e229777a7d2caaace529f13658285610b729f0dca604555031d21bd690c0663aa5297332849d1d8b53afd9465b5
  q := 0xdbae2044154d73c80ab3c722d0cfbdc6c5da8a278739fcc8e10ce0ab758681d1287b99d7ed0fea637c3d7dfb04d6fa3fd4118033095facbaeefe69bc0905f7cc598d8bf277b44fe7bc906d3f19c19c5a1e5cc17de945f1415534561062aecb45eeb9094f278b1d5a45d6ff5a7c8eb508f473a84fdd8fd29e7c7c246c250a2519
  e := 65537
  phiMultiplier := 50867
  qInv := 0x19e735535d6ad6ab6dbbef626699e8d0b9be8dcbb160d7f55e030cac05c757c60a18c003529a0d461edc25c88f374caec118c9dcf44d253fdc3b55da20736c1aab8bf204fc55012a02669a9ccb362fc2f68733486d00447aee3c7c215201cdc03a4963c79d0766f75edbfaa556e9e5c520f70b27c0ca91972b1aa1ea521bcee3
  expected := 0x934565e750d30fe77c809d76bbc74508ea8722806d2cb99040b8f8937fc203dd3b3a2a4d7c7ef5f486621baa79cec100141ca97f0d763ede5d1e7565b38605f0344402ac96719c088f3395050fc85df544293a9b4566d602e65a3e092ab900381c5121712284ebcf636cbc829fd50050f49cc3d808d373eaa3d7aee977b75fb7066442b2f35c3cfea133db6978672b05a21a65ad1692dc6951d98b0640a30d981048f3612199985ac32ad28e0b1a042dab3a944bd31160717588cee028977cd94a32085cce5cb18ee50fafd3e3dee2cc1f388ed036db02d908f9a0df3f59cc1f48e21487136298b84fbeae48f82fe79c68af788592b490994a4b2a155a3dfa62
}

private def rsa3072 : RsaVector := {
  p := 0xdf0262e414a9248ccd6a41eac9de04f1a3f949e39bd7a13c5dea519eb4dc639e8a39911d67c5bb0e4e62c2b5a98d28a09962d3753d8024ec44625c0f432d25aea16ccb4349aa9a713a9b7a5d6445b39e14d462daed19a30d5f774cf6d282ba40d20c0c89dad09a54b0b80b374e621a462d2b5fcf20fac78a766a67ccbc3299e9bb71a48b11506c0deeb8602cbe84b5a0b2d43947d08e4f1d0cf6bffe174dd9a493ee7140f51159733dbf6cd400bb1646a253a44b63cd062ad8af9697c586bb99
  q := 0xfef6b74e3519d6d2ba7684ef2cc3d9d5366ff3c7a42a95b393cbb476b7c741797f06cfc84525eb4804c1043b50f0e738878240d02dbb232bab9425ff1b4498b81990f2417cbcbbd024ea1ec1dabe5c0b94a8fdd082a6d4d55cbf1dea421005ceaaefb86bea4c72f5cad54e07aab43661a4aaf49d97d177ed56409334fedb08d83c257514f8f1b876ac04d4fc77519824281218328ea31a54c0124714ea1f814afbae2d36b81a932d8b63fd18c1a06f12954894671f795e6a1c69ad4b50f3b34f
  e := 65537
  phiMultiplier := 27436
  qInv := 0x1c971fb8d95b2b0dc52873550dad39c680092ff67e6ff355480fe7e4db0cdad0c9ed7ab66dcb0c021a8859981db9159664ad5531c5e2532c12247b7a9cc9ec4cb1e21b49260e427c5752da2121c240be52c30df952a8b2affa7c02b280293b2b40283e0ae3f121ba4a91747ab3c22a4e7d1619918b7fc99e8f603cc10f09feec64225d752f3f0afa1c714bb25c4853b6fc3015d5cff9cede88caf8f7724358e43c89c3734f160a5de70aad4b69fdb70a4c6cc8e8926b2f399672084560240077
  expected := 0xbe096f658e81922ddce8cfd8e7c7f04e325a5ac6a28920e273ca671aa4045875be4df7abf9ccaee49fd7423ccc165139880330ce507da6eb63b12574341b46e81c57c7362177edc393856ac3ca8f6ddcbad970ae1610bdb6421227a559987e3b3bdbc7f40eee4df056ac64a53252af5fbd02c80b9b3f52e30bb334d12446d32aa7215e1cf012e24c26313fd8428d26c2023f526f92d23fab647ac9fff94afd98e3f34d810defba6c6836f460577d29eefc17af026e015ac5dac225aa976c2637bdc63c94692af7355406c3dccbf218291d07ffd031ac28979b9748a719950691b09e864db7e2634388b395de6d39700c66d8a7df9471ce995d46c6842acfa8d892a800faca7d12d7df34feffaef2d5bd75240d25cdafb843665f678675c897ef09122707dfbef7d56e0cca967c8dcfe0a6a32e233cb27f6a976b39694d62fa9adad2b874dcc5192a5732f1a84a2fe3eec7273b5234dd2ef3432c3c56c12e3f1a6116d8b2c1045ef8bd7af0f9e9564e9f8c159750386928841eebd9472fa6a65f
}

private def rsa4096 : RsaVector := {
  p := 0xd39fce48120c73bc3e331b1beb00175a4ce3cfbef6225a30bc07f0f009e68105b1e61192b5b18830b1a84173603a52cfe54a20e14e3adbf968c6d390b1bff68be0b5655be3dea266fbb8e3dc3de223431bdd25a165ea240e2b1a982b99efee2e55d8804e147951322c106759c06595fb312c4fbee91d36f37c6e1ed6808adc0f9c6c08a98a435c4c56d7fd9f52016c26a85a63b10d05e4d7a1858a70191eda46d2d169e22c62ef4d4843b408b50f2924dc7dea635fae267bf0c13e2afd01c64866548fe2399ebb626a73d568f603dafbe3fce374c5c5937dcb22344bcb2b06a20451377f2ba945b63420e0091210c48b8c9b513f3c144ec6c1ca819efb51211d
  q := 0xcbb6b8f106b12a613521b3fed4a1af40f1beb7931c34b31105b6b9e5fe2c1cbe5795c67cf2f49b81856a7def71e4a58cccee95aefd1702292df5940f6b67087fa00fd13d122c0a96892cbdf3c46f9dca6b66b3fc025963374b2ed63f5f0b9a484d48c7bd784167bcbc057f67fb87cefab335cc400afdb631ff6f4e9103cec91b7245bb626f653a8736a1bcdb84896084d585755e1f9fe6948b0abb3aca04ae2e829008d1bb3833768f7c17f1ac17c5c92db03dce3ecc8c3b6f0726d70643af92ae32560d2366f79d8d4096052197d046890802d78a1df858b1ecef59705f425fac5578323d51c3fd3613e0fac6e204c3f7cec036f3fb9e5214e304a4761e55ef
  e := 65537
  phiMultiplier := 35828
  qInv := 0xc3a932b341a9b0313bd7263925abf72d73a96e7ae9ad1c0606a1f0210b2e80cb5293188aba053db53518e8d0807bcc4b623c77f358493a8b29aa22641727d28deb8e29064516f48fd2b035e54058135bda1d69be6bb9b764fe79cd55df0d9e3e9afd9ebad296a90d468996ae9a9835218498e248914840a865014bd2f44168e2a1ea99bfc70a73958ce449dd6e552121ce868aa28b806bd8c87831a668c0a4b99acdfe2c51b7d4cf345a3ae71ec1a67f74fdd099871f8129df067de0fa08d725bd994642c3c3c03399dfdf75edcc79ae8c520a67ee7c7e3d039d1c3e7f5a262798f1e0d8dcee0e2b0d9ba83c969468df5150c707ca460ed52c47305df1d2df93
  expected := 0x1952fdfc8fe7a667ed529235daf29827be7517181972cb0e8ba4a647e2de4405befb43730e3ba285e4d6a10b1f378af64757edc8174b23456954b13751fefbe984aeee43584dd247cc56bf098fa20505ffdb8b29554d4b8172762c69932e88f9e896daede71a54e5aeb1f27d3f43f7bea196f18368e4f141d58b5e3650975e7e2676cb404d6fa005110e59fd2780a745eca7c575b7a5581905d55742e72cd2d468f00847fca0d661e27ea1cadb445401f350cf0349dca743e2fb378e668787b70272be52009b8339fd81708b71d3b5490e8225bf26c430e5cf91512601a805a54cfe224ce18dd39de1094c1dca08f40d96defeceeefd41284cfd66b3c26c8c31838667937558bbca294f0d529935ad5bb981237d577fbd52d3e0e681eb42d529cd14e8fe344b4ba3a2e73c23243d9dea4900b524513bb184aabd8e0ac81306e7814da28a8a07e4907070d9088a048bd8c57133dc499c3672a694618412ec48a4437d03613f81e98f22936be78c4a65b58a729b40ae919e12fa0741793b50ae0cf4b02539629c69c1c43d25ae50f249494f0b6e7839b0aa317d094c05bf9476ce325eff217bd188a594441f07f2e3e6a75f20cf3c322233a323c04458d3a7146e3d1653b7c01684fb3d0c2071d75c746e9bb44e9d6706d13c22104d7dcfb81c7e1f01d9548030f094208d2ae82b64364ff50e8d151511effb0950bbb578e7d770
}

private def rsa352 : RsaVector := {
  p := 0x1a80c16c4d2b9684d93d1584b44cbe7f1146344efb60660457f1e6153e93acaf63e7d8fbc25cbd551
  q := 0x66654185
  e := 2147483647
  phiMultiplier := 1109719831
  qInv := 0x1a0215f28d36e6df5571e2443f8beb516d3d6a9b06c7c717bd875cf5d6927165dfc842b87cf8ed575
  expected := 0xa0d4b906e692b25c902af21d0c239003118054992db69d6265452803851e789d653b54a405590636a07bbaf4
}

private def expect (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def knownAnswer (label : String) (v : RsaVector) : IO Unit := do
  let key := v.key
  let fixed := octets key.n.size
  let input := fixed v.message
  let blind := fixed v.blind
  let expected := some (fixed v.expected)
  expect (label ++ " CRT known answer") (privateOp key input blind == expected)
  expect (label ++ " raw-d known answer")
    (privateOp { key with crt := none } input blind == expected)

private def emptyCRT : CRT := ⟨.empty, .empty, .empty, .empty, .empty⟩

/-- Callers of the extern can bypass every Lean-side shape check. -/
private def direct (key : Key) (input blind : ByteArray) :=
  let c := key.crt.getD emptyCRT
  Native.privateOp key.n key.e key.d c.p c.q c.dp c.dq c.qInv input blind

private def rejected (label : String) (key : Key) (input blind : ByteArray) : IO Unit := do
  expect (label ++ " (native)") (direct key input blind).isNone
  expect (label ++ " (wrapper)") (privateOp key input blind).isNone

private def inputCases : IO Unit := do
  let key := toy.key
  let fixed := octets key.n.size
  for k in [key, { key with crt := none }] do
    for m in [0, 1, toy.modulus - 1] do
      for r in [2, toy.blind, toy.modulus - 1] do
        expect s!"fixed RSA representative m={m}, r={r}"
          (privateOp k (fixed m) (fixed r) == some (fixed m))
    for r in [0, 1, toy.p, toy.q, 2 * toy.p, 2 * toy.q, toy.modulus, toy.modulus + 1] do
      -- Zero has the correct public image under every candidate inverse.
      -- Acceptance here would show that the inverse check could be bypassed.
      rejected s!"out-of-range or noninvertible r={r}" k (fixed 0) (fixed r)
    for m in [toy.modulus, toy.modulus + 1] do
      rejected s!"out-of-range representative m={m}" k (fixed m) (fixed 2)

private def invertibilityCases : IO Unit := do
  -- Every possible in-range blind for 55, including even units and multiples
  -- of either prime. 3*27 = 1 (mod 40), and pow(7, 27, 55) = 28.
  let key : Key := { n := unsigned 55, e := unsigned 3, d := unsigned 27 }
  for r in [2:55] do
    let want := if r % 5 == 0 || r % 11 == 0 then none else some (unsigned 28)
    expect s!"invertibility modulo 55, r={r}" (privateOp key (unsigned 7) (unsigned r) == want)

private def shapeCases : IO Unit := do
  let key := toy.key
  let fixed := octets key.n.size
  let c := toy.crt
  let zeroPad (a : ByteArray) := (ByteArray.empty.push 0) ++ a
  let badKey (label : String) (k : Key) := rejected label k (octets k.n.size 0) (octets k.n.size 2)
  for (label, k) in [
      ("empty n", { key with n := .empty }), ("zero n", { key with n := unsigned 0 }),
      ("n = 1", { key with n := unsigned 1 }), ("padded n", { key with n := zeroPad key.n }),
      ("even n", { key with n := unsigned (toy.modulus - 1), crt := none }),
      ("empty e", { key with e := .empty }), ("e = 1", { key with e := unsigned 1 }),
      ("even e", { key with e := unsigned 4 }), ("padded e", { key with e := zeroPad key.e }),
      ("32-bit e", { key with e := unsigned (2^31 + 1) }),
      ("e exceeds four bytes", { key with e := unsigned (2^32 + 1) }),
      ("empty d", { key with d := .empty }), ("zero d", { key with d := unsigned 0 }),
      ("padded d within modulus width", { key with d := zeroPad (unsigned 1) }),
      ("d = n", { key with d := key.n }), ("d > n", { key with d := unsigned (toy.modulus + 2) }),
      ("oversize d", { key with d := unsigned (2^16 + 1) })] do
    badKey label k
  for (label, bad) in [
      ("missing p", { c with p := .empty }), ("missing q", { c with q := .empty }),
      ("missing dp", { c with dp := .empty }), ("missing dq", { c with dq := .empty }),
      ("missing qInv", { c with qInv := .empty }),
      ("padded p", { c with p := zeroPad c.p }), ("padded q", { c with q := zeroPad c.q }),
      ("padded dp", { c with dp := zeroPad c.dp }), ("padded dq", { c with dq := zeroPad c.dq }),
      ("padded qInv", { c with qInv := zeroPad c.qInv }),
      ("qInv exceeds modulus width", { c with qInv := unsigned (2^16 + toy.qInv) }),
      ("p = 1", { c with p := unsigned 1 }), ("q = 1", { c with q := unsigned 1 }),
      ("even p", { c with p := unsigned (toy.p + 1) }), ("even q", { c with q := unsigned (toy.q + 1) }),
      ("p = n", { c with p := key.n }), ("q = n", { c with q := key.n }),
      ("dp = p", { c with dp := c.p }), ("dq = q", { c with dq := c.q }),
      ("qInv = p", { c with qInv := c.p }), ("wrong product", { c with p := unsigned (toy.p + 2) })] do
    badKey label { key with crt := some bad }
  for (label, value) in [("short", octets (key.n.size - 1) 2), ("long", octets (key.n.size + 1) 2)] do
    rejected (label ++ " input") key value (fixed 2)
    rejected (label ++ " blind") key (fixed 0) value
  -- The native sentinel represents only an absent CRT. A present but empty
  -- CRT must fail even when the stored private exponent would succeed.
  let input := fixed toy.message
  let blind := fixed toy.blind
  let raw := { key with crt := none }
  expect "absent CRT selects raw-d" (privateOp raw input blind == some (fixed toy.expected))
  expect "empty CRT must not select raw-d"
    (privateOp { key with crt := some emptyCRT } input blind).isNone

private def faultCases : IO Unit := do
  let v := rsa1024
  let key := v.key
  let c := v.crt
  let fixed := octets key.n.size
  let input := fixed v.message
  let blind := fixed v.blind
  for k in [key, { key with crt := none }] do
    for nonunit in [v.p, v.q, 2 * v.p] do
      rejected "multi-limb noninvertible blind" k (fixed 0) (fixed nonunit)
  expect "CRT ignores a validly encoded but unrelated d"
    (privateOp { key with d := unsigned 1 } input blind == some (fixed v.expected))
  rejected "faulty raw d" { key with d := unsigned 1, crt := none } input blind
  for (label, bad) in [
      ("faulty dp", { c with dp := unsigned (v.exponent % (v.p - 1) + 1) }),
      ("faulty dq", { c with dq := unsigned (v.exponent % (v.q - 1) + 1) }),
      ("faulty qInv", { c with qInv := unsigned (v.qInv + 1) })] do
    rejected label { key with crt := some bad } input blind

  -- The real product exceeds 64 bits, but its low 64 bits equal the encoded n.
  let p := 2^40 + 1
  let q := 2^40 + 3
  let n := unsigned (p * q % 2^64)
  let one := unsigned 1
  let overflow : Key :=
    { n, e := unsigned 3, d := one, crt := some ⟨unsigned p, unsigned q, one, one, one⟩ }
  rejected "p*q differs from n in upper limbs" overflow (octets n.size 0) (octets n.size 2)

  -- A malformed component can fit n's width yet exceed its factor's limb count.
  for v in [rsa352, rsa352.swapped] do
    let key := v.key
    let c := v.crt
    let bad := if v.p < v.q then
        [ { c with dp := unsigned (2^64 + v.exponent % (v.p - 1)) },
          { c with qInv := unsigned (2^64 + v.qInv) } ]
      else [ { c with dq := unsigned (2^64 + v.exponent % (v.q - 1)) } ]
    for broken in bad do
      rejected "component above factor width with valid low limb" { key with crt := some broken }
        (octets key.n.size 0) (octets key.n.size 2)

private def boundaryCases : IO Unit := do
  -- GMP generated these primes just above powers of two. OpenSSL checked
  -- primality, and Python checked pow(42**3, d, n) == 42 for both moduli.
  let p := 2^4095 + 579
  -- q differs from a power-of-two multiple of p by 6265 or −290675.
  -- Python's pow(q, -1, p) gives the two CRT coefficients in compact form.
  for (q, width, qInv) in [(2^4096 + 7423, 1024, (6147 * p + 1) / 6265),
      (2^4104 + 5773, 1025, (168258 * p - 1) / 290675)] do
    let n := p * q
    let d := (2 * (p - 1) * (q - 1) + 1) / 3
    let key : Key := { n := unsigned n, e := unsigned 3, d := unsigned d }
    expect s!"{width}-byte fixture width" (key.n.size == width)
    let c : CRT := ⟨unsigned p, unsigned q, unsigned (d % (p - 1)), unsigned (d % (q - 1)), unsigned qInv⟩
    for k in [key, { key with crt := some c }] do
      expect s!"{width}-byte known answer (CRT={k.crt.isSome})"
        (privateOp k (octets width (42^3)) (octets width (n - 2)) == some (octets width 42))
  let oversized : Key := { n := unsigned (2^(8 * maxBytes) + 1), e := unsigned 3, d := unsigned 1 }
  rejected "1026-byte modulus" oversized (octets oversized.n.size 0) (octets oversized.n.size 2)

private def time2048 : IO Unit := do
  let key := rsa2048.key
  let fixed := octets key.n.size
  let input := fixed rsa2048.message
  let expected := some (fixed rsa2048.expected)
  let blinds := (List.range 8).map fun i => fixed (rsa2048.blind + i)
  let start ← IO.monoNanosNow
  for blind in blinds do
    expect "2048-bit timed CRT operation" (privateOp key input blind == expected)
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"2048-bit CRT mean over {blinds.length} calls: {elapsed / (1000 * blinds.length)} µs"

def main : IO Unit := do
  knownAnswer "1024 bits, 513/511-bit factors, e=3" rsa1024
  knownAnswer "1024 bits, 511/513-bit factors, e=3" rsa1024.swapped
  knownAnswer "2048 bits, e=65537" rsa2048
  knownAnswer "3072 bits, e=65537" rsa3072
  knownAnswer "4096 bits, e=65537" rsa4096
  knownAnswer "321/31-bit factors, e=2^31-1" rsa352
  knownAnswer "31/321-bit factors, e=2^31-1" rsa352.swapped
  inputCases
  invertibilityCases
  shapeCases
  faultCases
  boundaryCases
  time2048
