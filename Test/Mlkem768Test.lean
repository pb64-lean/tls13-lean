import HaclStar.Hex
import HaclStar.MLKEM768

/-!
NIST ACVP-Server v1.1.0.44, ML-KEM-768 cases from `internalProjection.json`.
The large expected outputs are compared by SHA-256 over the decoded ACVP bytes.
The test uses the published seeds, public key, ciphertext and shared secrets.

https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files
-/

open HaclStar HaclStar.MLKEM768

private def check (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private def need (result : Option α) (label : String) : IO α :=
  match result with
  | some value => pure value
  | none => throw (IO.userError label)

private def flipBit (bytes : ByteArray) (index : Nat) : ByteArray :=
  bytes.set! index (bytes[index]! ^^^ 1)

-- ML-KEM-keyGen-FIPS203, tgId 2. Each row holds d || z, SHA-256(ek), SHA-256(dk).
private def keygenVectors : List (Nat × String × String × String) := [
  (26, "662f991d44c84d2580dd89393968ec2ddd33b905195c3596ec5293cd714f78cb" ++
    "c843f5583d31b7593c28859da3a127764d124352b6a7cc5b87d74ffc22894e05",
    "1d36fae0368a910719b0a7f18524d0c4d4bad9f531a6b83d1b61ad2c37e1b165",
    "c9080ab64d442e821563837d4212f611ee0f7cdeca271e7f9623a4c7dd2c5a6a"),
  (27, "114f6e375c8201cc037e3ce2d216cf42f6a7735c4658375fe5ac3c697d487073" ++
    "2c8bf6441a8488118b48fe0c8ec4bd4cd0d10f69642d41089488bbe5948d1402",
    "eed5e021198e42d9377bdea151e5058aa6bde31175434d011405f915e6d2015e",
    "cb323f4adfbd38964ad902f6870a79994015a1ef9eeb06c590b138a48ceaa530")
]

private def checkKeygenAndRoundtrips : IO Unit := do
  let coinSets : Array ByteArray := #[
    ⟨Array.replicate 32 0⟩, ⟨Array.replicate 32 255⟩, ⟨(Array.range 32).map Nat.toUInt8⟩]
  for (tcId, seedHex, ekHash, dkHash) in keygenVectors do
    let seed := Hex.decode! seedHex
    let pair ← need (keygen seed) s!"ACVP keyGen {tcId} rejected seed"
    check (sha256 pair.publicKey == Hex.decode! ekHash) s!"ACVP keyGen {tcId} ek mismatch"
    check (sha256 pair.privateKey == Hex.decode! dkHash) s!"ACVP keyGen {tcId} dk mismatch"
    check (Native.keygen seed == some pair) s!"ACVP keyGen {tcId} native result differs"
    for coins in coinSets do
      let output ← need (encapsulate pair.publicKey coins) s!"encapsulation failed for {tcId}"
      check (Native.encapsulate pair.publicKey coins == some output) "encapsulation changed on replay"
      check (decapsulate pair.privateKey output.ciphertext == some output.sharedSecret)
        s!"roundtrip failed for {tcId} and coins {Hex.encode coins}"

-- ML-KEM-encapDecap-FIPS203, tgId 2, tcId 26.
private def checkEncapsulationKAT : IO Unit := do
  let publicKey := Hex.decode! ("018a1fc1e2bd2c86099ca1558111661dfc88832419cbeb09e5353c0d210fe7b8460807938f694247" ++
    "b9ab59f3024108848586ad27e376fc4abca36a300463015b470e819abd6da451a00ca1a4ca85fdab" ++
    "1c348b0640c03f64225e475957e515c2091c4c7b7c0307662a734cc9c39a6dbf3085a7a671cbc45e" ++
    "4124560d4b9acef99bcbf4364fb59ef725bf7e68c41cc52ddf788ab70c08bcb8723442484bdb4ead" ++
    "3863a3ccc385c83d466aac1920a825c1208384059fac353516cd259cba5bb13f8052ca89c4c8cf03" ++
    "2906442d623c3fad02112a176576dc0af3c2b0f52cb33d69178d09ceba52a641c87b21338c66f1b0" ++
    "f8c7a39ce46a4c33047f0a5d0f34b3857461dc073e3b4c8e73e453c8e09f9c2b283d349e304c8d1f" ++
    "4a73b45026b8477e217a0ba28669410b913928ccdb03aefd0c8b4ae5c8c4165e1802c334d68f53f5" ++
    "bfd86aa1ef432e83b8ab34157a27e78237c81ba70c8ed21827fe2849c5271f443218b112b4fec660" ++
    "95b74a64cba9a9c07713fcc646025787182d03589e209a5eb671833bea59f6493fa4643393e34579" ++
    "e88aed44c5bb77c9fd6b8f4e214227f825f8e22135530d94c19ec309509da094f9b3a92721176171" ++
    "32d0f16c7d78bb56145b3bd26be33ac68379a4ef81bf348bc6f4f9178c4a85411b5cebcc02de10c0" ++
    "db133b2b64c96154b4ce48bb77acb130f3005f90810e4a8c02ca81a9178a19d81cd3a120920088b1" ++
    "8322962980a0c3767d49a5b29313e8c65875675774f5b34c2a2a03ac2ab11595eae43e1d2c3d5fc7" ++
    "53da454cfbca3601aba7a130cff84a6ea82526fda8c2e267a39e054ce43167e3b7a90b6088646c78" ++
    "6e0a3c0d4a4e0d24279ca857f0539ede0a2536acbd1fe25db105a174babb2f5b462ef05b4b61818d" ++
    "b60d261a95737b0659c376d2589f787a1f5187cea0d44578192829ac8cb9089dd5d95e03388e8660" ++
    "0294869a88b8583c49c3013a7a9012997aa31441409a64c611541c3e70b55d28fa83dd4b6d02ab33" ++
    "14724fb2b60b38f5cdb6f647ec067c80697b8bf1b7f0ab8753919d90b24966497d2e46b6952966cf" ++
    "bca43296ba4ed21514f991aef705a39a02efe86d1dc547622c48176716565036ff54923758218ec0" ++
    "872fa0643382a3fe5392cb326b47bcc13d5a16956c93330b44f4345314b5c80adc00e3427ba3a62b" ++
    "39e5579781591f71925c7bbe246a0aae119b1865751feb27d280bd316013002496b9f7929869b308" ++
    "f76cc5590a96f54bb0dac28a323831a251b2e65da3415272e91bb03453b71275beec997318b08c32" ++
    "7248208a9d7ba3d8e94d5f31c1f4f0476dc48ad5473fb6662243d71c9939926d6783f774bd723718" ++
    "8b0b585b4315fa209b2e78980ff8586372cb926a0ed97a018ad1c3e0820abbb05d97e6cf7f42b160" ++
    "d874e27037163a629d2b1e84851cee2793720113faf8b79fa3abf232448b71cba6e931120bceaa13" ++
    "63fb678985a20802bc6fb5a2c846ba1c404cbe0a1b9da6c482b00a288df11d47c906aec63281b170" ++
    "e775bc7555a50f49c8cae3698bb372a447242ac22a836cc4519b7b53ba1ec02b583a4320f39a4ee2" ++
    "ac80da994e989c8c88891c22c720c2e700d8a43d859a1c302b58ba31a8c0e0abcbbbb57626cb6aea" ++
    "0f9898c3d99d7754bdaea7c07b21f23b899db09539e4a021")
  let coins := Hex.decode! "e6fdbf2bfa64beeac0fc8b546bdf79004a222e0aa372258f1f403246603258de"
  let output ← need (encapsulate publicKey coins) "ACVP encapsulation 26 rejected input"
  check (sha256 output.ciphertext == Hex.decode! "bae62bf4f1e6fbdab0942c3fba15d785e21b7eec37d82ed4bfce24baddc91a70")
    "ACVP encapsulation 26 ciphertext mismatch"
  check (output.sharedSecret == Hex.decode! "35ef26ba6059871449db4367b76aac203869e75362f6e6af7864af6e0de22c88")
    "ACVP encapsulation 26 shared secret mismatch"

-- ML-KEM-encapDecap-FIPS203-tr1, seed format, tgId 3, tcId 43 (valid ciphertext).
private def checkDecapsulationKAT : IO Unit := do
  let seed := Hex.decode! ("316d4dee91580da66a1dc1214babe40a881346b47b5f5848fc4c9c561b925762" ++
    "5737a83a0681bedf34dcb32cd0255fc7d524198a9695bbd9a75370503841821e")
  let ciphertext := Hex.decode! ("4a2b5e8fce1654dfd09ea46502bf1b17c8353cac216818c1f27bcaf0f4acdece154b49a08036abfb" ++
    "5c375b0bf3bb61aa00a95b37b131ffe6d5f77229fa8b481b0fbe05e27056b1e497f8b4add7a8a4ff" ++
    "1e7e9be310e0e32e7d46be3d9cb11ba0dd8c123ef8c1f5c7b05f8738f34ec76c6d558ae650c88fa0" ++
    "b4b94b91d045b893a60ee0352cef168a80da2e3771dd92837100690f955896130e82a274fb6141f7" ++
    "19495df2b0d8466e2daac68a8faf0f3dab1f9564f376cee77f50adcf355a82c1b31e5c237f7bd2af" ++
    "748b9059ee8fef688dd66eb969e4dfe8d231eed6fce6910cd1e56f8dd91be919b5ee16b54558160a" ++
    "e99e9b9cebab9f44b213d715773abab10cbf855c733d2288ca49e43cd93935e3dd5d34d8dcfc4b44" ++
    "87170ee95a692b6fb172b114856614503e4ea519a1dd675d68ddb888538c31649e0dff3d55081512" ++
    "dc43b1189d62d35f57bc2ab6d31a670a982c8b9850ba4d3c21121ffbd0fc4cfc2ec94f87eb53cf4c" ++
    "7f6bcf64590f1867875d9494b38ae680c2a59e696a175525b6c0759b724e5066938af45a5ab343b6" ++
    "10750ac08b71c7f2e1fc50f1c9d53c7c7ebdd66205969acb5857151fb87b231df243a35ee83252b8" ++
    "765a747d873d0ed8715d95341389ecb0b8f865670d5c1db81f9fa1d78df79c496db597951a94775d" ++
    "832872f54a9d0c1a330c09aa7b4d84155de6c4e595b040ea833259debcb543770067865cb8317380" ++
    "e6c7e47a91c1831deb2d455e341adf87921c011e53476e2f4fcb059126fd0b7974227c6afc0ba84e" ++
    "38ddbd19b87c720e7faf4ccb6b910907b372a7ef826359358273c0d47acfd66b3a4c6d2487090ee7" ++
    "f51f846ca963b3c71d6df67d665d2811063be9d071fe82fd3c6bf60f1fdb7570398786c560585f5b" ++
    "f459183da7348b317b94f2c8c63c4e96b5cbb6f9dd845b63dde530eb46f0a54daa7345802a425d31" ++
    "f80f3779f49150267a14bf909dfd706bf2c6025b4f7cfe014adcd26a750754c4ac1da87351b6f03c" ++
    "7f6a37e6f29dbe15f96d92506c49eee6a556dd1e0a10e430707e79e5cffed118491e81fde3de8509" ++
    "47c9a45c336dfb8a105775a6a4bdfe9a6b12aa03272616c826e2b678714db8f6f971b9a7dca7c2c2" ++
    "6f3b9e25be92ec7b7d2f04107f8a736c29d65ddc6f757cbd037eb4cb61157709b334932346231a87" ++
    "284c2428a4e54a7c661d90939911d1d1b70d1d8769ade1a867db54144883cda962d4dec398f9a724" ++
    "f8a59a2587fb1c31c84e3240a7929402660605247129907a2edc3b33552ad2b7823b7ed6420bd2e6" ++
    "d3f54cfba04b8b7842811cd04d1fb699a94663c1032e779df7c33871256fbc2bf0a857f017aac797" ++
    "4b12f53ecdd8a6da19023ef62e4376470981d76d976123fd29fb1bc1f0cc6a0ddaa7005217d21831" ++
    "04875217cb6fa9c9511a875bdea64c7af3905fbcb8e20b0fec350367ae9464f38d1958134da722cf" ++
    "23e52233860b2c2ab745b34f345002bdc4968520cef7a25416afdc27acf82de42d95d499c0804782" ++
    "70854f5fc87749ea")
  let secret := Hex.decode! "49c219d107f409c3e92433b8bebe7efd5223436a07d9107975b9aff4d5bacbdd"
  let pair ← need (keygen seed) "ACVP decapsulation 43 rejected seed"
  check (decapsulate pair.privateKey ciphertext == some secret) "ACVP decapsulation 43 mismatch"
  -- FIPS 203 Algorithm 18 uses J(z || c) on rejection. Compute these answers
  -- independently as hashlib.shake_256(bytes.fromhex(z) + flipped_ct).digest(32).
  for (index, hash) in [
    (0, "c61042fda3a4c2e6e2adcde65192687736a979d39c284d7da417ab29ed9a722e"),
    (1087, "309d1e3cc0617838349c7e76fde5208f9e412153a2c7c64e4260d8e9d78be94d")] do
    let damaged := flipBit ciphertext index
    let rejected ← need (decapsulate pair.privateKey damaged) "bit-flipped ciphertext returned none"
    check (rejected.size == 32 && rejected != secret && rejected == Hex.decode! hash)
      s!"wrong SHAKE256 implicit rejection secret at offset {index}"
    check (Native.decapsulate pair.privateKey damaged == some rejected)
      "implicit rejection changed on replay"

-- Replace one packed 12-bit coefficient, preserving its neighbor.
private def setCoefficient (key : ByteArray) (index value : Nat) : ByteArray :=
  let offset := 3 * (index / 2)
  let middle := key[offset + 1]!
  if index % 2 == 0 then
    (key.set! offset value.toUInt8).set! (offset + 1)
      ((middle &&& 0xf0) ||| (value / 256).toUInt8)
  else
    (key.set! (offset + 1) ((middle &&& 0x0f) ||| (value * 16).toUInt8)).set!
      (offset + 2) (value / 16).toUInt8

private def invalidLengths (bytes : ByteArray) : List ByteArray :=
  [ByteArray.empty, bytes.extract 0 (bytes.size - 1), bytes.push 0]

private def checkMalformedInputs : IO Unit := do
  let seed : ByteArray := ⟨(Array.range 64).map Nat.toUInt8⟩
  let coins := seed.extract 0 32
  let pair ← need (keygen seed) "malformed input setup failed to generate key"
  let output ← need (encapsulate pair.publicKey coins) "malformed input setup failed to encapsulate"
  let ct := output.ciphertext
  for bad in invalidLengths seed do
    check ((keygen bad).isNone && (Native.keygen bad).isNone) s!"accepted {bad.size}-byte seed"
  for bad in invalidLengths pair.publicKey do
    check (!validPublicKey bad && (encapsulate bad coins).isNone && (Native.encapsulate bad coins).isNone)
      s!"accepted {bad.size}-byte public key"
  for bad in invalidLengths coins do
    check ((encapsulate pair.publicKey bad).isNone && (Native.encapsulate pair.publicKey bad).isNone)
      s!"accepted {bad.size}-byte coins"
  for bad in invalidLengths pair.privateKey do
    check ((decapsulate bad ct).isNone && (Native.decapsulate bad ct).isNone)
      s!"accepted {bad.size}-byte private key"
  for bad in invalidLengths ct do
    check ((decapsulate pair.privateKey bad).isNone && (Native.decapsulate pair.privateKey bad).isNone)
      s!"accepted {bad.size}-byte ciphertext"

  -- Exercise both nibble positions at the boundaries of each of the three polynomials.
  for index in [0, 1, 254, 255, 256, 257, 510, 511, 512, 513, 766, 767] do
    let largestValid := setCoefficient pair.publicKey index 3328
    check (validPublicKey largestValid && (Native.encapsulate largestValid coins).isSome)
      s!"canonical coefficient 3328 rejected at {index}"
    for value in [3329, 4095] do
      let invalid := setCoefficient pair.publicKey index value
      check (!validPublicKey invalid && (encapsulate invalid coins).isNone &&
        (Native.encapsulate invalid coins).isNone) s!"coefficient {value} accepted at {index}"

  -- dk = dkPKE || ek || H(ek) || z. Corrupt the stored hash at each end.
  for offset in [2336, 2367] do
    let bad := flipBit pair.privateKey offset
    check ((decapsulate bad ct).isNone && (Native.decapsulate bad ct).isNone)
      s!"accepted corrupt H(ek) at offset {offset}"

def main : IO Unit := do
  checkKeygenAndRoundtrips
  checkEncapsulationKAT
  checkDecapsulationKAT
  checkMalformedInputs
  IO.println "ML-KEM-768 ACVP vectors, roundtrips, implicit rejection and input checks passed"
