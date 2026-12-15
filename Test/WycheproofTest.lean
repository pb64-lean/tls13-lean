import HaclStar.ConstantTime
import HaclStar.Curve25519
import HaclStar.ECDH
import HaclStar.Hex
import HaclStar.Hkdf
import HaclStar.MLKEM768
import HaclStar.Pbkdf2
import TLS13.X509.Chain
import TLS13.X509.Hostname
import Tls.CipherSuite
import Tls.Signing

/-!
Self-contained negative vectors inspired by Project Wycheproof's attack classes.
All keys are disposable public test values. Malformed encodings are built here
so the tests can isolate individual checks and keep valid controls alongside
them. No external corpus, entropy, wall clock or test files are required.
-/

open Tls TLS13.X509 HaclStar.ECDSA

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

@[nospecialize] private def result (x : Except String α) : IO α :=
  match x with
  | .ok value => pure value
  | .error error => throw (IO.userError error)

private def need (label : String) (x : Option α) : IO α :=
  match x with
  | some value => pure value
  | none => throw (IO.userError label)

private def hex := HaclStar.Hex.decode!

private def bytes (size : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate size value⟩

private def flipBit (input : ByteArray) (index : Nat) (mask : UInt8 := 1) : ByteArray :=
  input.set! index (input[index]! ^^^ mask)

private def shorten (input : ByteArray) := input.extract 0 (input.size - 1)

-- Test DER writer for short tags and lengths below 65536.
private def tlv (tag : UInt8) (body : ByteArray) : ByteArray :=
  let n := body.size
  let header := if n < 128 then #[tag, n.toUInt8]
    else if n < 256 then #[tag, 0x81, n.toUInt8]
    else #[tag, 0x82, (n / 256).toUInt8, n.toUInt8]
  ByteArray.mk header ++ body

private def seqDER := tlv 0x30

private def curves : List Curve := [.p256, .p384, .p521]

private def pointKey (curve : Curve) (point : ByteArray) : PublicKey :=
  match curve with
  | .p224 => .p224 point
  | .p256 => .p256 point
  | .p384 => .p384 point
  | .p521 => .p521 point

private def one (curve : Curve) := (bytes (curve.scalarBytes - 1) 0).push 1

private def ecdsaCases : IO Unit := do
  let message := "ECDSA DER".toUTF8
  for curve in curves do
    let point ← need curve.name (publicKey curve (one curve))
    let verify := Signature.verify (.ecdsa curve.signingHash) (pointKey curve point) message
    let signature ← result (Signing.signECDSA curve (one curve) message {})
    check s!"{curve.name} valid signature" (verify signature)
    let body := (← result (DER.decode signature)).contents
    let fields ← result (DER.decodeAll body)
    let r ← need "missing r" fields[0]?
    let s ← need "missing s" fields[1]?
    let reject := fun (label : String) (input : ByteArray) => do
      check s!"{curve.name} parsed {label}" (!(Signature.parseECDSASignature curve input).isOk)
      check s!"{curve.name} verified {label}" (!verify input)
    -- P-521 already requires the long length form, so add a leading zero.
    let header := if body.size < 128 then hex "3081" else hex "308200"
    reject "non-minimal length" (header.push body.size.toUInt8 ++ body)
    reject "indefinite length" (hex "3080" ++ body ++ hex "0000")
    reject "truncated SEQUENCE" (shorten signature)
    reject "trailing byte" (signature.push 0)
    reject "third INTEGER" (seqDER (body ++ hex "020101"))
    let n ← result (RSA.i2osp curve.order curve.scalarBytes)
    -- Scalar n must be encoded as a positive INTEGER to reach the range guard.
    let n := if n[0]! ≥ 128 then hex "00" ++ n else n
    for (name, field, wrap) in [
        ("r", r, fun x => seqDER (x ++ s.encoded)),
        ("s", s, fun x => seqDER (r.encoded ++ x))] do
      reject (name ++ " constructed INTEGER") (wrap (tlv 0x22 field.contents))
      reject (name ++ " redundant zero") (wrap (tlv 2 (hex "00" ++ field.contents)))
      reject (name ++ " zero") (wrap (hex "020100"))
      reject (name ++ " equal to n") (wrap (tlv 2 n))
      check s!"{curve.name} {name} requires positive sign padding"
        (Signature.parseECDSASignature curve (wrap (hex "02020080"))).isOk
      reject (name ++ " missing sign padding") (wrap (hex "020180"))
      for mask in [(1 : UInt8), 0x80] do
        let changed := wrap (flipBit field.encoded (field.encoded.size - 1) mask)
        check s!"{curve.name} flipped bit in {name}" (!verify changed)
    for other in curves do
      if curve != other then
        let wrong ← need other.name (publicKey other (one other))
        check s!"{curve.name} verified under {other.name}"
          (!Signature.verify (.ecdsa curve.signingHash) (pointKey other wrong) message signature)

/-- Compact, deliberately insecure test keys. All three primes are 2 mod 3,
so d = (2φ + 1)/3 inverts e = 3. Both keys use 256-byte representatives.
The second is only 2047 bits, isolating the bit-length policy. -/
private def testRSA (weak : Bool) : RSAPublicKey × Nat :=
  let p := 2^1024 - 179
  let q := if weak then 2^1023 - 777 else 2^1023 + 2^1019 - 479
  ({modulus := p * q, exponent := 3}, (2 * (p - 1) * (q - 1) + 1) / 3)

/-- Sign each mutated EMSA block with public test arithmetic, so that the
actual verifier recovers the intended malformed padding after RSAVP1. -/
private def signBlock (key : RSAPublicKey) (d : Nat) (block : ByteArray) : IO ByteArray := do
  let m := RSA.os2ip block
  check "RSA test block out of range" (m < key.modulus && block.size == 256)
  let s := RSA.modPow m d key.modulus
  check "RSA test signature recovered the wrong block" (RSA.modPow s key.exponent key.modulus == m)
  result (RSA.i2osp s 256)

private def pkcsCases (key : RSAPublicKey) (d : Nat) (digest : ByteArray) : IO Unit := do
  let info := hex "3031300d060960864801650304020105000420" ++ digest
  let padded := fun (content : ByteArray) =>
    hex "0001" ++ bytes (253 - content.size) 0xff ++ hex "00" ++ content
  let valid := padded info
  let sig ← signBlock key d valid
  check "PKCS#1 valid control" (RSA.verifyDigest key .pkcs1v15Sha256 digest sig &&
    RSA.verifyPeerPKCS1 key .sha256 digest sig)
  let shortPS := fun n => hex "0001" ++ bytes n 0xff ++ hex "00" ++ info
  check "PKCS#1 minimum eight FF bytes" (RSA.emsaPKCS1v15 .sha256 digest (shortPS 8) &&
    !RSA.emsaPKCS1v15 .sha256 digest (shortPS 7))
  for (label, bad) in [
      ("nonzero first byte", valid.set! 0 1),
      ("missing leading zero", (valid.extract 1 valid.size).push 0),
      ("seven FF bytes", shortPS 7 ++ bytes (256 - (shortPS 7).size) 0),
      ("early zero in PS", valid.set! 9 0),
      ("wrong DigestInfo OID", padded (info.set! 14 2)),
      ("wrong NULL tag", padded (info.set! 15 4)),
      ("omitted NULL", padded (hex "302f300b06096086480165030402010420" ++ digest)),
      ("bad DigestInfo length", padded (flipBit info 1)),
      ("trailing garbage", padded (info ++ hex "deadbeef"))] do
    let badSig ← signBlock key d bad
    check s!"PKCS#1 accepted {label}" (!RSA.verifyDigest key .pkcs1v15Sha256 digest badSig &&
      !RSA.verifyPeerPKCS1 key .sha256 digest badSig)

-- Construct a genuine 2047-bit EMSA-PSS message with an off-policy salt.
-- The production encoder rejects this before applying MGF1.
private def shortSaltPSS (digest : ByteArray) : IO ByteArray := do
  let salt := bytes 31 3
  let h := HaclStar.sha256 (bytes 8 0 ++ digest ++ salt)
  let db := (bytes (256 - h.size - salt.size - 2) 0).push 1 ++ salt
  let mask ← result (RSA.mgf1 .sha256 h db.size)
  let mut masked := ByteArray.empty
  for i in [:db.size] do
    masked := masked.push (db[i]! ^^^ mask[i]!)
  return (masked.set! 0 (masked[0]! &&& 0x7f) ++ h).push 0xbc

private def rsaCases : IO Unit := do
  let (key, d) := testRSA false
  let digest := HaclStar.sha256 "Wycheproof".toUTF8
  pkcsCases key d digest
  let salt := bytes 32 3
  let encoded ← result (RSA.encodePSS .sha256 digest salt 2047)
  let signature ← signBlock key d encoded
  let verify := RSA.verifyDigest key (.pssSha256 32) digest
  let peer := fun sig => RSA.verifyPeerPSS key .sha256 digest sig
  check "PSS valid control" (verify signature && peer signature)
  check "PSS wrong salt length" (!RSA.verifyDigest key (.pssSha256 31) digest signature &&
    !(RSA.encodePSS .sha256 digest (shorten salt) 2047).isOk)
  let reject := fun label sig =>
    check s!"PSS accepted {label}" (!verify sig && !peer sig)
  let shortSalt ← shortSaltPSS digest
  let shortSaltSig ← signBlock key d shortSalt
  check "PSS 31-byte salt control" (RSA.emsaPSS .sha256 digest shortSalt 2047 31 &&
    !RSA.emsaPSS .sha256 digest shortSalt 2047 32 &&
    RSA.verifyDigest key (.pssSha256 31) digest shortSaltSig)
  reject "31-byte salt under TLS policy" shortSaltSig
  -- XOR in maskedDB flips just the corresponding bit in DB. The delimiter
  -- precedes the 32-byte salt, 32-byte hash and trailer.
  let delimiter := encoded.size - 32 - 32 - 2
  for (label, bad) in [
      ("bad trailer", encoded.set! 255 0xbd),
      ("nonzero unused high bit", flipBit encoded 0 0x80),
      ("nonzero PS", flipBit encoded (delimiter - 1)),
      ("bad delimiter", flipBit encoded delimiter)] do
    reject label (← signBlock key d bad)
  reject "equal to n" (← result (RSA.i2osp key.modulus 256))
  -- This particular valid signature plus n still fits 256 octets and
  -- would verify if the verifier reduced representatives modulo n.
  reject "s + n" (← result (RSA.i2osp (RSA.os2ip signature + key.modulus) 256))
  reject "short signature" (shorten signature)
  reject "overlong signature" (hex "00" ++ signature)
  let (weak, weakD) := testRSA true
  let weakSig ← signBlock weak weakD (← result (RSA.encodePSS .sha256 digest salt 2046))
  check "PSS 2047-bit key policy" (weak.modulus.log2 + 1 == 2047 &&
    RSA.verifyPeerPSS weak .sha256 digest weakSig (allowWeakRSA := true) &&
    !RSA.verifyPeerPSS weak .sha256 digest weakSig &&
    !RSA.verifyDigest weak (.pssSha256 32) digest weakSig)
  let weakPKCS ← signBlock weak weakD (← result (RSA.encodePKCS1v15 .sha256 digest 256))
  check "PKCS#1 2047-bit key policy"
    (RSA.verifyPeerPKCS1 weak .sha256 digest weakPKCS (allowWeakRSA := true) &&
    !RSA.verifyPeerPKCS1 weak .sha256 digest weakPKCS &&
    !RSA.verifyDigest weak .pkcs1v15Sha256 digest weakPKCS)

private def aeadCases : IO Unit := do
  for suite in CipherSuite.all do
    let label := reprStr suite
    let key := bytes suite.keyLength 0x31
    let nonce := bytes 12 0x42
    let aad := hex "1703030021"
    let plaintext := bytes 17 0xa5
    let encrypt := suite.encrypt key nonce
    let decrypt := suite.decrypt key nonce
    let sealed := encrypt aad plaintext
    check s!"{label} valid control" (sealed.size == plaintext.size + 16 &&
      decrypt aad sealed == some plaintext)
    for index in [:sealed.size] do
      for bit in [:8] do
        check s!"{label} authenticated modified ciphertext/tag byte {index} bit {bit}"
          (decrypt aad (flipBit sealed index (1 <<< bit.toUInt8))).isNone
    for index in [:aad.size] do
      check s!"{label} modified AAD byte {index}" (decrypt (flipBit aad index) sealed).isNone
    for n in [:16] do
      check s!"{label} truncated tag at {n}" (decrypt aad (sealed.extract 0 n)).isNone
    for n in [0, 11, 13, 16] do
      let bad := bytes n 0x42
      check s!"{label} nonce length {n}" ((suite.encrypt key bad aad plaintext).isEmpty &&
        (suite.decrypt key bad aad sealed).isNone)
    for n in [0, 15, 16, 17, 24, 31, 32, 33] do
      if n != suite.keyLength then
        let bad := bytes n 0x31
        check s!"{label} key length {n}" ((suite.encrypt bad nonce aad plaintext).isEmpty &&
          (suite.decrypt bad nonce aad sealed).isNone)
    let empty := encrypt .empty .empty
    check s!"{label} empty input" (empty.size == 16 && decrypt .empty empty == some .empty)
    -- CipherSuite's AEAD buffer limit is separate from Record's content limit.
    let maximum := bytes 16640 0xaa
    let full := encrypt aad maximum
    check s!"{label} 16640 bytes" (full.size == 16656 && decrypt aad full == some maximum)
    check s!"{label} 16641 bytes" ((encrypt aad (maximum.push 0)).isEmpty &&
      (decrypt aad (full.push 0)).isNone)
    if suite == .chacha20Poly1305Sha256 then
      -- The underlying general-purpose primitive can authenticate this input.
      let oversized := HaclStar.ChaCha20Poly1305.encrypt key nonce aad (maximum.push 0)
      check "ChaCha20-Poly1305 accepted an authentic oversized input"
        (oversized.size == 16657 && (decrypt aad oversized).isNone)

private def x25519Cases : IO Unit := do
  let secret := bytes 32 0x31
  let base := (bytes 32 0).set! 0 9
  let advertised := HaclStar.X25519.base secret
  let ecdh := HaclStar.X25519.ecdh secret
  check "X25519 high-bit masking of the base point" (advertised.size == 32 &&
    ecdh base == some advertised && ecdh (flipBit base 31 0x80) == some advertised)
  -- Little-endian u-coordinates of low-order points, plus the noncanonical
  -- representatives p and p+1 and all of their high-bit aliases (RFC 7748).
  let nearP := fun (lo : UInt8) => (bytes 32 0xff).set! 0 lo |>.set! 31 0x7f
  for u in [bytes 32 0, (bytes 32 0).set! 0 1,
      hex "e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800",
      hex "5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f1157",
      nearP 0xec, nearP 0xed, nearP 0xee] do
    check s!"X25519 low-order input {HaclStar.Hex.encode u}"
      (u.size == 32 && (ecdh u).isNone && (ecdh (flipBit u 31 0x80)).isNone)
  for bad in [shorten base, base.push 0] do
    check "X25519 length" ((ecdh bad).isNone && (HaclStar.X25519.ecdh bad base).isNone)

private def nistCases : IO Unit := do
  for curve in curves do
    let scalar := one curve
    let point ← need curve.name (publicKey curve scalar)
    let x := point.extract 1 (1 + curve.scalarBytes)
    let derive := HaclStar.ECDH.ecdh curve
    check s!"{curve.name} valid ECDH" (derive scalar point == some x)
    for (label, bad) in [
        ("infinity", hex "00"), ("origin", (bytes curve.pointBytes 0).set! 0 4),
        ("off-curve", flipBit point (point.size - 1)),
        ("compressed even", hex "02" ++ x), ("compressed odd", hex "03" ++ x),
        ("short point", shorten point), ("long point", point.push 0)] do
      check s!"{curve.name} accepted {label}" (derive scalar bad).isNone
    for k in [0, curve.order, curve.order + 1] do
      let invalid ← result (RSA.i2osp k curve.scalarBytes)
      check s!"{curve.name} invalid private scalar {k}"
        ((derive invalid point).isNone && (publicKey curve invalid).isNone)
    let largest ← result (RSA.i2osp (curve.order - 1) curve.scalarBytes)
    check s!"{curve.name} (n-1)G" (derive largest point == some x)

open HaclStar.MLKEM768 in
private def mlkemCases : IO Unit := do
  let seed := bytes 64 0x33
  let coins := bytes 32 0x44
  let key ← need "ML-KEM key generation" (keygen seed)
  let kem ← need "ML-KEM encapsulation" (encapsulate key.publicKey coins)
  let decap := decapsulate key.privateKey
  check "ML-KEM valid control" (decap kem.ciphertext == some kem.sharedSecret)
  -- Pack both 12-bit positions independently at either end of the vector.
  for offset in [0, 3 * 383] do
    for value in [3328, 3329, 4095] do
      let low := key.publicKey.set! offset value.toUInt8
        |>.set! (offset + 1) (value / 256).toUInt8
      let high := key.publicKey.set! (offset + 1) ((value % 16) * 16).toUInt8
        |>.set! (offset + 2) (value / 16).toUInt8
      for pk in [low, high] do
        check s!"ML-KEM coefficient {value} at byte {offset}"
          ((encapsulate pk coins).isSome == (value < 3329))
  for bad in [ByteArray.empty, shorten seed, seed.push 0] do
    check "ML-KEM seed width" (keygen bad).isNone
  for bad in [ByteArray.empty, shorten coins, coins.push 0] do
    check "ML-KEM coins width" (encapsulate key.publicKey bad).isNone
  for bad in [ByteArray.empty, shorten kem.ciphertext, kem.ciphertext.push 0] do
    check "ML-KEM ciphertext width" (decap bad).isNone
  let mut secrets := #[kem.sharedSecret, bytes 32 0]
  for index in [0, 479, 959, 960, 1087] do
    let damaged := flipBit kem.ciphertext index
    let secret ← need "ML-KEM implicit rejection" (decap damaged)
    check s!"ML-KEM implicit rejection at {index}" (secret.size == 32 &&
      !secrets.contains secret && decap (damaged.extract 0 damaged.size) == some secret)
    secrets := secrets.push secret

private def kdfCases : IO Unit := do
  let message := "Wycheproof".toUTF8
  for (width, block, hash, mac) in [
      (32, 64, HaclStar.sha256, HaclStar.hmacSha256),
      (48, 128, HaclStar.sha384, HaclStar.hmacSha384),
      (64, 128, HaclStar.sha512, HaclStar.hmacSha512)] do
    let key := bytes (block + 1) 0x88
    let tag := mac key message
    check s!"SHA-2/HMAC {width} long key" ((hash key).size == width && tag.size == width &&
      tag == mac (hash key) message && tag != mac key (flipBit message 0))
    check s!"HMAC {width} truncated tag" (!HaclStar.ConstantTime.bytesEqual tag (shorten tag))
  for (width, extract, expand, mac) in [
      (32, HaclStar.Hkdf.extractSha256, HaclStar.Hkdf.expandSha256, HaclStar.hmacSha256),
      (48, HaclStar.Hkdf.extractSha384, HaclStar.Hkdf.expandSha384, HaclStar.hmacSha384)] do
    let prk := extract .empty message
    let limit := (255 * width).toUInt32
    let info := bytes 514 0x33
    check s!"HKDF {width} first block" (prk.size == width &&
      expand prk info width.toUInt32 == mac prk (info.push 1))
    check s!"HKDF {width} limits" ((expand prk info limit).size == limit.toNat &&
      (expand prk info (limit + 1)).isEmpty && (expand (shorten prk) info 1).isEmpty &&
      (expand prk (info.push 0) 1).isEmpty)
  let derive := HaclStar.Pbkdf2.hmacSha256 message .empty
  check "PBKDF2 one iteration"
    ((derive 1 32).toOption == some (HaclStar.hmacSha256 message (hex "00000001")))
  check "PBKDF2 invalid bounds" (!(derive 0 32).isOk && !(derive 1 0).isOk &&
    !(derive 1 4097).isOk && !(derive (2^32) 1).isOk)

-- RFC 8032 §7.1 test 1 also supplies the test CA key.
private def issuerSeed := hex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
private def issuerKey := hex "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
private def leafKey := hex "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"

private def ed25519Cases : IO Unit := do
  let message := "Ed25519".toUTF8
  let sig := HaclStar.Signature.ed25519Sign issuerSeed message
  let verify := HaclStar.Signature.ed25519 issuerKey message
  check "Ed25519 valid control" (verify sig)
  let reverse := fun (b : ByteArray) => ByteArray.mk b.data.reverse
  let order := 2^252 + 27742317777372353535851937790883648493
  let s := RSA.os2ip (reverse (sig.extract 32 64))
  let lifted := reverse (← result (RSA.i2osp (s + order) 32))
  for bad in [shorten sig, sig.push 0, flipBit sig 0, flipBit sig 63, sig.extract 0 32 ++ lifted] do
    check "Ed25519 malleable signature" (!verify bad)
  check "Ed25519 wrong key" (!HaclStar.Signature.ed25519 leafKey message sig)

private def commonNameDER (value : String) : ByteArray :=
  seqDER (tlv 0x31 (seqDER (hex "0603550403" ++ tlv 0x0c value.toUTF8)))

private def criticalExtension (oidDER value : ByteArray) : ByteArray :=
  seqDER (oidDER ++ hex "0101ff" ++ tlv 4 value)

-- Build and sign fresh v3 certificates so changes to the SAN, serial number
-- and extensions preserve every enclosing length and the issuer signature.
private def certificateDER (serial extensions : ByteArray) (ca : Bool := false)
    (unused : UInt8 := 0) (extra : ByteArray := .empty) : ByteArray :=
  let algorithm := hex "300506032b6570"
  let issuer := commonNameDER "Test CA"
  let subject := if ca then issuer else commonNameDER "www.example.test"
  let validity := seqDER (tlv 0x17 "240101000000Z".toUTF8 ++ tlv 0x17 "300101000000Z".toUTF8)
  let spki := seqDER (algorithm ++ tlv 3 (hex "00" ++ if ca then issuerKey else leafKey))
  let exts := if extensions.isEmpty then ByteArray.empty else tlv 0xa3 (seqDER extensions)
  let tbs := seqDER (hex "a003020102" ++ tlv 2 serial ++ algorithm ++ issuer ++ validity ++
    subject ++ spki ++ exts)
  let signature := HaclStar.Signature.ed25519Sign issuerSeed tbs
  seqDER (tbs ++ algorithm ++ tlv 3 (bytes 1 unused ++ signature) ++ extra)

private def x509Cases : IO Unit := do
  let serial := hex "02"
  let ca := criticalExtension (hex "0603551d13") (hex "30030101ff")
  let dns := fun (name : String) => seqDER (tlv 0x82 name.toUTF8)
  let wildcard := criticalExtension (hex "0603551d11") (dns "*.example.test")
  let excluded := criticalExtension (hex "0603551d1e") (seqDER (tlv 0xa1 (dns "blocked.example.test")))
  let unknown := criticalExtension (hex "06032a0304") (hex "0500")
  let rootDER := certificateDER (hex "01") ca true
  let constrainedDER := certificateDER (hex "01") (ca ++ excluded) true
  let leafDER := certificateDER serial wildcard
  let body := (← result (DER.decode leafDER)).contents
  let overlong := (hex "308300").push (body.size / 256).toUInt8 |>.push body.size.toUInt8
  for bad in [overlong ++ body, hex "3080" ++ body ++ hex "0000"] do
    check "non-DER certificate length" (!(DER.decode bad).isOk && !(Certificate.decode bad).isOk &&
      !(Certificate.decodePeer bad).isOk)
  for (label, bad) in [
      ("invalid BIT STRING unused bits", certificateDER serial wildcard (unused := 8)),
      ("negative serial", certificateDER (hex "80") wildcard),
      ("duplicate critical extension", certificateDER serial (wildcard ++ wildcard))] do
    check s!"X.509 accepted {label}" (!(Certificate.decode bad).isOk && !(Certificate.decodePeer bad).isOk)
  -- The strict PKIX syntax profile also limits serials and requires the
  -- signature BIT STRING to be the final field of the outer SEQUENCE.
  check "22-byte serial" (!(Certificate.decode (certificateDER (bytes 22 1) wildcard)).isOk)
  check "trailing bytes inside Certificate SEQUENCE"
    (!(Certificate.decode (certificateDER serial wildcard (extra := hex "0500"))).isOk)
  for decode in [Certificate.decode, Certificate.decodePeer] do
    let root ← result (decode rootDER)
    let constrained ← result (decode constrainedDER)
    let leaf ← result (decode leafDER)
    let validity := leaf.tbsCertificate.validity
    let start := validity.notBefore.unixSeconds
    let stop := validity.notAfter.unixSeconds
    let validate := fun now cert anchor => Chain.validate now cert #[] {anchors := #[anchor]}
    check "valid chain at both endpoints" ((validate start leaf root).isOk &&
      (validate stop leaf root).isOk)
    check "wildcard matches blocked DNS name"
      (Hostname.verifyHostname "blocked.example.test" leaf).isOk
    let .error (.nameConstraints 1 detail) := validate start leaf constrained
      | throw (IO.userError "wildcard SAN escaped excluded DNS subtree")
    check "excluded DNS constraint failed for unrelated reason" (detail.contains "blocked.example.test")
    let future := validate (start - 1) leaf root
    let past := validate (stop + 1) leaf root
    check "not-yet-valid leaf" (future matches .error (.notYetValid 2 _ _))
    check "expired leaf" (past matches .error (.expired 2 _ _))
    let unhandled ← result (decode (certificateDER serial (wildcard ++ unknown)))
    check "unknown critical extension"
      (validate start unhandled root matches .error (.unhandledCriticalExtension 2 _))
    let cn ← result (decode (certificateDER serial .empty))
    check "CN-only certificate" ((validate start cn root).isOk &&
      (Hostname.verifyHostnameWithProfile .libpq "www.example.test" cn).isOk &&
      (Hostname.verifyHostname "www.example.test" cn matches .error .dnsSubjectAltNameMismatch))

def main : IO Unit := do
  ecdsaCases
  rsaCases
  aeadCases
  x25519Cases
  nistCases
  mlkemCases
  kdfCases
  ed25519Cases
  x509Cases
  IO.println "Wycheproof-inspired signature, AEAD, key exchange, KDF and X.509 vectors passed"
