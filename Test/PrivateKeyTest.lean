import Tls.Identity
import HaclStar.Hex

open TLS13.X509

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def get (result : Except String α) : IO α := IO.ofExcept result

private def fixture (name : String) : IO String := do
  let path := "Test/Fixtures/" ++ name
  if ← System.FilePath.pathExists path then IO.FS.readFile path
  else IO.FS.readFile ("../tls13-lean+/" ++ path)

private def der (name : String) : IO ByteArray := do
  let blocks ← get (PEM.decode (← fixture name))
  pure blocks[0]!.der

private def tlv (tag : DER.Tag) (bytes : ByteArray) : ByteArray :=
  DER.encodeHeader tag bytes.size ++ bytes

private def identity (cert key : String) : IO Tls.Identity := do
  let chain ← get (PEM.decodeCertificates (← fixture cert))
  let leaf ← get (Certificate.decode chain[0]!)
  let now := leaf.tbsCertificate.validity.notBefore.unixSeconds
  let parsed ← get (PrivateKey.decodePEM (← fixture key))
  let bytes ← der key
  let _ ← get (PrivateKey.decodeDER bytes)
  check (!(PrivateKey.decodeDER (bytes.push 0)).isOk) (key ++ " trailing DER accepted")
  check (!(PrivateKey.decodeDER (bytes.extract 0 (bytes.size-1))).isOk) (key ++ " truncated DER accepted")
  get (Tls.Identity.createWithKey chain parsed.toSigningKey .serverAuth now)

private def testRSA : IO Unit := do
  let mut key := none
  for format in ["pkcs1", "pkcs8"] do
    let id ← identity "RSA/rsa2048.crt" s!"RSA/rsa2048-{format}.key"
    let .rsa material := id.signingKey | throw (IO.userError "expected RSA key")
    let some crt := material.crt | throw (IO.userError "missing CRT parameters")
    let fields := [material.n, material.e, material.d, crt.p, crt.q, crt.dp, crt.dq, crt.qInv]
    check (fields.all fun bytes => bytes[0]?.any (· != 0)) "noncanonical RSA components"
    check (key.all (· == fields)) "RSA components changed across encodings"
    key := some fields
    let input ← get (RSA.i2osp 42 material.n.size)
    let blind ← get (RSA.i2osp 2 material.n.size)
    let some sig := HaclStar.RSA.privateOp material input blind | throw (IO.userError "CRT operation failed")
    check (HaclStar.RSA.privateOp { material with crt := none } input blind == some sig)
      "private exponent disagrees with CRT"
    for name in ["rsa-multiprime", "rsa1024"] do
      check (!(PrivateKey.decodePEM (← fixture s!"RSA/{name}-{format}.key")).isOk)
        s!"accepted {name} {format}"
  let bytes ← der "RSA/rsa2048-pkcs1.key"
  let fields ← get (DER.decodeAll (← get (DER.decode bytes)).contents)
  let replace (i : Nat) (value : ByteArray) :=
    tlv .sequence ((fields.set! i { fields[i]! with encoded := tlv .integer value }).foldl
      (fun out field => out ++ field.encoded) .empty)
  for i in [1:9] do
    let data := fields[i]!.contents
    for bad in [ByteArray.empty, ByteArray.mk #[0], ByteArray.mk #[0xff],
        ByteArray.mk #[0] ++ data, data.set! (data.size-1) (data[data.size-1]! ^^^ 1)] do
      check (!(PrivateKey.decodePKCS1 (replace i bad)).isOk) s!"accepted corrupt RSA field {i}"
  let pss (params : ByteArray) := tlv .sequence (HaclStar.Hex.decode! "020100" ++
    tlv .sequence (HaclStar.Hex.decode! "06092a864886f70d01010a" ++ params) ++ tlv .octetString bytes)
  let _ ← get (PrivateKey.decodePKCS8 (pss .empty))
  let params := HaclStar.Hex.decode! ("3034a00f300d06096086480165030402010500" ++
    "a11c301a06092a864886f70d010108300d06096086480165030402010500a203020120")
  let restricted ← get (PrivateKey.decodePKCS8 (pss params))
  check (restricted.toSigningKey.supports .rsaPssPssSha256 &&
    !restricted.toSigningKey.supports .rsaPssPssSha384) "PSS restrictions dropped"
  check (!(PrivateKey.decodePKCS8 (pss (params.set! (params.size - 1) 33))).isOk)
    "accepted incompatible PSS salt minimum"

private def testEC : IO Unit := do
  for (path, size) in [("Certs/p256", 32), ("ECDSA/p384", 48), ("ECDSA/p521", 66)] do
    for format in ["sec1", "pkcs8"] do
      let key := s!"{path}-{format}.key"
      let id ← identity (path ++ ".crt") key
      let scalar ← match id.signingKey with
        | .p256 s | .p384 s | .p521 s => pure s
        | _ => throw (IO.userError "expected EC key")
      check (scalar.size == size && RSA.os2ip scalar == 1) (key ++ " changed scalar")
      let bytes ← der key
      let corrupt := bytes.set! (bytes.size-1) (bytes[bytes.size-1]! ^^^ 1)
      check (!(PrivateKey.decodeDER corrupt).isOk) (key ++ " wrong public key accepted")
  for key in ["ECDSA/p224-sec1.key", "ECDSA/p224-pkcs8.key", "Certs/p256-mismatch.key"] do
    check (!(PrivateKey.decodePEM (← fixture key)).isOk) (key ++ " unsupported curve or short scalar")
  let bytes ← der "Certs/p256-sec1.key"
  check (!(PrivateKey.decodeSEC1 (bytes.set! 38 0)).isOk) "accepted zero scalar"

private def testEd25519 : IO Unit := do
  let name := "Identity/server-key.pem"
  let id ← identity "Identity/server.pem" name
  let .ed25519 publicKey := id.subjectPublicKeyInfo.key | throw (IO.userError "expected Ed25519")
  let pem ← fixture name
  let bytes ← der name
  check (id.ed25519Seed? == some (bytes.extract 16 48)) "wrong Ed25519 seed"
  let body := (← get (DER.decode bytes)).contents
  let withAttribute (value : String) := tlv .sequence (body ++
    tlv ⟨.contextSpecific, true, 0⟩ (tlv .sequence
      (HaclStar.Hex.decode! "06022a03" ++ tlv .set (HaclStar.Hex.decode! value))))
  for valid in ["020100", "3003020101", "04020200", "0c026f6b"] do
    let _ ← get (PrivateKey.decodePKCS8 (withAttribute valid))
  for bad in ["0200", "02020001", "0202ffff", "30020200", "010101", "03020101",
      "050100", "060180", "0c01ff", "3106020102020101"] do
    check (!(PrivateKey.decodePKCS8 (withAttribute bad)).isOk)
      s!"invalid PKCS#8 attribute accepted ({bad})"
  let v2 := tlv .sequence (body.set! 2 1 ++ tlv ⟨.contextSpecific, false, 1⟩ (ByteArray.mk #[0] ++ publicKey))
  let _ ← get (PrivateKey.decodePKCS8 v2)
  for bad in [v2.set! 4 0, v2.set! 16 (v2[16]! ^^^ 1), bytes.set! 4 1,
      bytes.set! 11 0x71, bytes.set! 14 0x03] do
    check (!(PrivateKey.decodePKCS8 bad).isOk) "invalid Ed25519 PKCS#8 accepted"
  for ending in ["\r\n", "\r", "\n"] do
    let _ ← get (PrivateKey.decodePEM ((pem.trimAscii.toString).replace "\n" ending))
  let closing := "-----END PRIVATE KEY-----"
  for malformed in [pem ++ pem, pem ++ "trailer", pem ++ "\ntrailer" ++ closing,
      pem.replace closing ("trailer" ++ closing), pem.replace "PRIVATE KEY" "EC PRIVATE KEY",
      pem.replace "PRIVATE KEY" "ENCRYPTED PRIVATE KEY", pem.replace "END" "BAD"] do
    check (!(PrivateKey.decodePEM malformed).isOk) "invalid private key armor accepted"

def main : IO Unit := do
  testEd25519
  testEC
  testRSA
