module

public import TLS13.X509

public section

/-!
OpenSSL fixture KATs and malformed X.509 profile tests.
-/

open TLS13.X509

private def resolveFixture (path : String) : IO String := do
  if ← System.FilePath.pathExists path then pure path
  else pure ("../tls13-lean+/" ++ path)

private def hexDigitValue? (char : Char) : Option UInt8 :=
  if '0' ≤ char ∧ char ≤ '9' then some (UInt8.ofNat (char.toNat - '0'.toNat))
  else if 'a' ≤ char ∧ char ≤ 'f' then some (UInt8.ofNat (char.toNat - 'a'.toNat + 10))
  else if 'A' ≤ char ∧ char ≤ 'F' then some (UInt8.ofNat (char.toNat - 'A'.toNat + 10))
  else none

private def decodeHex : List Char → ByteArray → Option ByteArray
  | [], out => some out
  | [_], _ => none
  | high :: low :: rest, out =>
    match hexDigitValue? high, hexDigitValue? low with
    | some high, some low => decodeHex rest (out.push (high * 16 + low))
    | _, _ => none

private def h (hex : String) : ByteArray :=
  match decodeHex hex.toList ByteArray.empty with
  | some bytes => bytes
  | none => panic! s!"malformed test hex: {hex}"

private def expectOk (label : String) (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: unexpected error: {error}")

private def expectError (label : String) (result : Except String α) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: malformed input was accepted")
  | .error _ => pure ()

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError s!"{label}: assertion failed")

private def checkBytes (label : String) (got want : ByteArray) : IO Unit := do
  unless got == want do
    throw (IO.userError s!"{label}: byte mismatch")

private def natOfBytes (bytes : ByteArray) : Nat :=
  bytes.foldl (fun value octet => (value <<< 8) ||| octet.toNat) 0

private def makeTimeDER (tag : UInt8) (text : String) : ByteArray :=
  let contents := text.toUTF8
  (ByteArray.mk #[tag, UInt8.ofNat contents.size]) ++ contents

private def parseTime (tag : UInt8) (text : String) : Except String Timestamp := do
  Time.parse (← DER.decode (makeTimeDER tag text))

private def findBytes? (haystack needle : ByteArray) : Option Nat := Id.run do
  if needle.isEmpty || needle.size > haystack.size then
    return none
  for start in [0:haystack.size - needle.size + 1] do
    let mut equal := true
    for offset in [0:needle.size] do
      if haystack.get! (start + offset) != needle.get! offset then
        equal := false
    if equal then
      return some start
  none

private def setAtFound (bytes needle : ByteArray) (relative : Nat) (octet : UInt8) :
    Option ByteArray := do
  let start ← findBytes? bytes needle
  if relative ≥ needle.size then none else some (bytes.set! (start + relative) octet)

private def readFixtureDER (name : String) : IO ByteArray := do
  let pem ← IO.FS.readFile (← resolveFixture s!"Test/Fixtures/X509/{name}.pem")
  let ders ← expectOk s!"decode {name} PEM" (PEM.decodeCertificates pem)
  if ders.size != 1 then
    throw (IO.userError s!"{name}: expected one PEM certificate")
  pure ders[0]!

private def readFixture (name : String) : IO (ByteArray × Certificate) := do
  let der ← readFixtureDER name
  pure (der, ← expectOk s!"parse {name}" (Certificate.decode der))

private def checkCommon (label : String) (der : ByteArray) (certificate : Certificate)
    (serial : Nat) (commonName : String) (signatureOID : OID) : IO Unit := do
  let tbs := certificate.tbsCertificate
  check (label ++ " exact certificate") (certificate.encoded == der)
  check (label ++ " v3") (tbs.version == .v3)
  check (label ++ " serial") (tbs.serialNumber == serial)
  check (label ++ " issuer/subject exact DER") (tbs.issuer.encoded == tbs.subject.encoded)
  check (label ++ " issuer CN") (tbs.issuer.commonNames == #[commonName])
  check (label ++ " subject CN") (tbs.subject.commonNames == #[commonName])
  check (label ++ " notBefore epoch")
    (tbs.validity.notBefore.unixSeconds == 1704067200)
  check (label ++ " notAfter epoch")
    (tbs.validity.notAfter.unixSeconds == 2682374400)
  check (label ++ " UTCTime calendar")
    (tbs.validity.notBefore.year == 2024 && tbs.validity.notBefore.month == 1 &&
      tbs.validity.notBefore.day == 1)
  check (label ++ " GeneralizedTime calendar")
    (tbs.validity.notAfter.year == 2055 && tbs.validity.notAfter.month == 1 &&
      tbs.validity.notAfter.day == 1)
  check (label ++ " TBS signature OID") (tbs.signatureAlgorithm.oid == signatureOID)
  check (label ++ " outer signature OID") (certificate.signatureAlgorithm.oid == signatureOID)
  check (label ++ " signature algorithms exact")
    (tbs.signatureAlgorithm.encoded == certificate.signatureAlgorithm.encoded)
  check (label ++ " signature nonempty") (!certificate.signature.isEmpty)
  check (label ++ " key IDs recognized and retained")
    (tbs.extensions.unhandled.isEmpty && tbs.extensions.subjectKeyIdentifier.isSome &&
      tbs.extensions.subjectKeyIdentifier == tbs.extensions.authorityKeyIdentifier &&
      tbs.extensions.peerRaw.any (fun ext => ext.oid == OID.subjectKeyIdentifier) &&
      tbs.extensions.peerRaw.any (fun ext => ext.oid == OID.authorityKeyIdentifier))
  let peer ← expectOk (label ++ " peer parse") (Certificate.decodePeer der)
  check (label ++ " extension views agree") (tbs.extensions == peer.tbsCertificate.extensions)

  -- Independently walk the outer framing and confirm the parser retained the
  -- original signed TBS TLV byte-for-byte.
  let outer ← expectOk (label ++ " outer TLV") (DER.decode der)
  let (rawTBS, _) ← expectOk (label ++ " raw TBS") outer.reader.readTLV
  checkBytes (label ++ " exact TBS retention") tbs.encoded rawTBS.encoded
  let (_, rawReader) ← expectOk (label ++ " raw version") rawTBS.reader.readTLV
  let (_, rawReader) ← expectOk (label ++ " raw serial") rawReader.readTLV
  let (_, rawReader) ← expectOk (label ++ " raw signature algorithm") rawReader.readTLV
  let (rawIssuer, rawReader) ← expectOk (label ++ " raw issuer") rawReader.readTLV
  let (_, rawReader) ← expectOk (label ++ " raw validity") rawReader.readTLV
  let (rawSubject, _) ← expectOk (label ++ " raw subject") rawReader.readTLV
  checkBytes (label ++ " exact issuer retention") tbs.issuer.encoded rawIssuer.encoded
  checkBytes (label ++ " exact subject retention") tbs.subject.encoded rawSubject.encoded

private def checkSAN (label : String) (certificate : Certificate)
    (dnsName : String) (ip : ByteArray) : IO Unit := do
  let some san := certificate.tbsCertificate.extensions.subjectAltName
    | throw (IO.userError s!"{label}: subjectAltName missing")
  check (label ++ " SAN present/noncritical") (!san.critical)
  check (label ++ " SAN DNS") (san.value.dnsNames == #[dnsName])
  check (label ++ " SAN IP count") (san.value.ipAddresses.size == 1)
  checkBytes (label ++ " SAN IP") san.value.ipAddresses[0]! ip

private def checkConstraints (label : String) (certificate : Certificate)
    (basicCritical keyUsageCritical : Bool) : IO (BasicConstraints × KeyUsage) := do
  let some basic := certificate.tbsCertificate.extensions.basicConstraints
    | throw (IO.userError s!"{label}: BasicConstraints missing")
  let some usage := certificate.tbsCertificate.extensions.keyUsage
    | throw (IO.userError s!"{label}: KeyUsage missing")
  check (label ++ " BasicConstraints critical") (basic.critical == basicCritical)
  check (label ++ " BasicConstraints leaf")
    (!basic.value.ca && basic.value.pathLenConstraint.isNone)
  check (label ++ " KeyUsage critical") (usage.critical == keyUsageCritical)
  pure (basic.value, usage.value)

private def testRSA : IO ByteArray := do
  let (der, certificate) ← readFixture "rsa2048"
  checkCommon "RSA" der certificate 4097 "rsa.example.test" OID.sha256WithRSAEncryption
  checkSAN "RSA" certificate "rsa.example.test" (h "7f000001")
  let (_, usage) ← checkConstraints "RSA" certificate true true
  check "RSA KeyUsage"
    (usage.digitalSignature && usage.keyEncipherment && !usage.keyAgreement &&
      !usage.keyCertSign)
  check "RSA SPKI OID"
    (certificate.tbsCertificate.subjectPublicKeyInfo.algorithm.oid == OID.rsaEncryption)
  let some rsaParameters :=
      certificate.tbsCertificate.subjectPublicKeyInfo.algorithm.parameters
    | throw (IO.userError "RSA SPKI parameters missing")
  check "RSA SPKI NULL parameters"
    (rsaParameters.tag == DER.Tag.null && rsaParameters.contents.isEmpty)
  let some rsaSignatureParameters := certificate.signatureAlgorithm.parameters
    | throw (IO.userError "RSA signature parameters missing")
  check "RSA signature NULL parameters"
    (rsaSignatureParameters.tag == DER.Tag.null &&
      rsaSignatureParameters.contents.isEmpty)
  let expectedModulus := natOfBytes (h (
    "9bb0d21cec3d676e2be15f54b1ad008d0549933a830dec3387ff041e9e239948" ++
    "5e33811d2cc8417565756326e5b624092874c3eb1f8655626f818e7b7ff8af7e" ++
    "0ecf9df5795c4ba03e92a7930adfbf90b775776c22a4a5b8ca822fd649a1f907" ++
    "81d4db594e1694a564d32d794fa6408d9970e92237c4000d76c169920ae24ab3" ++
    "99136d1828535021b5d9b802dd64e91d7e18ea4b9f993aeeaba1aeb4399f719c" ++
    "dbcb9e27214073aa84bfe14071dd19691a2add48622624da28ade07b6b6eb6dd" ++
    "932664e307b8e8af6497cc473f67564409906d8648d937952503f7be20680ce64" ++
    "aa70fe8d46042013b1316beb920f883d9e88283307361df6c4cfd4ba3953289"))
  match certificate.tbsCertificate.subjectPublicKeyInfo.key with
  | .rsa key =>
    check "RSA modulus exact" (key.modulus == expectedModulus)
    check "RSA exponent" (key.exponent == 65537)
  | _ => throw (IO.userError "RSA fixture parsed as the wrong public-key type")
  check "RSA signature length" (certificate.signature.size == 256)
  pure der

private def testP256 : IO ByteArray := do
  let (der, certificate) ← readFixture "p256"
  checkCommon "P-256" der certificate 4098 "p256.example.test" OID.ecdsaWithSha256
  checkSAN "P-256" certificate "p256.example.test"
    (h "20010db8000000000000000000000001")
  let (_, usage) ← checkConstraints "P-256" certificate false false
  check "P-256 KeyUsage"
    (usage.digitalSignature && usage.keyAgreement && !usage.keyEncipherment &&
      !usage.keyCertSign)
  check "P-256 SPKI OID"
    (certificate.tbsCertificate.subjectPublicKeyInfo.algorithm.oid == OID.ecPublicKey)
  let some curveParameters :=
      certificate.tbsCertificate.subjectPublicKeyInfo.algorithm.parameters
    | throw (IO.userError "P-256 named-curve parameters missing")
  let curveOID ← expectOk "P-256 curve OID" curveParameters.asOID
  check "P-256 named curve" (curveOID == OID.prime256v1)
  check "P-256 signature parameters absent"
    certificate.signatureAlgorithm.parameters.isNone
  let expectedPoint := h (
    "04ef7d75d9fd4736f75cce3250377f83a3f56b32bcd173897267f15f9700c6b9" ++
    "c89d376cb97c49cdc46b10dda24f6fb008a3d14f3498f8c3ba4c3cb7f63b94efcb")
  match certificate.tbsCertificate.subjectPublicKeyInfo.key with
  | .p256 point => checkBytes "P-256 point exact" point expectedPoint
  | _ => throw (IO.userError "P-256 fixture parsed as the wrong public-key type")
  pure der

private def testEd25519 : IO ByteArray := do
  let (der, certificate) ← readFixture "ed25519"
  checkCommon "Ed25519" der certificate 4099 "ed25519.example.test" OID.ed25519
  checkSAN "Ed25519" certificate "ed25519.example.test" (h "c0000237")
  let (_, usage) ← checkConstraints "Ed25519" certificate true false
  check "Ed25519 KeyUsage"
    (usage.digitalSignature && !usage.keyAgreement && !usage.keyEncipherment &&
      !usage.keyCertSign)
  check "Ed25519 SPKI OID"
    (certificate.tbsCertificate.subjectPublicKeyInfo.algorithm.oid == OID.ed25519)
  check "Ed25519 SPKI parameters absent"
    certificate.tbsCertificate.subjectPublicKeyInfo.algorithm.parameters.isNone
  check "Ed25519 signature parameters absent"
    certificate.signatureAlgorithm.parameters.isNone
  match certificate.tbsCertificate.subjectPublicKeyInfo.key with
  | .ed25519 key =>
    checkBytes "Ed25519 key exact" key
      (h "8b87969cf913c9acba1f8e695572a38b9cbd9d6e7320a6926505922e1fd15496")
  | _ => throw (IO.userError "Ed25519 fixture parsed as the wrong public-key type")
  check "Ed25519 signature length" (certificate.signature.size == 64)
  pure der

private def testTimes : IO Unit := do
  let positive : Array (String × UInt8 × String × Int × Nat) := #[
    ("UTC 1950 pivot", 0x17, "500101000000Z", -631152000, 1950),
    ("UTC epoch minus one", 0x17, "691231235959Z", -1, 1969),
    ("UTC epoch", 0x17, "700101000000Z", 0, 1970),
    ("UTC 2000 pivot", 0x17, "000101000000Z", 946684800, 2000),
    ("UTC leap day", 0x17, "000229123456Z", 951827696, 2000),
    ("UTC leap second", 0x17, "161231235960Z", 1483228800, 2016),
    ("UTC 2049 pivot", 0x17, "491231235959Z", 2524607999, 2049),
    ("Generalized 2050", 0x18, "20500101000000Z", 2524608000, 2050),
    ("Generalized 2400 leap day", 0x18, "24000229000000Z", 13574563200, 2400),
    ("Generalized maximum", 0x18, "99991231235959Z", 253402300799, 9999)
  ]
  for (label, tag, text, epoch, year) in positive do
    let parsed ← expectOk label (parseTime tag text)
    check (label ++ " epoch") (parsed.unixSeconds == epoch)
    check (label ++ " year") (parsed.year == year)

  -- The calendar arithmetic still covers the whole four-digit range, including
  -- years that may no longer arrive as GeneralizedTime.
  let calendar : Array (String × Nat × Nat × Nat × Nat × Int) := #[
    ("calendar year zero", 0, 1, 1, 0, -62167219200),
    ("calendar epoch", 1970, 1, 1, 0, 0),
    ("calendar leap day", 2000, 2, 29, 45296, 951827696)
  ]
  for (label, year, month, day, seconds, epoch) in calendar do
    let parsed ← expectOk label
      (Time.ofComponents year month day (seconds / 3600) (seconds / 60 % 60) (seconds % 60))
    check (label ++ " epoch") (parsed.unixSeconds == epoch)

  let malformed : Array (String × UInt8 × String) := #[
    ("UTC missing Z", 0x17, "240101000000"),
    ("UTC lowercase z", 0x17, "240101000000z"),
    ("UTC missing seconds", 0x17, "2401010000Z"),
    ("UTC offset", 0x17, "240101000000+0000"),
    ("UTC fraction", 0x17, "240101000000.0Z"),
    ("UTC non-digit", 0x17, "2x0101000000Z"),
    ("UTC month zero", 0x17, "240001000000Z"),
    ("UTC month 13", 0x17, "241301000000Z"),
    ("UTC day zero", 0x17, "240100000000Z"),
    ("UTC April 31", 0x17, "240431000000Z"),
    ("UTC non-leap February 29", 0x17, "500229000000Z"),
    ("UTC hour 24", 0x17, "240101240000Z"),
    ("UTC minute 60", 0x17, "240101006000Z"),
    ("UTC second 61", 0x17, "240101000061Z"),
    ("Generalized year zero", 0x18, "00000101000000Z"),
    ("Generalized pre-2050", 0x18, "19500101000000Z"),
    ("Generalized epoch", 0x18, "19700101000000Z"),
    ("Generalized 2049", 0x18, "20491231235959Z"),
    ("Generalized 1900 non-leap", 0x18, "19000229000000Z"),
    ("Generalized 2100 non-leap", 0x18, "21000229000000Z")
  ]
  for (label, tag, text) in malformed do
    expectError label (parseTime tag text)
  expectError "validity wrong DER tag" (parseTime 0x16 "240101000000Z")

private def testPEMBundle : IO Unit := do
  let rsa ← IO.FS.readFile (← resolveFixture "Test/Fixtures/X509/rsa2048.pem")
  let p256 ← IO.FS.readFile (← resolveFixture "Test/Fixtures/X509/p256.pem")
  let ed25519 ← IO.FS.readFile (← resolveFixture "Test/Fixtures/X509/ed25519.pem")
  let certificates ←
    expectOk "parse certificate PEM bundle"
      (Certificate.decodePEM (rsa ++ "\n" ++ p256 ++ "\n" ++ ed25519))
  check "certificate PEM bundle count" (certificates.size == 3)
  check "certificate PEM bundle order"
    (certificates.map (·.tbsCertificate.serialNumber) == #[4097, 4098, 4099])

private def testPSSPublicKeys : IO Unit := do
  let pem ← IO.FS.readFile (← resolveFixture "Test/Fixtures/PKIX/clients.pem")
  let ders ← expectOk "PKIX clients" (PEM.decodeCertificates pem)
  check "PKIX client fixture count" (ders.size == 7)
  for (index, scheme) in [(4, Signature.CertificateVerifyScheme.rsaPssPssSha256),
      (5, .rsaPssPssSha384), (6, .rsaPssPssSha512)] do
    let label := s!"PSS client {index + 40}"
    let strict ← expectOk label (Certificate.decode ders[index]!)
    let peer ← expectOk (label ++ " peer") (Certificate.decodePeer ders[index]!)
    let spki := strict.tbsCertificate.subjectPublicKeyInfo
    check (label ++ " both parsers retain the same RSA key and restrictions")
      ((spki.key matches .rsa _) && spki.algorithm.oid == OID.rsassaPss &&
        spki.algorithm.parameters.isSome && spki == peer.tbsCertificate.subjectPublicKeyInfo &&
        Signature.certificateVerifySchemeCompatible scheme spki)

private def testMalformedCertificates (rsaDER p256DER edDER : ByteArray) : IO Unit := do
  expectError "certificate trailing bytes" (Certificate.decode (rsaDER.push 0))

  let some nonminimalSerial := setAtFound rsaDER (h "02021001") 2 0x00
    | throw (IO.userError "RSA serial pattern not found")
  expectError "non-minimal certificate serial" (Certificate.decode nonminimalSerial)

  let some localTime := setAtFound rsaDER "240101000000Z".toUTF8 12 0x2b
    | throw (IO.userError "RSA validity pattern not found")
  expectError "certificate local validity time" (Certificate.decode localTime)

  let some badBoolean := setAtFound rsaDER (h "0101ff") 2 0x01
    | throw (IO.userError "RSA critical BOOLEAN pattern not found")
  expectError "non-canonical extension BOOLEAN" (Certificate.decode badBoolean)

  let some badSAN := setAtFound rsaDER (h "87047f000001") 0 0x82
    | throw (IO.userError "RSA SAN IP pattern not found")
  expectError "malformed SAN dNSName" (Certificate.decode badSAN)

  let some absentSAN := setAtFound rsaDER (h "0603551d11") 4 0x12
    | throw (IO.userError "RSA subjectAltName OID pattern not found")
  let absentSANCertificate ←
    expectOk "certificate without subjectAltName" (Certificate.decode absentSAN)
  check "subjectAltName absence is distinct"
    absentSANCertificate.tbsCertificate.extensions.subjectAltName.isNone

  let encodedDNS := (h "8210") ++ "rsa.example.test".toUTF8
  let some uriDER := setAtFound rsaDER encodedDNS 0 0x86
    | throw (IO.userError "RSA SAN DNS pattern not found")
  let uriCertificate ←
    expectOk "SAN URI choice" (Certificate.decode uriDER)
  let some uriSAN := uriCertificate.tbsCertificate.extensions.subjectAltName
    | throw (IO.userError "mutated RSA subjectAltName missing")
  check "URI SAN is retained"
    (uriSAN.value.dnsNames.isEmpty && uriSAN.value.ipAddresses.size == 1 &&
      uriSAN.value.uris == #["rsa.example.test"])

  let some malformedURI := setAtFound rsaDER encodedDNS 0 0xa6
    | throw (IO.userError "RSA SAN DNS pattern not found for constructed mutation")
  expectError "malformed SAN URI" (Certificate.decode malformedURI)

  let encodedCN := (h "0c10") ++ "rsa.example.test".toUTF8
  let some ia5CommonName := setAtFound rsaDER encodedCN 0 0x16
    | throw (IO.userError "RSA commonName pattern not found")
  expectError "commonName outside DirectoryString" (Certificate.decode ia5CommonName)

  let expectedPointPrefix := h "04ef7d75d9fd4736"
  let some compressedPoint := setAtFound p256DER expectedPointPrefix 0 0x02
    | throw (IO.userError "P-256 point pattern not found")
  expectError "compressed P-256 point" (Certificate.decode compressedPoint)

  let some wrongCurve := setAtFound p256DER (h "06082a8648ce3d030107") 9 0x08
    | throw (IO.userError "P-256 named-curve OID pattern not found")
  expectError "unsupported EC named curve" (Certificate.decode wrongCurve)

  let rsaCertificate ← expectOk "RSA parse for parameter mutation" (Certificate.decode rsaDER)
  let spki := rsaCertificate.tbsCertificate.subjectPublicKeyInfo
  let some start := findBytes? rsaDER spki.encoded
    | throw (IO.userError "RSA SPKI not found")
  -- Insert a duplicate NULL and grow the lengths of Certificate, TBS, SPKI
  -- and AlgorithmIdentifier. Only the last sequence uses a short length.
  let afterAlgorithm := start + 4 + spki.algorithm.encoded.size
  let mut duplicate := rsaDER.extract 0 afterAlgorithm ++ h "0500" ++
    rsaDER.extract afterAlgorithm rsaDER.size
  for offset in #[3, 7, start + 3, start + 5] do
    duplicate := duplicate.set! offset (duplicate.get! offset + 2)
  let .error reason := Certificate.decodePeer duplicate
    | throw (IO.userError "peer accepted duplicate RSA NULL parameters")
  check "duplicate RSA NULL rejected at AlgorithmIdentifier boundary"
    (reason == s!"AlgorithmIdentifier has 2 trailing bytes at offset {afterAlgorithm}")

  let some pssWithNull := setAtFound rsaDER (h "06092a864886f70d0101010500") 10 0x0a
    | throw (IO.userError "RSA SPKI OID not found")
  expectError "PSS SPKI with NULL parameters" (Certificate.decode pssWithNull)
  expectError "peer PSS SPKI with NULL parameters" (Certificate.decodePeer pssWithNull)

  let some tbsSignatureParameters :=
      rsaCertificate.tbsCertificate.signatureAlgorithm.parameters
    | throw (IO.userError "RSA TBS signature parameters missing")
  let some outerSignatureParameters := rsaCertificate.signatureAlgorithm.parameters
    | throw (IO.userError "RSA outer signature parameters missing")
  let invalidSignatureParameters :=
    (rsaDER.set! tbsSignatureParameters.offset 0x04).set!
      outerSignatureParameters.offset 0x04
  expectError "invalid RSA signature parameters"
    (Certificate.decode invalidSignatureParameters)

  let edOuter ← expectOk "Ed25519 outer for mutation" (DER.decode edDER)
  let (_, reader) ← expectOk "Ed25519 TBS for mutation" edOuter.reader.readTLV
  let (_, reader) ← expectOk "Ed25519 algorithm for mutation" reader.readTLV
  let (signatureValue, _) ← expectOk "Ed25519 signature for mutation" reader.readTLV
  let signatureEnd :=
    signatureValue.offset + signatureValue.headerSize + signatureValue.contents.size - 1
  let clearedSignature :=
    edDER.set! signatureEnd (edDER.get! signatureEnd &&& 0xfe)
  let badUnusedBits :=
    clearedSignature.set! (signatureValue.offset + signatureValue.headerSize) 1
  expectError "non-octet-aligned certificate signature" (Certificate.decode badUnusedBits)

  let some nonminimalKeyUsage := setAtFound edDER (h "03020780") 2 0x00
    | throw (IO.userError "Ed25519 KeyUsage pattern not found")
  expectError "non-minimal KeyUsage NamedBitList"
    (Certificate.decode nonminimalKeyUsage)

private def tlv (tag : UInt8) (body : ByteArray) : ByteArray :=
  let n := body.size
  let header := if n < 128 then #[tag, n.toUInt8]
    else if n < 256 then #[tag, 0x81, n.toUInt8]
    else #[tag, 0x82, (n / 256).toUInt8, n.toUInt8]
  ByteArray.mk header ++ body

private def seq := tlv 0x30

private def attrDER (oid tag : UInt8) (text : String) : ByteArray :=
  seq ((h "06035504").push oid ++ tlv tag text.toUTF8)

private def rdn (oid tag : UInt8) (text : String) := tlv 0x31 (attrDER oid tag text)

private def critical (oid : UInt8) (value : ByteArray) : ByteArray :=
  seq ((h "0603551d").push oid ++ h "0101ff" ++ tlv 4 value)

-- RFC 8032 §7.1 vectors 1 and 2 supply distinct, deterministic issuer keys.
private def rootSeed := h "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
private def nextSeed := h "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"
private def edAlgorithm := h "300506032b6570"
private def spkiDER (algorithm key : ByteArray) := seq (algorithm ++ tlv 3 (h "00" ++ key))
private def rootSPKI := spkiDER edAlgorithm (h "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
private def nextSPKI := spkiDER edAlgorithm (h "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")

private def signedDER (seed serial issuer subject spki extensions : ByteArray) : ByteArray :=
  let validity := seq (tlv 23 "240101000000Z".toUTF8 ++ tlv 23 "300101000000Z".toUTF8)
  let exts := if extensions.isEmpty then ByteArray.empty else tlv 0xa3 (seq extensions)
  let tbs := seq (h "a003020102" ++ tlv 2 serial ++ edAlgorithm ++ issuer ++ validity ++
    subject ++ spki ++ exts)
  seq (tbs ++ edAlgorithm ++ tlv 3 (h "00" ++ HaclStar.Signature.ed25519Sign seed tbs))

private def testPeerBounds : IO Unit := do
  let name := seq (rdn 3 12 "test")
  let cert := fun serial spki extensions => signedDER rootSeed serial name name spki extensions
  let reject := fun der reason => do
    let .error actual := Certificate.decodePeer der
      | throw (IO.userError s!"missing peer rejection: {reason}")
    check s!"expected {reason}, got {actual}" (actual == reason)
  let extension := fun (index : Nat) =>
    seq (h "06042a03" ++ ByteArray.mk #[(index/128).toUInt8,(index%128).toUInt8] ++ h "04020500")
  let mut extensions := ByteArray.empty
  for i in [:256] do extensions := extensions ++ extension i
  let atLimit := cert (h "01") rootSPKI extensions
  for decode in [Certificate.decode, Certificate.decodePeer] do
    let parsed ← expectOk "256 unique extensions" (decode atLimit)
    check "all 256 extensions retained" (parsed.tbsCertificate.extensions.peerRaw.size == 256)
  reject (cert (h "01") rootSPKI (extensions ++ extension 256))
    "certificate contains more than 256 extensions"
  reject (cert (h "01") rootSPKI (extension 1 ++ extension 2 ++ extension 1))
    "x509: certificate contains duplicate extension with OID 1.2.3.0.1"

  let huge := ByteArray.mk (Array.replicate 60000 1)
  let padded := fun n => h "00" ++ ByteArray.mk (Array.replicate n 0xff)
  let rsa := fun n e => spkiDER (h "300d06092a864886f70d0101010500") (seq (tlv 2 n ++ tlv 2 e))
  let serial := h "01"
  let maxRSA := rsa (padded 1024) (h "010001")
  let _ ← expectOk "sign-padded 160-bit serial and 8192-bit modulus"
    (Certificate.decodePeer (cert (padded 20) maxRSA .empty))
  reject (cert huge rootSPKI .empty) "serial number INTEGER exceeds 20 octets"
  reject (cert (huge.extract 0 21) rootSPKI .empty) "serial number INTEGER exceeds 20 octets"
  reject (cert serial (rsa huge (h "03")) .empty) "RSA modulus INTEGER exceeds 1025 octets"
  reject (cert serial (rsa (h "03") huge) .empty) "RSA public exponent INTEGER exceeds 8 octets"
  let dsa := fun (values : Array ByteArray) =>
    let params := seq (tlv 2 values[0]! ++ tlv 2 values[1]! ++ tlv 2 values[2]!)
    spkiDER (seq (h "06072a8648ce380401" ++ params)) (tlv 2 values[3]!)
  let values := #[padded 384, padded 32, padded 384, padded 384]
  let _ ← expectOk "DSA at the sign-padded limits"
    (Certificate.decodePeer (cert serial (dsa values) .empty))
  for (i, label, width) in [(0,"p",384), (1,"q",32), (2,"g",384), (3,"public key",384)] do
    reject (cert serial (dsa (values.set! i huge)) .empty)
      s!"DSA {label} INTEGER exceeds {width} octets"

private def testDirectoryStrings : IO Unit := do
  let name := fun text => expectOk "UTF8String DN" (Name.decode (seq (rdn 3 12 text)))
  for (source, expected) in [
      ("É", "E\u0301"), ("co\u00adop", "coop"), ("Straße", "STRASSE"),
      ("co\u034f\u1806\u200b\u200d\ufe0f\ufffcop", "coop"),
      ("\u2002A\t\u0085\u2028\u3000B  ", "a b"), ("  ", "\u00ad"),
      ("① Ａ", "1 a"), ("각", "\u1100\u1161\u11a8"),
      ("a\u0315\u0300", "à\u0315"), ("a\u0327\u0301", "á\u0327"),
      ("A\u0340", "à"), ("Aא", "aא")] do
    let left ← name source
    let right ← name expected
    check s!"DN equivalence {source} and {expected}" (left.matchesKey right.comparisonKey)
  -- Check the composed output too. Comparing decompositions alone would
  -- miss a broken composition pass, including the equal-class blocking rule.
  for (source, expected) in [("E\u0301", "é"), ("가\u11a8", "각"),
      ("a\u0305\u0301", "a\u0305\u0301"), ("  \u0301", " \u0301")] do
    check s!"stored DN value {source}" (PeerUnicode.prepareDirectoryString source == some expected)
  let accented ← name "É"
  for value in [tlv 30 (h "00e9"), tlv 28 (h "0000004500000301")] do
    let der := seq (tlv 0x31 (seq (h "0603550403" ++ value)))
    let decoded ← expectOk "Unicode DirectoryString" (Name.decode der)
    check "Unicode DirectoryString transcoding" (decoded.matchesKey accented.comparisonKey)
  for text in ["x\ue000", "x\ufffd", "x\ufdd0", "x\uffff", "x\u0378", "x😀"] do
    let invalid ← name text
    check "prohibited DN cannot match itself"
      (invalid.comparisonKey.isNone && !invalid.matchesKey invalid.comparisonKey)

private def testDirectoryNames : IO Unit := do
  -- DER length sorting reverses the attributes in the second encoding.
  let org := attrDER 10 19 "A"
  let host := attrDER 3 19 "Host"
  let first := seq (tlv 0x31 (org ++ host))
  let second := seq (tlv 0x31 (attrDER 3 12 "host" ++ attrDER 10 12 "   a  "))
  let key := fun der => do
    let some prepared := (← Name.decode der).comparisonKey | throw "invalid DN"
    return prepared
  let firstKey ← expectOk "multi-valued RDN" (key first)
  check "RDN order within SET" ((← expectOk "re-sorted RDN" (key second)) == firstKey)
  for other in [seq (rdn 10 19 "A" ++ rdn 3 19 "Host"),
      seq (tlv 0x31 (attrDER 11 19 "A" ++ host))] do
    check "RDN boundaries and OIDs matter"
      ((← expectOk "different DN" (key other)) != firstKey)
  -- Same distinct attributes and same RDN size, with different duplicate counts.
  let twoOrgs ← expectOk "duplicate organization" (key (seq (tlv 0x31 (org ++ org ++ host))))
  let twoHosts ← expectOk "duplicate common name" (key (seq (tlv 0x31 (org ++ host ++ host))))
  check "RDN multiplicity matters" (twoOrgs != twoHosts)
  let rootName := seq (rdn 10 19 "Root CA" ++ rdn 3 12 "Émetteur")
  let issuerName := seq (rdn 10 12 " root  ca" ++ rdn 3 12 "E\u0301METTEUR ")
  let permitted := rdn 10 19 "Example Strasse"
  let blocked := rdn 11 19 "Blocked"
  let organization := rdn 10 12 "  EXAMPLE\u00a0 Straße "
  let leafName := seq (organization ++ rdn 3 12 "Service")
  let excluded := seq (organization ++ rdn 11 12 " blocked " ++ rdn 3 12 "Service")
  let outside := seq (rdn 3 12 "Service" ++ organization)
  let directory := tlv 0xa4
  let constraints := fun base => seq (tlv 0xa0 (seq (directory base)) ++
    tlv 0xa1 (seq (directory (seq (permitted ++ blocked)))))
  let ca := critical 19 (h "30060101ff020100")
  let root := signedDER rootSeed (h "01") rootName rootName rootSPKI
    (ca ++ critical 30 (constraints (seq permitted)))
  let rollover := signedDER rootSeed (h "02") issuerName rootName nextSPKI ca
  let leaf := fun subject extensions =>
    signedDER nextSeed (h "03") issuerName subject rootSPKI extensions
  let san := fun entry => critical 17 (seq (tlv 0x82 "test.example".toUTF8 ++ directory entry))
  let prohibited := seq (rdn 3 12 "invalid\ufffd")
  for decode in [Certificate.decode, Certificate.decodePeer] do
    let anchor ← expectOk "directoryName constraints" (decode root)
    let intermediate ← expectOk "rollover" (decode rollover)
    check "self-issued with distinct retained name encodings"
      (intermediate.isSelfIssued && intermediate.tbsCertificate.subject.encoded == rootName &&
       intermediate.tbsCertificate.issuer.encoded == issuerName && issuerName != rootName)
    let validate := fun target => Chain.validate 1750000000 target #[intermediate] {anchors := #[anchor]}
    let invalid ← expectOk "prohibited name in signed DER"
      (decode (signedDER rootSeed (h "04") prohibited prohibited rootSPKI ca))
    check "failed DN preparation cannot establish an issuer link"
      (!invalid.isSelfIssued && (Chain.rankedIssuers invalid #[invalid]).isEmpty)
    let badBase ← expectOk "prohibited excluded subtree"
      (decode (signedDER rootSeed (h "05") rootName rootName rootSPKI
        (ca ++ critical 30 (seq (tlv 0xa1 (seq (directory prohibited)))))))
    let validLeaf ← expectOk "valid subject" (decode (leaf leafName .empty))
    expectError "invalid excluded subtree fails closed" (NameConstraints.check badBase #[validLeaf])
    for der in [leaf leafName (san (seq permitted)),
        leaf (seq permitted) .empty, leaf (seq .empty) (critical 17 (seq (directory leafName)))] do
      let target ← expectOk "permitted directory names" (decode der)
      let .ok path := validate target
        | throw (IO.userError "signed rollover or permitted directoryName rejected")
      check "rollover required under pathLen zero" (path.path == #[target, intermediate, anchor])
    let multiple := critical 17 (seq (directory leafName ++ directory excluded))
    let noncritical := seq (h "0603551d11" ++ tlv 4 (seq (directory excluded)))
    for (subject, extension, reason) in [(outside, .empty, "not permitted"),
        (prohibited, .empty, "invalid"), (leafName, san prohibited, "invalid"),
        (rootName, .empty, "not permitted"), (excluded, .empty, "excluded"),
        (leafName, san outside, "not permitted"), (leafName, san excluded, "excluded"),
        (leafName, multiple, "excluded"), (leafName, noncritical, "excluded")] do
      let target ← expectOk "valid but constrained directoryName" (decode (leaf subject extension))
      let .error (.nameConstraints 1 detail) := validate target
        | throw (IO.userError "directoryName constraint bypassed")
      check "directoryName rejection reason" (detail.contains "directoryName" && detail.contains reason)
    -- A NULL value is opaque for the private OID 1.2.3.4. It is invalid
    -- for organizationName, even inside a structurally correct Name.
    let unknown := seq (organization ++ tlv 0x31 (seq (h "06032a03040500")))
    let opaqueName ← expectOk "opaque directoryName attribute" (decode (leaf leafName (san unknown)))
    check "opaque attribute kept within permitted subtree" (validate opaqueName).isOk
    for invalid in [h "0500", h "30023100", leafName ++ h "0500",
        seq (rdn 10 5 ""), seq (rdn 11 12 ""), seq (rdn 4 22 "surname")] do
      expectError "malformed directoryName in mixed critical SAN" (decode (leaf leafName (san invalid)))
      expectError "malformed directoryName subtree" (PeerNames.parseConstraints (constraints invalid))

def main : IO Unit := do
  testPeerBounds
  testDirectoryStrings
  testDirectoryNames
  testTimes
  testPEMBundle
  testPSSPublicKeys
  let rsaDER ← testRSA
  let p256DER ← testP256
  let edDER ← testEd25519
  testMalformedCertificates rsaDER p256DER edDER
  IO.println "all X.509 certificate parser assertions passed"
