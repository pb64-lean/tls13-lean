module

public import TLS13.X509.DER
public import TLS13.X509.PEM
public import TLS13.X509.Time
public import TLS13.X509.PeerNames
public import TLS13.X509.PeerPolicies
public import HaclStar.ECDSA
import all TLS13.X509.OID

set_option backward.do.legacy true

public section

/-!
Schema-directed X.509 certificate parsing for the TLS verifier.

Every signed or identity-bearing structure retains its exact input encoding:
`Certificate.encoded`, `TBSCertificate.encoded`, and `Name.encoded` are slices
of the original DER, never reconstructions.
-/

namespace TLS13
namespace X509

namespace OID

def commonName : OID := { arcs := #[2, 5, 4, 3] }
def subjectKeyIdentifier : OID := { arcs := #[2, 5, 29, 14] }
def keyUsage : OID := { arcs := #[2, 5, 29, 15] }
def subjectAltName : OID := { arcs := #[2, 5, 29, 17] }
def basicConstraints : OID := { arcs := #[2, 5, 29, 19] }
def nameConstraints : OID := { arcs := #[2, 5, 29, 30] }
def certificatePolicies : OID := { arcs := #[2, 5, 29, 32] }
def policyMappings : OID := { arcs := #[2, 5, 29, 33] }
def policyConstraints : OID := { arcs := #[2, 5, 29, 36] }
def inhibitAnyPolicy : OID := { arcs := #[2, 5, 29, 54] }
def authorityKeyIdentifier : OID := { arcs := #[2, 5, 29, 35] }
def extendedKeyUsage : OID := { arcs := #[2, 5, 29, 37] }
def anyExtendedKeyUsage : OID := { arcs := #[2, 5, 29, 37, 0] }
def serverAuth : OID := { arcs := #[1, 3, 6, 1, 5, 5, 7, 3, 1] }
def clientAuth : OID := { arcs := #[1, 3, 6, 1, 5, 5, 7, 3, 2] }

def rsaEncryption : OID := { arcs := #[1, 2, 840, 113549, 1, 1, 1] }
def mgf1 : OID := { arcs := #[1, 2, 840, 113549, 1, 1, 8] }
def rsassaPss : OID := { arcs := #[1, 2, 840, 113549, 1, 1, 10] }
def sha256WithRSAEncryption : OID := { arcs := #[1, 2, 840, 113549, 1, 1, 11] }
def sha384WithRSAEncryption : OID := { arcs := #[1, 2, 840, 113549, 1, 1, 12] }
def sha512WithRSAEncryption : OID := { arcs := #[1, 2, 840, 113549, 1, 1, 13] }
def sha256 : OID := { arcs := #[2, 16, 840, 1, 101, 3, 4, 2, 1] }
def sha384 : OID := { arcs := #[2, 16, 840, 1, 101, 3, 4, 2, 2] }
def sha512 : OID := { arcs := #[2, 16, 840, 1, 101, 3, 4, 2, 3] }
def ecPublicKey : OID := { arcs := #[1, 2, 840, 10045, 2, 1] }
def prime256v1 : OID := { arcs := #[1, 2, 840, 10045, 3, 1, 7] }
def secp224r1 : OID := { arcs := #[1, 3, 132, 0, 33] }
def secp384r1 : OID := { arcs := #[1, 3, 132, 0, 34] }
def secp521r1 : OID := { arcs := #[1, 3, 132, 0, 35] }
def ecdsaWithSha256 : OID := { arcs := #[1, 2, 840, 10045, 4, 3, 2] }
def ecdsaWithSha384 : OID := { arcs := #[1, 2, 840, 10045, 4, 3, 3] }
def ecdsaWithSha512 : OID := { arcs := #[1, 2, 840, 10045, 4, 3, 4] }
def ed25519 : OID := { arcs := #[1, 3, 101, 112] }

end OID

/-- X.509's zero-based encoded versions, presented by their conventional
names. -/
inductive Version where
  | v1
  | v2
  | v3
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An AlgorithmIdentifier with its exact SEQUENCE retained. -/
structure AlgorithmIdentifier where
  oid : OID
  parameters : Option DER.TLV
  encoded : ByteArray
  deriving BEq, Inhabited

/-- One decoded ASN.1 BIT STRING. -/
structure BitString where
  bytes : ByteArray
  unusedBits : Nat
  deriving BEq, Inhabited

/-- One AttributeTypeAndValue from an X.500 Name. `value` retains the exact
typed DER value; `text` is populated for supported string encodings. -/
structure NameAttribute where
  oid : OID
  value : DER.TLV
  text : Option String
  deriving BEq, Inhabited


/-- Raw Go Name string bytes for application identity. T61String is deliberately
not UTF-8 normalized before policy lookup or parent-user construction. -/
def NameAttribute.peerTextBytes (attr : NameAttribute) : ByteArray :=
  if attr.value.tag == {tagClass := .universal, constructed := false, number := 20} then
    attr.value.contents
  else attr.text.map String.toUTF8 |>.getD .empty

structure RelativeDistinguishedName where
  attributes : Array NameAttribute
  deriving BEq, Inhabited

/-- Parsed Name plus the load-bearing byte-exact Name SEQUENCE. -/
structure Name where
  encoded : ByteArray
  rdns : Array RelativeDistinguishedName
  commonNames : Array String
  deriving BEq, Inhabited

structure Validity where
  notBefore : Timestamp
  notAfter : Timestamp
  deriving Repr, BEq, Inhabited

structure RSAPublicKey where
  modulus : Nat
  exponent : Nat
  deriving Repr, BEq, Inhabited

/-- Public-key algorithms supported by the TLS certificate verifier. -/
inductive PublicKey where
  | rsa (key : RSAPublicKey)
  | p224 (point : ByteArray)
  | p256 (point : ByteArray)
  | p384 (point : ByteArray)
  | p521 (point : ByteArray)
  | ed25519 (key : ByteArray)
  /-- Parsed non-leaf key family unsupported for TLS CertificateVerify. -/
  | unsupported
  deriving BEq, Inhabited

structure SubjectPublicKeyInfo where
  encoded : ByteArray
  algorithm : AlgorithmIdentifier
  key : PublicKey
  deriving BEq, Inhabited

structure SubjectAltName where
  dnsNames : Array String
  ipAddresses : Array ByteArray
  emailAddresses : Array String := #[]
  uris : Array String := #[]
  rawValue : ByteArray := .empty
  deriving BEq, Inhabited

structure BasicConstraints where
  ca : Bool
  pathLenConstraint : Option Nat
  deriving Repr, BEq, Inhabited

structure KeyUsage where
  digitalSignature : Bool := false
  contentCommitment : Bool := false
  keyEncipherment : Bool := false
  dataEncipherment : Bool := false
  keyAgreement : Bool := false
  keyCertSign : Bool := false
  cRLSign : Bool := false
  encipherOnly : Bool := false
  decipherOnly : Bool := false
  deriving Repr, BEq, Inhabited

/-- A parsed extension with its critical bit and exact Extension SEQUENCE. -/
structure ParsedExtension (α : Type) where
  critical : Bool
  value : α
  encoded : ByteArray
  deriving BEq, Inhabited

/-- An extension not interpreted by the certificate parser. Path validation
can reject an unhandled critical extension. -/
structure RawExtension where
  oid : OID
  critical : Bool
  valueDER : ByteArray
  encoded : ByteArray
  deriving BEq, Inhabited

structure Extensions where
  subjectAltName : Option (ParsedExtension SubjectAltName) := none
  basicConstraints : Option (ParsedExtension BasicConstraints) := none
  keyUsage : Option (ParsedExtension KeyUsage) := none
  extendedKeyUsage : Option (ParsedExtension (Array OID)) := none
  nameConstraints : Option PeerNames.Constraints := none
  policies : PeerPolicies.Data := {}
  subjectKeyIdentifier : Option ByteArray := none
  authorityKeyIdentifier : Option ByteArray := none
  unhandled : Array RawExtension := #[]
  /-- Both decoders retain every extension, including recognized ones, with
  its exact DER and critical bit. -/
  peerRaw : Array RawExtension := #[]
  deriving BEq, Inhabited

structure TBSCertificate where
  /-- Exact DER TLV signed by the certificate signature. -/
  encoded : ByteArray
  version : Version
  serialNumber : Nat
  signatureAlgorithm : AlgorithmIdentifier
  issuer : Name
  validity : Validity
  subject : Name
  subjectPublicKeyInfo : SubjectPublicKeyInfo
  issuerUniqueID : Option BitString
  subjectUniqueID : Option BitString
  extensions : Extensions
  deriving BEq, Inhabited

structure Certificate where
  encoded : ByteArray
  tbsCertificate : TBSCertificate
  signatureAlgorithm : AlgorithmIdentifier
  signature : ByteArray
  deriving BEq, Inhabited

namespace Certificate

/-- Self-issued is a name comparison, independent of who signed the certificate. -/
def isSelfIssued (certificate : Certificate) : Bool :=
  certificate.tbsCertificate.subject.encoded == certificate.tbsCertificate.issuer.encoded

/-- Generous RSA input bound: up to an 8192-bit modulus plus a sign octet. -/
def maxRsaModulusOctets : Nat := 1025

/-- Certificates in practice contain a few dozen extensions. This generous
bound also keeps duplicate-OID detection from becoming attacker-controlled
quadratic work on a maximum-sized TLS Certificate message. -/
def maxExtensions : Nat := 256

private def contextTag (number : Nat) (constructed : Bool) : DER.Tag :=
  { tagClass := .contextSpecific, constructed, number }

private def parseBoolean (value : DER.TLV) (context : String) : Except String Bool := do
  value.requireTag DER.Tag.boolean context
  if value.contents.size != 1 then
    throw s!"{context} BOOLEAN must contain exactly one octet"
  match value.contents.get! 0 with
  | 0x00 => pure false
  | 0xff => pure true
  | _ => throw s!"{context} BOOLEAN is not canonical DER"

private def checkIntegerEncoding (value : DER.TLV) (context : String) :
    Except String Unit := do
  value.requireTag DER.Tag.integer context
  if value.contents.isEmpty then
    throw s!"{context} INTEGER is empty"
  if value.contents.size > 1 then
    let first := value.contents.get! 0
    let second := value.contents.get! 1
    if first == 0x00 && second < 0x80 then
      throw s!"{context} INTEGER has redundant positive sign padding"
    if first == 0xff && second ≥ 0x80 then
      throw s!"{context} INTEGER has redundant negative sign padding"

private def parseNonnegativeInteger (value : DER.TLV) (context : String)
    (maxOctets : Nat) : Except String Nat := do
  checkIntegerEncoding value context
  if value.contents.size > maxOctets then
    throw s!"{context} INTEGER exceeds {maxOctets} octets"
  if value.contents.get! 0 ≥ 0x80 then
    throw s!"{context} INTEGER is negative"
  let mut result := 0
  for octet in value.contents do
    result := (result <<< 8) ||| octet.toNat
  pure result

private def parseBitStringContents (contents : ByteArray) (context : String) :
    Except String BitString := do
  if contents.isEmpty then
    throw s!"{context} BIT STRING has no unused-bit count"
  let unusedBits := (contents.get! 0).toNat
  if unusedBits > 7 then
    throw s!"{context} BIT STRING has invalid unused-bit count {unusedBits}"
  let bytes := contents.extract 1 contents.size
  if bytes.isEmpty then
    if unusedBits != 0 then
      throw s!"{context} empty BIT STRING has nonzero unused-bit count"
  else if unusedBits > 0 then
    let mask := UInt8.ofNat ((1 <<< unusedBits) - 1)
    if (bytes.get! (bytes.size - 1) &&& mask) != 0 then
      throw s!"{context} BIT STRING has nonzero padding bits"
  pure { bytes, unusedBits }

private def parseBitString (value : DER.TLV) (context : String) :
    Except String BitString := do
  value.requireTag DER.Tag.bitString context
  parseBitStringContents value.contents context

private def requireOctetAligned (bits : BitString) (context : String) :
    Except String ByteArray := do
  if bits.unusedBits != 0 then
    throw s!"{context} BIT STRING is not octet-aligned"
  pure bits.bytes

private def parseNull (value : DER.TLV) (context : String) : Except String Unit := do
  value.requireTag DER.Tag.null context
  unless value.contents.isEmpty do
    throw s!"{context} NULL must have empty contents"

private def decodeAscii (bytes : ByteArray) (context : String) : Except String String := do
  for octet in bytes do
    if octet > 0x7f then
      throw s!"{context} is not IA5/ASCII"
  pure (String.fromUTF8! bytes)

private def isPrintableStringOctet (octet : UInt8) : Bool :=
  (octet ≥ 0x41 && octet ≤ 0x5a) ||
  (octet ≥ 0x61 && octet ≤ 0x7a) ||
  (octet ≥ 0x30 && octet ≤ 0x39) ||
  octet == 0x20 || octet == 0x27 || octet == 0x28 || octet == 0x29 ||
  octet == 0x2b || octet == 0x2c || octet == 0x2d || octet == 0x2e ||
  octet == 0x2f || octet == 0x3a || octet == 0x3d || octet == 0x3f

private def decodePrintableString (bytes : ByteArray) : Except String String := do
  for octet in bytes do
    unless isPrintableStringOctet octet do
      throw "Name PrintableString contains a forbidden character"
  pure (String.fromUTF8! bytes)

private def validUnicodeScalar (codepoint : Nat) : Bool :=
  codepoint ≤ 0x10ffff && !(codepoint ≥ 0xd800 && codepoint ≤ 0xdfff)

private def decodeBmpString (bytes : ByteArray) : Except String String := do
  if bytes.size % 2 != 0 then
    throw "Name BMPString has odd length"
  let mut result := ""
  for index in [0:bytes.size / 2] do
    let offset := index * 2
    let codepoint := (bytes.get! offset).toNat <<< 8 ||| (bytes.get! (offset + 1)).toNat
    unless validUnicodeScalar codepoint do
      throw "Name BMPString contains an invalid Unicode scalar"
    result := result.push (Char.ofNat codepoint)
  pure result

private def decodeUniversalString (bytes : ByteArray) : Except String String := do
  if bytes.size % 4 != 0 then
    throw "Name UniversalString length is not a multiple of four"
  let mut result := ""
  for index in [0:bytes.size / 4] do
    let offset := index * 4
    let codepoint :=
      (bytes.get! offset).toNat <<< 24 |||
      (bytes.get! (offset + 1)).toNat <<< 16 |||
      (bytes.get! (offset + 2)).toNat <<< 8 |||
      (bytes.get! (offset + 3)).toNat
    unless validUnicodeScalar codepoint do
      throw "Name UniversalString contains an invalid Unicode scalar"
    result := result.push (Char.ofNat codepoint)
  pure result

private def decodeNameText (value : DER.TLV) : Except String (Option String) := do
  if value.tag.tagClass != .universal || value.tag.constructed then
    return none
  match value.tag.number with
  | 12 =>
    let some text := String.fromUTF8? value.contents
      | throw "Name UTF8String contains malformed UTF-8"
    pure (some text)
  | 19 => pure (some (← decodePrintableString value.contents))
  | 22 => pure (some (← decodeAscii value.contents "Name IA5String"))
  | 28 => pure (some (← decodeUniversalString value.contents))
  | 30 => pure (some (← decodeBmpString value.contents))
  | _ => pure none

private def byteArrayLess (left right : ByteArray) : Bool := Id.run do
  let common := min left.size right.size
  for index in [0:common] do
    let a := left.get! index
    let b := right.get! index
    if a < b then return true
    if a > b then return false
  return left.size < right.size

private def parseAlgorithmIdentifier (value : DER.TLV) :
    Except String AlgorithmIdentifier := do
  value.requireTag DER.Tag.sequence "AlgorithmIdentifier"
  let (oidValue, reader) ← value.reader.readTLV
  let oid ← oidValue.asOID
  let (parameters, reader) ←
    if reader.atEnd then
      pure (none, reader)
    else
      let (parameter, reader) ← reader.readTLV
      pure (some parameter, reader)
  reader.requireEnd "AlgorithmIdentifier"
  pure { oid, parameters, encoded := value.encoded }

private def validateSignatureAlgorithm (algorithm : AlgorithmIdentifier) :
    Except String Unit := do
  if algorithm.oid == OID.ecdsaWithSha256 || algorithm.oid == OID.ecdsaWithSha384 ||
      algorithm.oid == OID.ecdsaWithSha512 then
    if algorithm.parameters.isSome then
      let name := if algorithm.oid == OID.ecdsaWithSha256 then "ecdsa-with-SHA256"
        else if algorithm.oid == OID.ecdsaWithSha384 then "ecdsa-with-SHA384" else "ecdsa-with-SHA512"
      throw s!"{name} AlgorithmIdentifier parameters must be absent"
  else if algorithm.oid == OID.ed25519 then
    if algorithm.parameters.isSome then
      throw "Ed25519 signature AlgorithmIdentifier parameters must be absent"
  else if algorithm.oid == OID.sha256WithRSAEncryption ||
      algorithm.oid == OID.sha384WithRSAEncryption || algorithm.oid == OID.sha512WithRSAEncryption then
    match algorithm.parameters with
    | some parameters =>
      parseNull parameters "RSA PKCS#1 v1.5 signature parameters"
    | none => pure ()

private def parseNameAttribute (value : DER.TLV) : Except String NameAttribute := do
  value.requireTag DER.Tag.sequence "AttributeTypeAndValue"
  let (oidValue, reader) ← value.reader.readTLV
  let oid ← oidValue.asOID
  let (attributeValue, reader) ← reader.readTLV
  reader.requireEnd "AttributeTypeAndValue"
  let text ← decodeNameText attributeValue
  pure { oid, value := attributeValue, text }

private def parseName (value : DER.TLV) : Except String Name := do
  value.requireTag DER.Tag.sequence "Name"
  let mut reader := value.reader
  let mut rdns := #[]
  let mut commonNames := #[]
  while !reader.atEnd do
    let (rdnValue, next) ← reader.readTLV
    rdnValue.requireTag DER.Tag.set "RelativeDistinguishedName"
    let mut attributeReader := rdnValue.reader
    if attributeReader.atEnd then
      throw "RelativeDistinguishedName SET must not be empty"
    let mut attributes := #[]
    let mut previousEncoding : Option ByteArray := none
    while !attributeReader.atEnd do
      let (attributeValue, nextAttribute) ← attributeReader.readTLV
      match previousEncoding with
      | some previous =>
        if byteArrayLess attributeValue.encoded previous then
          throw "RelativeDistinguishedName SET is not in DER lexicographic order"
      | none => pure ()
      let parsedAttribute ← parseNameAttribute attributeValue
      if parsedAttribute.oid == OID.commonName then
        let tag := parsedAttribute.value.tag
        unless tag.tagClass == .universal && !tag.constructed &&
            (tag.number == 12 || tag.number == 19 || tag.number == 20 ||
              tag.number == 28 || tag.number == 30) do
          throw "commonName must use a DirectoryString encoding"
        let some text := parsedAttribute.text
          | throw "commonName uses an unsupported DirectoryString encoding"
        -- Existing CA names can exceed the DirectoryString issuance limit.
        -- Preserve their full value and exact DER for issuer matching.
        if text.isEmpty then throw "commonName must not be empty"
        commonNames := commonNames.push text
      attributes := attributes.push parsedAttribute
      previousEncoding := some attributeValue.encoded
      attributeReader := nextAttribute
    rdns := rdns.push { attributes }
    reader := next
  pure { encoded := value.encoded, rdns, commonNames }

private def parseValidity (value : DER.TLV) : Except String Validity := do
  value.requireTag DER.Tag.sequence "Validity"
  let (notBeforeValue, reader) ← value.reader.readTLV
  let (notAfterValue, reader) ← reader.readTLV
  reader.requireEnd "Validity"
  pure {
    notBefore := ← Time.parse notBeforeValue
    notAfter := ← Time.parse notAfterValue
  }

private def parseRsaPublicKey (bytes : ByteArray) : Except String RSAPublicKey := do
  let value ← DER.decode bytes
  value.requireTag DER.Tag.sequence "RSAPublicKey"
  let (modulusValue, reader) ← value.reader.readTLV
  let (exponentValue, reader) ← reader.readTLV
  reader.requireEnd "RSAPublicKey"
  let modulus ←
    parseNonnegativeInteger modulusValue "RSA modulus" maxRsaModulusOctets
  let exponent ← parseNonnegativeInteger exponentValue "RSA public exponent" 8
  if modulus == 0 then
    throw "RSA modulus must be positive"
  if exponent < 3 || exponent % 2 == 0 then
    throw "RSA public exponent must be an odd integer at least 3"
  pure { modulus, exponent }

/-- Both decoders retain the PSS restrictions in the original SPKI algorithm.
Signature verification enforces them for the selected signature scheme. -/
private def parsePSSPublicKey (algorithm : AlgorithmIdentifier) (keyBytes : ByteArray) :
    Except String PublicKey := do
  if let some parameters := algorithm.parameters then
    parameters.requireTag DER.Tag.sequence "RSASSA-PSS public-key parameters"
  pure (.rsa (← parseRsaPublicKey keyBytes))

/-- Decode the named-curve EC point used by the SPKI parser. This checks the
wire representation; curve membership is checked by the cryptographic operation. -/
def parseECPublicKey (curve : OID) (keyBytes : ByteArray) : Except String PublicKey := do
  let named : HaclStar.ECDSA.Curve ←
    if curve == OID.secp224r1 then pure .p224
    else if curve == OID.prime256v1 then pure .p256
    else if curve == OID.secp384r1 then pure .p384
    else if curve == OID.secp521r1 then pure .p521
    else throw s!"unsupported EC named curve {curve}"
  unless HaclStar.ECDSA.validPointShape named keyBytes do
    throw s!"{named.name} public key must be a {named.pointBytes}-byte uncompressed point"
  pure (match named with
    | .p224 => .p224 keyBytes
    | .p256 => .p256 keyBytes
    | .p384 => .p384 keyBytes
    | .p521 => .p521 keyBytes)

theorem parseECPublicKey_p224 (bytes : ByteArray) :
    parseECPublicKey OID.secp224r1 bytes = .ok (.p224 bytes) ↔
      HaclStar.ECDSA.validPointShape .p224 bytes = true := by
  have same : (OID.secp224r1 == OID.secp224r1) = true := by decide
  simp only [parseECPublicKey, same, ite_true, pure_bind]
  split
  · constructor
    · intro _; assumption
    · intro _; rfl
  · constructor
    · intro impossible; cases impossible
    · intro valid; contradiction

private def parseSubjectPublicKeyInfo (value : DER.TLV) :
    Except String SubjectPublicKeyInfo := do
  value.requireTag DER.Tag.sequence "SubjectPublicKeyInfo"
  let (algorithmValue, reader) ← value.reader.readTLV
  let algorithm ← parseAlgorithmIdentifier algorithmValue
  let (keyValue, reader) ← reader.readTLV
  reader.requireEnd "SubjectPublicKeyInfo"
  let keyBits ← parseBitString keyValue "subjectPublicKey"
  let keyBytes ← requireOctetAligned keyBits "subjectPublicKey"
  let key ←
    if algorithm.oid == OID.rsaEncryption then
      let some parameters := algorithm.parameters
        | throw "rsaEncryption parameters must be NULL"
      parseNull parameters "rsaEncryption parameters"
      pure (.rsa (← parseRsaPublicKey keyBytes))
    else if algorithm.oid == OID.rsassaPss then
      parsePSSPublicKey algorithm keyBytes
    else if algorithm.oid == OID.ecPublicKey then
      let some parameters := algorithm.parameters
        | throw "id-ecPublicKey parameters must name a curve"
      let curve ← parameters.asOID
      parseECPublicKey curve keyBytes
    else if algorithm.oid == OID.ed25519 then
      if algorithm.parameters.isSome then
        throw "Ed25519 AlgorithmIdentifier parameters must be absent"
      unless keyBytes.size == 32 do
        throw s!"Ed25519 public key must contain exactly 32 bytes (got {keyBytes.size})"
      pure (.ed25519 keyBytes)
    else
      throw s!"unsupported SubjectPublicKeyInfo algorithm {algorithm.oid}"
  pure { encoded := value.encoded, algorithm, key }

private def parseSubjectAltName (extension : RawExtension) :
    Except String (ParsedExtension SubjectAltName) := do
  let value ← DER.decode extension.valueDER
  value.requireTag DER.Tag.sequence "subjectAltName"
  let mut reader := value.reader
  if reader.atEnd then
    throw "subjectAltName GeneralNames must not be empty"
  let mut dnsNames := #[]
  let mut ipAddresses := #[]
  let mut emailAddresses := #[]
  let mut uris := #[]
  while !reader.atEnd do
    let (generalName, next) ← reader.readTLV
    unless generalName.tag.tagClass == .contextSpecific && generalName.tag.number ≤ 8 do
      throw "subjectAltName contains an invalid GeneralName tag"
    let shouldBeConstructed :=
      generalName.tag.number == 0 || generalName.tag.number == 3 ||
        generalName.tag.number == 4 || generalName.tag.number == 5
    unless generalName.tag.constructed == shouldBeConstructed do
      throw "subjectAltName GeneralName has the wrong primitive/constructed form"
    if generalName.tag.constructed then
      -- Even choices that are not interpreted still have to contain DER, not
      -- an opaque BER island hidden inside the surrounding certificate.
      let _ ← DER.decodeAll generalName.contents
    if generalName.tag.number == 2 then
      if generalName.contents.isEmpty then
        throw "subjectAltName dNSName must not be empty"
      let dnsName ← decodeAscii generalName.contents "subjectAltName dNSName"
      if generalName.contents.foldl (fun found octet => found || octet == 0) false then
        throw "subjectAltName dNSName contains NUL"
      unless PeerNames.domainValid dnsName do throw "x509: SAN dNSName is malformed"
      dnsNames := dnsNames.push dnsName
    else if generalName.tag.number == 7 then
      unless generalName.contents.size == 4 || generalName.contents.size == 16 do
        throw "subjectAltName iPAddress must contain 4 or 16 bytes"
      ipAddresses := ipAddresses.push generalName.contents
    else if generalName.tag.number == 1 || generalName.tag.number == 6 then
      if generalName.contents.isEmpty then
        throw "subjectAltName IA5String GeneralName must not be empty"
      let text ← decodeAscii generalName.contents "subjectAltName IA5String GeneralName"
      if generalName.tag.number == 1 then
        let some mailbox := PeerNames.mailbox? text | throw "x509: SAN rfc822Name is malformed"
        unless PeerNames.domainValid mailbox.domain do throw "x509: SAN rfc822Name is malformed"
        emailAddresses := emailAddresses.push text
      else
        let parsed ← (PeerURI.parse generalName.contents).mapError (fun error =>
          s!"x509: cannot parse URI {PeerNames.quote text}: {PeerNames.decodeUTF8Replacing error.message}")
        unless parsed.host.isEmpty || PeerNames.domainValidBytes parsed.host do
          throw s!"x509: cannot parse URI {PeerNames.quote text}: %!s(<nil>)"
        uris := uris.push text
    else if generalName.tag.number == 8 then
      let _ ← OID.decodeContents generalName.contents
    reader := next
  pure {
    critical := extension.critical
    value := { dnsNames, ipAddresses, emailAddresses, uris, rawValue := extension.valueDER }
    encoded := extension.encoded
  }

private def parseBasicConstraints (extension : RawExtension) :
    Except String (ParsedExtension BasicConstraints) := do
  let value ← DER.decode extension.valueDER
  value.requireTag DER.Tag.sequence "BasicConstraints"
  let mut reader := value.reader
  let mut ca := false
  if !reader.atEnd then
    let (first, next) ← reader.readTLV
    if first.tag == DER.Tag.boolean then
      ca ← parseBoolean first "BasicConstraints.cA"
      if !ca then
        throw "BasicConstraints.cA DEFAULT FALSE must be omitted in DER"
      reader := next
  let mut pathLenConstraint : Option Nat := none
  if !reader.atEnd then
    let (pathLen, next) ← reader.readTLV
    pathLenConstraint := some
      (← parseNonnegativeInteger pathLen "BasicConstraints.pathLenConstraint" 8)
    reader := next
  reader.requireEnd "BasicConstraints"
  if pathLenConstraint.isSome && !ca then
    throw "BasicConstraints.pathLenConstraint requires cA TRUE"
  pure {
    critical := extension.critical
    value := { ca, pathLenConstraint }
    encoded := extension.encoded
  }

private def keyUsageBit (bytes : ByteArray) (bit : Nat) : Bool :=
  let byteIndex := bit / 8
  byteIndex < bytes.size &&
    (bytes.get! byteIndex &&& (0x80 >>> UInt8.ofNat (bit % 8))) != 0

private def parseKeyUsage (extension : RawExtension) :
    Except String (ParsedExtension KeyUsage) := do
  let value ← DER.decode extension.valueDER
  let bits ← parseBitString value "KeyUsage"
  if bits.bytes.isEmpty then
    throw "KeyUsage must assert at least one bit"
  let lastOctet := bits.bytes.get! (bits.bytes.size - 1)
  -- DER removes every trailing zero from a named-bit list. The lowest
  -- significant bit in the final octet must therefore be asserted; checking
  -- only for an all-zero final octet would still accept redundant zero bits.
  let finalBitMask := UInt8.ofNat (1 <<< bits.unusedBits)
  if (lastOctet &&& finalBitMask) == 0 then
    throw "KeyUsage NamedBitList has non-minimal trailing zero bits"
  let significantBits := bits.bytes.size * 8 - bits.unusedBits
  if significantBits > 9 then
    throw "KeyUsage asserts an undefined bit"
  let usage : KeyUsage := {
    digitalSignature := keyUsageBit bits.bytes 0
    contentCommitment := keyUsageBit bits.bytes 1
    keyEncipherment := keyUsageBit bits.bytes 2
    dataEncipherment := keyUsageBit bits.bytes 3
    keyAgreement := keyUsageBit bits.bytes 4
    keyCertSign := keyUsageBit bits.bytes 5
    cRLSign := keyUsageBit bits.bytes 6
    encipherOnly := keyUsageBit bits.bytes 7
    decipherOnly := keyUsageBit bits.bytes 8
  }
  if (usage.encipherOnly || usage.decipherOnly) && !usage.keyAgreement then
    throw "KeyUsage encipherOnly/decipherOnly requires keyAgreement"
  pure {
    critical := extension.critical
    value := usage
    encoded := extension.encoded
  }

private def parseRawExtension (value : DER.TLV) : Except String RawExtension := do
  value.requireTag DER.Tag.sequence "Extension"
  let (oidValue, reader) ← value.reader.readTLV
  let oid ← oidValue.asOID
  let mut reader := reader
  let mut critical := false
  if !reader.atEnd then
    let (candidate, next) ← reader.readTLV
    if candidate.tag == DER.Tag.boolean then
      critical ← parseBoolean candidate "Extension.critical"
      if !critical then
        throw "Extension.critical DEFAULT FALSE must be omitted in DER"
      reader := next
  let (extensionValue, finalReader) ← reader.readTLV
  extensionValue.requireTag DER.Tag.octetString "Extension.extnValue"
  finalReader.requireEnd "Extension"
  pure {
    oid
    critical
    valueDER := extensionValue.contents
    encoded := value.encoded
  }

/-- Strict, bounded RFC 5280 ExtendedKeyUsage decoding. Unknown purposes are
retained; an application must explicitly permit its own purpose. -/
private def parseExtendedKeyUsage (extension : RawExtension) :
    Except String (ParsedExtension (Array OID)) := do
  let value ← DER.decode extension.valueDER
  value.requireTag DER.Tag.sequence "ExtendedKeyUsage"
  let values ← DER.decodeAll value.contents
  if values.isEmpty || values.size > 128 then
    throw "ExtendedKeyUsage must contain between 1 and 128 purposes"
  let mut purposes := #[]
  for value in values do
    value.requireTag DER.Tag.objectIdentifier "ExtendedKeyUsage purpose"
    let purpose ← OID.decodeContents value.contents
    if purposes.contains purpose then
      throw "duplicate ExtendedKeyUsage purpose"
    purposes := purposes.push purpose
  pure { critical := extension.critical, value := purposes, encoded := extension.encoded }

/-- The keyIdentifier is optional when the authority is identified by
certificate issuer and serial. Keep those fields in the raw extension. -/
private def parseAuthorityKeyIdentifier (value : DER.TLV) : Except String (Option ByteArray) := do
  value.requireTag DER.Tag.sequence "AuthorityKeyIdentifier"
  let mut fields := value.reader
  let mut key := none
  if !fields.atEnd then
    let (field, next) ← fields.readTLV
    if field.tag == contextTag 0 false then
      key := some field.contents
      fields := next
  if !fields.atEnd then
    let (issuer, next) ← fields.readTLV
    issuer.requireTag (contextTag 1 true) "authorityCertIssuer"
    let names ← DER.decodeAll issuer.contents
    if names.isEmpty then throw "authorityCertIssuer must not be empty"
    let (serial, next) ← next.readTLV
    serial.requireTag (contextTag 2 false) "authorityCertSerialNumber"
    checkIntegerEncoding {serial with tag := DER.Tag.integer} "authorityCertSerialNumber"
    next.requireEnd "AuthorityKeyIdentifier"
  return key

/-- The two certificate profiles share a single decoder for every path
constraint, key identifier and name that can be checked against a subtree.
Unsupported critical name forms stay in the rejection set. -/
private def parsePathExtension (result : Extensions) (extension : RawExtension) :
    Except String Extensions := do
  let unhandled := result.unhandled.push extension
  if extension.oid == OID.subjectAltName then
    let san ← parseSubjectAltName extension
    let names := san.value
    let unsupported := names.dnsNames.isEmpty && names.ipAddresses.isEmpty &&
      names.emailAddresses.isEmpty && names.uris.isEmpty
    return {result with
      subjectAltName := some san
      unhandled := if unsupported then unhandled else result.unhandled}
  else if extension.oid == OID.subjectKeyIdentifier then
    if extension.critical then throw "x509: subject key identifier incorrectly marked critical"
    let value ← DER.decode extension.valueDER
    value.requireTag DER.Tag.octetString "SubjectKeyIdentifier"
    return {result with subjectKeyIdentifier := some value.contents}
  else if extension.oid == OID.authorityKeyIdentifier then
    if extension.critical then throw "x509: authority key identifier incorrectly marked critical"
    let key ← parseAuthorityKeyIdentifier (← DER.decode extension.valueDER)
    return {result with authorityKeyIdentifier := key}
  else if extension.oid == OID.nameConstraints then
    let constraints ← PeerNames.parseConstraints extension.valueDER
    return {result with
      nameConstraints := some constraints
      unhandled := if constraints.unhandled then unhandled else result.unhandled}
  else if extension.oid == OID.certificatePolicies || extension.oid == OID.policyMappings ||
      extension.oid == OID.policyConstraints || extension.oid == OID.inhibitAnyPolicy then
    let policies ← PeerPolicies.parseExtension result.policies extension.oid extension.valueDER
      extension.critical
    return {result with policies}
  else
    return {result with unhandled}

private def parseExtensions (value : DER.TLV) : Except String Extensions := do
  value.requireTag DER.Tag.sequence "Extensions"
  let mut reader := value.reader
  if reader.atEnd then
    throw "Extensions SEQUENCE must not be empty"
  let mut result : Extensions := {}
  while !reader.atEnd do
    if result.peerRaw.size ≥ maxExtensions then
      throw s!"certificate contains more than {maxExtensions} extensions"
    let (extensionValue, next) ← reader.readTLV
    let extension ← parseRawExtension extensionValue
    if result.peerRaw.any (fun prior => prior.oid == extension.oid) then
      throw s!"duplicate X.509 extension {extension.oid}"
    result := {result with peerRaw := result.peerRaw.push extension}
    if extension.oid == OID.basicConstraints then
      result := { result with basicConstraints := some (← parseBasicConstraints extension) }
    else if extension.oid == OID.keyUsage then
      result := { result with keyUsage := some (← parseKeyUsage extension) }
    else if extension.oid == OID.extendedKeyUsage then
      result := { result with extendedKeyUsage := some (← parseExtendedKeyUsage extension) }
    else
      result ← parsePathExtension result extension
    reader := next
  pure result

private def parseVersion (value : DER.TLV) : Except String Version := do
  value.requireTag (contextTag 0 true) "TBSCertificate.version"
  let (integer, reader) ← value.reader.readTLV
  reader.requireEnd "TBSCertificate.version"
  let encoded ← parseNonnegativeInteger integer "TBSCertificate.version" 1
  match encoded with
  | 0 => throw "explicit v1 DEFAULT version must be omitted in DER"
  | 1 => pure .v2
  | 2 => pure .v3
  | _ => throw s!"unsupported X.509 version value {encoded}"

private def parseUniqueID (value : DER.TLV) (number : Nat) (context : String) :
    Except String BitString := do
  value.requireTag (contextTag number false) context
  parseBitStringContents value.contents context

/-- Read the explicit `[0]` version field, when present, along with the TLV
holding the serial number and the cursor after both. The do-chain in
`parseTBSCertificate` is kept linear (no `mut`, branches factored into
helpers) so `parseTBSCertificate_encoded` below can peel it one bind at a
time. -/
private def readVersionAndSerial (first : DER.TLV) (reader : DER.Reader) :
    Except String (Version × DER.TLV × DER.Reader) := do
  if first.tag == contextTag 0 true then
    let version ← parseVersion first
    let (serial, next) ← reader.readTLV
    pure (version, serial, next)
  else
    pure (.v1, first, reader)

private def parseTBSCertificate (value : DER.TLV) : Except String TBSCertificate := do
  value.requireTag DER.Tag.sequence "TBSCertificate"
  let (first, afterFirst) ← value.reader.readTLV
  let (version, current, afterSerial) ← readVersionAndSerial first afterFirst
  -- A positive 160-bit magnitude needs one extra sign byte when its top
  -- bit is set. checkIntegerEncoding rejects redundant zero padding.
  let serialNumber ← parseNonnegativeInteger current "CertificateSerialNumber"
    (if current.contents[0]? == some 0 then 21 else 20)
  if serialNumber == 0 then
    throw "CertificateSerialNumber must be positive"

  let (signatureValue, afterSignature) ← afterSerial.readTLV
  let signatureAlgorithm ← parseAlgorithmIdentifier signatureValue
  let (issuerValue, afterIssuer) ← afterSignature.readTLV
  let issuer ← parseName issuerValue
  if issuer.rdns.isEmpty then
    throw "certificate issuer Name must not be empty"
  let (validityValue, afterValidity) ← afterIssuer.readTLV
  let validity ← parseValidity validityValue
  let (subjectValue, afterSubject) ← afterValidity.readTLV
  let subject ← parseName subjectValue
  let (spkiValue, afterSPKI) ← afterSubject.readTLV
  let subjectPublicKeyInfo ← parseSubjectPublicKeyInfo spkiValue

  let mut reader := afterSPKI
  let mut issuerUniqueID : Option BitString := none
  let mut subjectUniqueID : Option BitString := none
  let mut extensions : Extensions := {}
  let mut lastOptionalTag := 0
  while !reader.atEnd do
    let (optional, next) ← reader.readTLV
    unless optional.tag.tagClass == .contextSpecific &&
        optional.tag.number ≥ 1 && optional.tag.number ≤ 3 do
      throw "TBSCertificate contains an unexpected trailing field"
    if optional.tag.number ≤ lastOptionalTag then
      throw "TBSCertificate optional fields are duplicated or out of order"
    lastOptionalTag := optional.tag.number
    match optional.tag.number with
    | 1 =>
      if version == .v1 then
        throw "issuerUniqueID is not permitted in an X.509 v1 certificate"
      issuerUniqueID := some (← parseUniqueID optional 1 "issuerUniqueID")
    | 2 =>
      if version == .v1 then
        throw "subjectUniqueID is not permitted in an X.509 v1 certificate"
      subjectUniqueID := some (← parseUniqueID optional 2 "subjectUniqueID")
    | 3 =>
      unless version == .v3 do
        throw "extensions require an X.509 v3 certificate"
      optional.requireTag (contextTag 3 true) "TBSCertificate.extensions"
      let (extensionSequence, explicitReader) ← optional.reader.readTLV
      explicitReader.requireEnd "TBSCertificate.extensions"
      extensions ← parseExtensions extensionSequence
    | _ => throw "unreachable TBSCertificate optional field"
    reader := next

  if subject.rdns.isEmpty then
    match extensions.subjectAltName with
    | some san =>
      unless san.critical do
        throw "an empty subject Name requires a critical subjectAltName"
    | none => throw "an empty subject Name requires subjectAltName"

  pure {
    encoded := value.encoded
    version
    serialNumber
    signatureAlgorithm
    issuer
    validity
    subject
    subjectPublicKeyInfo
    issuerUniqueID
    subjectUniqueID
    extensions
  }

/-- Decode exactly one DER Certificate. -/
def decode (bytes : ByteArray) : Except String Certificate := do
  let certificateValue ← DER.decode bytes
  certificateValue.requireTag DER.Tag.sequence "Certificate"
  let (tbsValue, reader) ← certificateValue.reader.readTLV
  let tbsCertificate ← parseTBSCertificate tbsValue
  let (algorithmValue, reader) ← reader.readTLV
  let signatureAlgorithm ← parseAlgorithmIdentifier algorithmValue
  let (signatureValue, reader) ← reader.readTLV
  reader.requireEnd "Certificate"
  unless signatureAlgorithm.encoded == tbsCertificate.signatureAlgorithm.encoded do
    throw "Certificate signatureAlgorithm does not match TBSCertificate.signature"
  validateSignatureAlgorithm signatureAlgorithm
  let signatureBits ← parseBitString signatureValue "Certificate.signatureValue"
  let signature ← requireOctetAligned signatureBits "Certificate.signatureValue"
  if signature.isEmpty then
    throw "Certificate.signatureValue must not be empty"
  pure {
    encoded := certificateValue.encoded
    tbsCertificate
    signatureAlgorithm
    signature
  }

/-- Parse names as the receiving X.509 parser does: empty/long common names,
empty RDNs, and source-order sets are permitted. Every attribute is a supported
ASN.1 string, irrespective of its OID. The original TLV remains retained. -/
private def parsePeerName (value : DER.TLV) : Except String Name := do
  value.requireTag DER.Tag.sequence "Name"
  let mut reader := value.reader
  let mut rdns := #[]
  let mut commonNames := #[]
  while !reader.atEnd do
    let (rdn, next) ← reader.readTLV
    rdn.requireTag DER.Tag.set "RelativeDistinguishedName"
    let mut cursor := rdn.reader
    let mut attributes := #[]
    while !cursor.atEnd do
      let (attributeValue, rest) ← cursor.readTLV
      attributeValue.requireTag DER.Tag.sequence "AttributeTypeAndValue"
      let (oidValue, fields) ← attributeValue.reader.readTLV
      let oid ← oidValue.asOID
      let (textValue, _) ← fields.readTLV
      unless textValue.tag.tagClass == .universal && !textValue.tag.constructed do
        throw "unsupported Name string type"
      let text ← match textValue.tag.number with
        | 20 => pure (PeerNames.decodeUTF8Replacing textValue.contents)
        | 19 => do
          for octet in textValue.contents do
            unless isPrintableStringOctet octet || octet == 42 || octet == 38 do
              throw "invalid PrintableString"
          pure (String.fromUTF8! textValue.contents)
        | 18 => do
          for octet in textValue.contents do
            unless (octet ≥ 48 && octet ≤ 57) || octet == 32 do
              throw "invalid NumericString"
          pure (String.fromUTF8! textValue.contents)
        | 30 => do
          let bytes := textValue.contents
          unless bytes.size % 2 == 0 do throw "invalid BMPString"
          let length := if bytes.size ≥ 2 && bytes.get! (bytes.size-1) == 0 &&
              bytes.get! (bytes.size-2) == 0 then bytes.size-2 else bytes.size
          let mut output := ""
          let mut index := 0
          while index < length do
            let unit := (bytes.get! index).toNat * 256 + (bytes.get! (index+1)).toNat
            index := index + 2
            if unit ≥ 0xd800 && unit ≤ 0xdbff && index < length then
              let nextUnit := (bytes.get! index).toNat * 256 + (bytes.get! (index+1)).toNat
              if nextUnit ≥ 0xdc00 && nextUnit ≤ 0xdfff then
                output := output.push (Char.ofNat (0x10000 + (unit-0xd800)*1024 + nextUnit-0xdc00))
                index := index + 2
              else output := output.push '�'
            else if unit ≥ 0xd800 && unit ≤ 0xdfff then output := output.push '�'
            else output := output.push (Char.ofNat unit)
          pure output
        | 12 | 22 => do
          let some text ← decodeNameText textValue | throw "invalid Name string"
          pure text
        | _ => throw "unsupported Name string type"
      if oid == OID.commonName then commonNames := commonNames.push text
      attributes := attributes.push {oid, value := textValue, text := some text}
      cursor := rest
    rdns := rdns.push {attributes}
    reader := next
  pure {encoded := value.encoded, rdns, commonNames}

/-- ASN.1 BIT STRING.RightAlign, retaining non-octet-aligned encodings accepted
by the receiving certificate parser. -/
private def rightAlign (bits : BitString) : ByteArray := Id.run do
  if bits.unusedBits == 0 then return bits.bytes
  let mut output := ByteArray.empty
  let mut previous : UInt8 := 0
  for octet in bits.bytes do
    output := output.push ((previous <<< UInt8.ofNat (8-bits.unusedBits)) |||
      (octet >>> UInt8.ofNat bits.unusedBits))
    previous := octet
  return output

private def parsePeerRSA (bytes : ByteArray) : Except String RSAPublicKey := do
  let (value, _) ← ({bytes} : DER.Reader).readTLV
  value.requireTag DER.Tag.sequence "RSAPublicKey"
  let (n, reader) ← value.reader.readTLV
  let (e, _) ← reader.readTLV
  let modulus ← parseNonnegativeInteger n "RSA modulus" bytes.size
  let exponent ← parseNonnegativeInteger e "RSA public exponent" 8
  unless modulus > 0 && exponent > 0 && exponent ≤ 0x7fffffffffffffff do
    throw "RSA modulus/exponent must be positive; exponent must fit a signed machine word"
  pure {modulus, exponent}

private def validatePeerAIA (extension : RawExtension) : Except String Unit := do
  let (value, _) ← ({bytes := extension.valueDER} : DER.Reader).readTLV
  value.requireTag DER.Tag.sequence "x509: invalid authority info access"
  let mut reader := value.reader
  while !reader.atEnd do
    let (entry, next) ← reader.readTLV
    entry.requireTag DER.Tag.sequence "x509: invalid authority info access"
    let (method, _) ← entry.reader.readTLV
    let _ ← method.asOID
    reader := next

private def validatePeerCRL (extension : RawExtension) : Except String Unit := do
  let (value, _) ← ({bytes := extension.valueDER} : DER.Reader).readTLV
  value.requireTag DER.Tag.sequence "x509: invalid CRL distribution points"
  let mut reader := value.reader
  while !reader.atEnd do
    let (point, next) ← reader.readTLV
    point.requireTag DER.Tag.sequence "x509: invalid CRL distribution point"
    if !point.reader.atEnd then
      let (name, _) ← point.reader.readTLV
      if name.tag == contextTag 0 true then
        let (full, _) ← name.reader.readTLV
        full.requireTag (contextTag 0 true) "x509: invalid CRL distribution point"
        let mut cursor := full.reader
        while !cursor.atEnd do
          let (uri, next) ← cursor.readTLV
          if uri.tag != contextTag 6 false then break
          cursor := next
    reader := next

private def parsePeerSPKI (value : DER.TLV) : Except String SubjectPublicKeyInfo := do
  value.requireTag DER.Tag.sequence "SubjectPublicKeyInfo"
  let (algorithmValue, reader) ← value.reader.readTLV
  let algorithm ← parseAlgorithmIdentifier algorithmValue
  let (keyValue, _) ← reader.readTLV
  let keyBytes := rightAlign (← parseBitString keyValue "subjectPublicKey")
  let key ←
    if algorithm.oid == OID.rsaEncryption then do
      let some parameters := algorithm.parameters | throw "RSA parameters must be NULL"
      parseNull parameters "RSA parameters"
      pure (.rsa (← parsePeerRSA keyBytes))
    else if algorithm.oid == OID.rsassaPss then
      parsePSSPublicKey algorithm keyBytes
    else if algorithm.oid == OID.ecPublicKey then do
      let some parameters := algorithm.parameters | throw "EC parameters must name a curve"
      let curve ← parameters.asOID
      let key ← parseECPublicKey curve keyBytes
      let named : HaclStar.ECDSA.Curve := match key with
        | .p224 _ => .p224 | .p256 _ => .p256 | .p384 _ => .p384 | _ => .p521
      unless HaclStar.ECDSA.validPoint named keyBytes do throw "EC point is not on the named curve"
      pure key
    else if algorithm.oid == OID.ed25519 then do
      unless algorithm.parameters.isNone && keyBytes.size == 32 do
        throw "invalid Ed25519 public key"
      pure (.ed25519 keyBytes)
    else if algorithm.oid == {arcs := #[1,2,840,10040,4,1]} then do
      let (yValue, _) ← ({bytes := keyBytes} : DER.Reader).readTLV
      let y ← parseNonnegativeInteger yValue "DSA public key" keyBytes.size
      let some params := algorithm.parameters | throw "missing DSA parameters"
      params.requireTag DER.Tag.sequence "DSA parameters"
      let (pValue, r) ← params.reader.readTLV
      let (qValue, r) ← r.readTLV
      let (gValue, _) ← r.readTLV
      let p ← parseNonnegativeInteger pValue "DSA p" params.contents.size
      let q ← parseNonnegativeInteger qValue "DSA q" params.contents.size
      let g ← parseNonnegativeInteger gValue "DSA g" params.contents.size
      unless y > 0 && p > 0 && q > 0 && g > 0 do throw "nonpositive DSA parameter"
      pure .unsupported
    else pure .unsupported
  pure {encoded := value.encoded, algorithm, key}


private def peerHead (bytes : ByteArray) : Except String DER.TLV := do
  return (← ({bytes} : DER.Reader).readTLV).1

private def peerSignedInteger (value : DER.TLV) : Except String Int := do
  checkIntegerEncoding value "x509: invalid INTEGER"
  unless value.contents.size ≤ 8 do throw "x509: INTEGER overflows int"
  let n := value.contents.foldl (fun n b => n*256 + b.toNat) 0
  return if value.contents.get! 0 ≥ 128 then Int.ofNat n - Int.ofNat (256^value.contents.size) else Int.ofNat n

private def parsePeerRawExtension (value : DER.TLV) : Except String RawExtension := do
  value.requireTag DER.Tag.sequence "Extension"
  let (oidValue, reader) ← value.reader.readTLV
  let oid ← oidValue.asOID
  let mut reader := reader
  let mut critical := false
  if !reader.atEnd then
    let (value, next) ← reader.readTLV
    if value.tag == DER.Tag.boolean then
      critical ← parseBoolean value "Extension.critical"
      reader := next
  let (contents, tail) ← reader.readTLV
  contents.requireTag DER.Tag.octetString "Extension.extnValue"
  tail.requireEnd "Extension"
  return {oid, critical, valueDER := contents.contents, encoded := value.encoded}

/-- The receiving extension grammar deliberately admits empty/duplicate EKUs,
zero KeyUsage, explicit false defaults, and negative optional path lengths.
The separate strict parser and its existing proof contracts are unchanged. -/
private def parsePeerExtensions (value : DER.TLV) : Except String Extensions := do
  value.requireTag DER.Tag.sequence "Extensions"
  let mut reader := value.reader
  let mut result : Extensions := {}
  while !reader.atEnd do
    let (raw, next) ← reader.readTLV
    let extension ← parsePeerRawExtension raw
    if result.peerRaw.any (fun prior => prior.oid == extension.oid) then
      throw s!"x509: certificate contains duplicate extension with OID {extension.oid}"
    result := {result with peerRaw := result.peerRaw.push extension}
    if extension.oid == OID.basicConstraints then
      let value ← peerHead extension.valueDER
      value.requireTag DER.Tag.sequence "x509: invalid basic constraints"
      let mut fields := value.reader
      let mut ca := false
      let mut pathLenConstraint := none
      if !fields.atEnd then
        let (value, next) ← fields.readTLV
        if value.tag == DER.Tag.boolean then
          ca ← parseBoolean value "x509: invalid basic constraints"
          fields := next
      if !fields.atEnd then
        let (value, _) ← fields.readTLV
        if value.tag == DER.Tag.integer then
          let n ← peerSignedInteger value
          if n ≥ 0 then pathLenConstraint := some n.toNat
      result := {result with basicConstraints := some {critical := extension.critical, value := {ca, pathLenConstraint}, encoded := extension.encoded}}
    else if extension.oid == OID.keyUsage then
      let bits ← parseBitString (← peerHead extension.valueDER) "x509: invalid key usage"
      let usage : KeyUsage := {
        digitalSignature := keyUsageBit bits.bytes 0, contentCommitment := keyUsageBit bits.bytes 1,
        keyEncipherment := keyUsageBit bits.bytes 2, dataEncipherment := keyUsageBit bits.bytes 3,
        keyAgreement := keyUsageBit bits.bytes 4, keyCertSign := keyUsageBit bits.bytes 5,
        cRLSign := keyUsageBit bits.bytes 6, encipherOnly := keyUsageBit bits.bytes 7,
        decipherOnly := keyUsageBit bits.bytes 8}
      result := {result with keyUsage := some {critical := extension.critical, value := usage, encoded := extension.encoded}}
    else if extension.oid == OID.extendedKeyUsage then
      let value ← peerHead extension.valueDER
      value.requireTag DER.Tag.sequence "x509: invalid extended key usages"
      let mut fields := value.reader
      let mut values := #[]
      while !fields.atEnd do
        let (value, next) ← fields.readTLV
        values := values.push (← value.asOID)
        fields := next
      result := {result with extendedKeyUsage := some {critical := extension.critical, value := values, encoded := extension.encoded}}
    else if extension.oid == {arcs := #[2,5,29,31]} then
      validatePeerCRL extension
    else if extension.oid == {arcs := #[1,3,6,1,5,5,7,1,1]} then
      if extension.critical then throw "x509: authority info access incorrectly marked critical"
      validatePeerAIA extension
    else
      result ← parsePathExtension result extension
    reader := next
  return result

private def parsePeerValidity (value : DER.TLV) : Except String Validity := do
  value.requireTag DER.Tag.sequence "Validity"
  let (before, reader) ← value.reader.readTLV
  let (after, _) ← reader.readTLV
  return {notBefore := ← Time.parsePeer before, notAfter := ← Time.parsePeer after}

private def parsePeerTBSCertificate (value : DER.TLV) : Except String TBSCertificate := do
  value.requireTag DER.Tag.sequence "TBSCertificate"
  let (first, reader) ← value.reader.readTLV
  let (version, serial, reader) ←
    if first.tag == contextTag 0 true then do
      let (versionValue, rest) ← first.reader.readTLV
      rest.requireEnd "version"
      let number ← parseNonnegativeInteger versionValue "version" 1
      let version ← match number with
        | 0 => pure Version.v1 | 1 => pure .v2 | 2 => pure .v3
        | _ => throw "unsupported certificate version"
      let (serial, reader) ← reader.readTLV
      pure (version, serial, reader)
    else pure (.v1, first, reader)
  let serialNumber ← parseNonnegativeInteger serial "serial number" value.contents.size
  let (signature, reader) ← reader.readTLV
  let signatureAlgorithm ← parseAlgorithmIdentifier signature
  let (issuer, reader) ← reader.readTLV
  let issuer ← parsePeerName issuer
  let (validity, reader) ← reader.readTLV
  let validity ← parsePeerValidity validity
  let (subject, reader) ← reader.readTLV
  let subject ← parsePeerName subject
  let (spki, reader) ← reader.readTLV
  let subjectPublicKeyInfo ← parsePeerSPKI spki
  let mut cursor := reader
  let mut extensions : Extensions := {}
  if version != .v1 then
    for tag in [1,2] do
      if !cursor.atEnd then
        let (field, next) ← cursor.readTLV
        if field.tag == contextTag tag false then cursor := next
    if version == .v3 && !cursor.atEnd then
      let (field, tail) ← cursor.readTLV
      field.requireTag (contextTag 3 true) "TBSCertificate.extensions"
      let (sequence, rest) ← field.reader.readTLV
      rest.requireEnd "TBSCertificate.extensions"
      extensions ← parsePeerExtensions sequence
      cursor := tail
  cursor.requireEnd "TBSCertificate"
  pure {
    encoded := value.encoded
    version, serialNumber, signatureAlgorithm, issuer, validity, subject, subjectPublicKeyInfo
    issuerUniqueID := none
    subjectUniqueID := none
    extensions
  }

/-- Receiving certificate parsing deliberately does not impose trust, time,
EKU, subject-name length, or signature-algorithm verification policy. The strong
PKIX parser above retains its separate stricter rules. -/
def decodePeer (bytes : ByteArray) : Except String Certificate := do
  let value ← DER.decode bytes
  value.requireTag DER.Tag.sequence "Certificate"
  let (tbs, reader) ← value.reader.readTLV
  let tbsCertificate ← parsePeerTBSCertificate tbs
  let (algorithm, reader) ← reader.readTLV
  let signatureAlgorithm ← parseAlgorithmIdentifier algorithm
  unless signatureAlgorithm.encoded == tbsCertificate.signatureAlgorithm.encoded do
    throw "certificate signature algorithms do not match"
  let (signature, _) ← reader.readTLV
  let signature := rightAlign (← parseBitString signature "signature")
  pure {encoded := bytes, tbsCertificate, signatureAlgorithm, signature}

/-- Decode every exact `CERTIFICATE` block in a PEM bundle. -/
def decodePEM (text : String) : Except String (Array Certificate) := do
  let certificates ← PEM.decodeCertificates text
  certificates.mapM decode

/-!
## The signed-bytes laws

`TBSCertificate.encoded` is what `Chain.checkIssuer` passes to
`Signature.verifyX509`. The theorems below pin down what that field is: the
byte-exact slice of the input certificate that the TBS parser consumed —
never a reconstruction. -/

/-- Peel one `Except` bind off a successful computation. -/
private theorem bind_ok_ex {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Extract the payload of a successful `pure`. -/
private theorem pure_eq_ok {α : Type} {a b : α}
    (h : (pure a : Except String α) = .ok b) : a = b := by
  have h' : Except.ok a = Except.ok b := h
  injection h'

/-- Case on the condition of a successful branching computation. Applying
this (and `bind_ok_ex`) by unification normalizes the head of the elaborated
do-chain without rewriting the full term. -/
private theorem ite_ok_cases {β : Type} {c : Prop} [Decidable c]
    {t e : Except String β} {b : β} (h : (if c then t else e) = .ok b) :
    (c ∧ t = .ok b) ∨ (¬c ∧ e = .ok b) := by
  split at h
  · exact .inl ⟨‹_›, h⟩
  · exact .inr ⟨‹_›, h⟩

/-- Every success of `parseTBSCertificate` copies `value.encoded` into the
result unchanged. -/
private theorem parseTBSCertificate_encoded {value : DER.TLV}
    {tbs : TBSCertificate} (h : parseTBSCertificate value = .ok tbs) :
    tbs.encoded = value.encoded := by
  unfold parseTBSCertificate at h
  obtain ⟨_, _, h⟩ := bind_ok_ex h
  obtain ⟨p1, _, h⟩ := bind_ok_ex h
  obtain ⟨first, afterFirst⟩ := p1
  obtain ⟨p2, _, h⟩ := bind_ok_ex h
  obtain ⟨version, current, afterSerial⟩ := p2
  obtain ⟨serialNumber, _, h⟩ := bind_ok_ex h
  obtain ⟨hc, h⟩ | ⟨hc, h⟩ := ite_ok_cases h
  · obtain ⟨_, hu, _⟩ := bind_ok_ex h
    cases hu
  obtain ⟨_, _, h⟩ := bind_ok_ex h
  obtain ⟨p3, _, h⟩ := bind_ok_ex h
  obtain ⟨signatureValue, afterSignature⟩ := p3
  obtain ⟨signatureAlgorithm, _, h⟩ := bind_ok_ex h
  obtain ⟨p4, _, h⟩ := bind_ok_ex h
  obtain ⟨issuerValue, afterIssuer⟩ := p4
  obtain ⟨issuer, _, h⟩ := bind_ok_ex h
  obtain ⟨hc2, h⟩ | ⟨hc2, h⟩ := ite_ok_cases h
  · obtain ⟨_, hu, _⟩ := bind_ok_ex h
    cases hu
  obtain ⟨_, _, h⟩ := bind_ok_ex h
  obtain ⟨p5, _, h⟩ := bind_ok_ex h
  obtain ⟨validityValue, afterValidity⟩ := p5
  obtain ⟨validity, _, h⟩ := bind_ok_ex h
  obtain ⟨p6, _, h⟩ := bind_ok_ex h
  obtain ⟨subjectValue, afterSubject⟩ := p6
  obtain ⟨subject, _, h⟩ := bind_ok_ex h
  obtain ⟨p7, _, h⟩ := bind_ok_ex h
  obtain ⟨spkiValue, afterSPKI⟩ := p7
  obtain ⟨subjectPublicKeyInfo, _, h⟩ := bind_ok_ex h
  obtain ⟨r, _, h⟩ := bind_ok_ex h
  obtain ⟨extensions, issuerUniqueID, lastOptionalTag, reader,
    subjectUniqueID⟩ := r
  obtain ⟨hc3, h⟩ | ⟨hc3, h⟩ := ite_ok_cases h
  · cases hsan : extensions.subjectAltName with
    | some san =>
      rw [hsan] at h
      obtain ⟨hc4, h⟩ | ⟨hc4, h⟩ := ite_ok_cases h
      · obtain ⟨_, _, h⟩ := bind_ok_ex h
        rw [← pure_eq_ok h]
      · obtain ⟨_, hu, _⟩ := bind_ok_ex h
        cases hu
    | none =>
      rw [hsan] at h
      obtain ⟨_, hu, _⟩ := bind_ok_ex h
      cases hu
  · obtain ⟨_, _, h⟩ := bind_ok_ex h
    rw [← pure_eq_ok h]

/-- Dissect a successful `Certificate.decode` down to the cursor step that
framed the TBSCertificate. -/
private theorem decode_spec {bytes : ByteArray} {cert : Certificate}
    (h : decode bytes = .ok cert) :
    ∃ (certificateValue tbsValue : DER.TLV) (reader : DER.Reader),
      DER.decode bytes = .ok certificateValue ∧
      certificateValue.reader.readTLV = .ok (tbsValue, reader) ∧
      cert.encoded = certificateValue.encoded ∧
      cert.tbsCertificate.encoded = tbsValue.encoded := by
  unfold decode at h
  obtain ⟨certificateValue, hdec, h⟩ := bind_ok_ex h
  obtain ⟨_, _, h⟩ := bind_ok_ex h
  obtain ⟨ptbs, hread, h⟩ := bind_ok_ex h
  obtain ⟨tbsValue, reader1⟩ := ptbs
  obtain ⟨tbsCertificate, htbs, h⟩ := bind_ok_ex h
  obtain ⟨palg, _, h⟩ := bind_ok_ex h
  obtain ⟨algorithmValue, reader2⟩ := palg
  obtain ⟨signatureAlgorithm, _, h⟩ := bind_ok_ex h
  obtain ⟨psig, _, h⟩ := bind_ok_ex h
  obtain ⟨signatureValue, reader3⟩ := psig
  obtain ⟨_, _, h⟩ := bind_ok_ex h
  obtain ⟨hcalg, h⟩ | ⟨hcalg, h⟩ := ite_ok_cases h
  · obtain ⟨_, _, h⟩ := bind_ok_ex h
    obtain ⟨_, _, h⟩ := bind_ok_ex h
    obtain ⟨signatureBits, _, h⟩ := bind_ok_ex h
    obtain ⟨signature, _, h⟩ := bind_ok_ex h
    obtain ⟨hemp, h⟩ | ⟨hemp, h⟩ := ite_ok_cases h
    · obtain ⟨_, hu, _⟩ := bind_ok_ex h
      cases hu
    · obtain ⟨_, _, h⟩ := bind_ok_ex h
      have hrec := pure_eq_ok h
      refine ⟨certificateValue, tbsValue, reader1, hdec, hread, ?_, ?_⟩
      · rw [← hrec]
      · rw [← hrec]
        exact parseTBSCertificate_encoded htbs
  · obtain ⟨_, hu, _⟩ := bind_ok_ex h
    cases hu

/-- `Certificate.decode` retains its exact input in `Certificate.encoded`. -/
theorem decode_encoded {bytes : ByteArray} {cert : Certificate}
    (h : decode bytes = .ok cert) : cert.encoded = bytes := by
  obtain ⟨certificateValue, tbsValue, reader, hdec, hread, henc, htbs⟩ :=
    decode_spec h
  rw [henc, DER.decode_encoded hdec]

/-- **The signed-bytes theorem**: `TBSCertificate.encoded` — the exact bytes
the chain validator hands to `Signature.verifyX509` — is the contiguous slice
of the input certificate DER that the TBS parser consumed, and that slice is
itself one complete DER value that re-decodes to the same framing. Nothing
about it is reconstructed. -/
theorem decode_tbs_encoded {bytes : ByteArray} {cert : Certificate}
    (h : decode bytes = .ok cert) :
    (∃ start stop, start ≤ stop ∧ stop ≤ bytes.size ∧
      cert.tbsCertificate.encoded = bytes.extract start stop) ∧
    ∃ tlv, DER.decode cert.tbsCertificate.encoded = .ok tlv ∧
      tlv.encoded = cert.tbsCertificate.encoded := by
  obtain ⟨certificateValue, tbsValue, reader, hdec, hread, henc, htbs⟩ :=
    decode_spec h
  have hcont := DER.decode_contents hdec
  have hsz := DER.decode_size hdec
  have hslice := (DER.Reader.readTLV_spec hread).2.2.2.2.2.2.1
  rw [DER.TLV.reader_bytes, DER.TLV.reader_offset] at hslice
  have hbound := (DER.Reader.readTLV_spec hread).2.2.2.1
  rw [DER.TLV.reader_bytes] at hbound
  constructor
  · refine ⟨certificateValue.headerSize + 0,
      min (certificateValue.headerSize + reader.offset) bytes.size,
      by omega, by omega, ?_⟩
    rw [htbs, hslice, hcont, ByteArray.extract_extract]
  · refine ⟨{ tbsValue with offset := 0 }, ?_, ?_⟩
    · rw [htbs]
      exact DER.readTLV_encoded_decode hread
    · rw [htbs]


/-- Receiving decoding retains the original peer DER, independent of parser
compatibility rules and application trust policy. -/
theorem decodePeer_encoded {bytes : ByteArray} {certificate : Certificate}
    (accepted : decodePeer bytes = .ok certificate) : certificate.encoded = bytes := by
  unfold decodePeer at accepted
  obtain ⟨_, _, accepted⟩ := bind_ok_ex accepted
  obtain ⟨_, _, accepted⟩ := bind_ok_ex accepted
  obtain ⟨_, _, accepted⟩ := bind_ok_ex accepted
  obtain ⟨_, _, accepted⟩ := bind_ok_ex accepted
  obtain ⟨_, _, accepted⟩ := bind_ok_ex accepted
  obtain ⟨_, _, accepted⟩ := bind_ok_ex accepted
  obtain ⟨_, accepted⟩ | ⟨_, accepted⟩ := ite_ok_cases accepted
  · obtain ⟨_, _, accepted⟩ := bind_ok_ex accepted
    obtain ⟨_, _, accepted⟩ := bind_ok_ex accepted
    obtain ⟨_, _, accepted⟩ := bind_ok_ex accepted
    have equal := pure_eq_ok accepted
    rw [← equal]
  · obtain ⟨_, impossible, _⟩ := bind_ok_ex accepted
    cases impossible

end Certificate
end X509
end TLS13
