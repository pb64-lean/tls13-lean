module

public import HaclStar.RSA
public import TLS13.X509.Signature
import all TLS13.X509.Certificate
import all TLS13.X509.Signature

set_option backward.do.legacy true

public section

namespace TLS13.X509

/-- An unencrypted local signing key. Avoid logging or serializing these values. -/
inductive PrivateKey where
  | ed25519 (seed : ByteArray)
  | p256 (scalar : ByteArray)
  | p384 (scalar : ByteArray)
  | p521 (scalar : ByteArray)
  | rsa (key : HaclStar.RSA.Key)

namespace PrivateKey

private def sequence (der : ByteArray) : Except String DER.Reader := do
  -- Bound all nested parsing, even when the outer tag claims a much larger key.
  unless der.size ≤ 16384 do throw "private key exceeds 16 KiB"
  let value ← DER.decode der
  value.requireTag .sequence "private key"
  pure value.reader

private def version (r : DER.Reader) : Except String (Nat × DER.Reader) := do
  let (v, r) ← r.readTLV
  pure (← Certificate.parseNonnegativeInteger v "private key version" 1, r)

private def component (r : DER.Reader) (maxBytes : Nat) :
    Except String (ByteArray × DER.Reader) := do
  let (value, r) ← r.readTLV
  Certificate.checkIntegerEncoding value "RSA key component"
  let bytes := value.contents
  unless bytes[0]! < 128 do throw "negative RSA key component"
  let unsigned := if bytes[0]! == 0 then bytes.extract 1 bytes.size else bytes
  unless 0 < unsigned.size && unsigned.size ≤ maxBytes do throw "invalid RSA key component width"
  pure (unsigned, r)

open RSA in
/-- Load a two-prime PKCS#1 RSAPrivateKey (RFC 8017 A.1.2). Check the
relationships between the supplied components. This is a local loading
operation using variable-time integers and does not test primality. -/
def decodePKCS1 (der : ByteArray) : Except String PrivateKey := do
  let (v, r) ← version (← sequence der)
  unless v == 0 do throw "expected a two-prime RSA key"
  let (n, r) ← component r (maxRSABits / 8)
  let modulus := os2ip n
  let bits := modulus.log2 + 1
  unless minRSABits ≤ bits && bits ≤ maxRSABits do throw "RSA key must be 2048–8192 bits"
  let (e, r) ← component r 4
  let (d, r) ← component r n.size
  let (p, r) ← component r n.size
  let (q, r) ← component r n.size
  let (dp, r) ← component r p.size
  let (dq, r) ← component r q.size
  let (qInv, r) ← component r p.size
  r.requireEnd "RSAPrivateKey"
  let a := os2ip p
  let b := os2ip q
  let pub := os2ip e
  let priv := os2ip d
  unless 1 < a && 1 < b && a != b && modulus % 2 == 1 && a * b == modulus &&
      3 ≤ pub && pub ≤ 0x7fffffff && pub % 2 == 1 && 1 < priv && priv < modulus &&
      (priv * pub) % (a - 1) == 1 && (priv * pub) % (b - 1) == 1 &&
      os2ip dp == priv % (a - 1) && os2ip dq == priv % (b - 1) &&
      os2ip qInv < a && (b * os2ip qInv) % a == 1 do
    throw "inconsistent RSA private key"
  return .rsa { n, e, d, crt := some { p, q, dp, dq, qInv } }

private def matchesPublic (key : PrivateKey) (bits : ByteArray) : Except String Bool := do
  match key with
  | .ed25519 seed =>
    let msg := "tls13-lean Ed25519 private key consistency check v1".toUTF8
    return bits.size == 32 && HaclStar.Signature.ed25519 bits msg (HaclStar.Signature.ed25519Sign seed msg)
  | .p256 scalar => return HaclStar.ECDSA.publicKey .p256 scalar == some bits
  | .p384 scalar => return HaclStar.ECDSA.publicKey .p384 scalar == some bits
  | .p521 scalar => return HaclStar.ECDSA.publicKey .p521 scalar == some bits
  | .rsa material =>
    let pub ← Certificate.parseRsaPublicKey bits
    return pub.modulus == RSA.os2ip material.n && pub.exponent == RSA.os2ip material.e

private def checkPublic (key : PrivateKey) (contents : ByteArray) : Except String Unit := do
  let bits ← Certificate.parseBitStringContents contents "public key"
  let bytes ← Certificate.requireOctetAligned bits "public key"
  unless ← matchesPublic key bytes do throw "public key does not match private key"

private def ecPrivateKey (der : ByteArray) (outer : Option OID) : Except String PrivateKey := do
  let (v, r) ← version (← sequence der)
  unless v == 1 do throw "invalid ECPrivateKey version"
  let (value, r) ← r.readTLV
  value.requireTag .octetString "EC private scalar"
  let scalar := value.contents
  -- RFC 5915 uses explicit tags. A PKCS#8 wrapper may supply the named curve.
  let (named, r) ← if r.bytes[r.offset]? == some 0xa0 then do
      let (parameters, r) ← r.readTLV
      let oid ← DER.decodeOID parameters.contents
      unless outer.all (· == oid) do throw "conflicting EC parameters"
      pure (some oid, r)
    else pure (outer, r)
  let some named := named | throw "missing EC named curve"
  let (curve, key) : HaclStar.ECDSA.Curve × PrivateKey ←
    if named == OID.prime256v1 then pure (.p256, .p256 scalar)
    else if named == OID.secp384r1 then pure (.p384, .p384 scalar)
    else if named == OID.secp521r1 then pure (.p521, .p521 scalar)
    else throw "unsupported EC private key curve"
  unless HaclStar.ECDSA.validScalar curve scalar do throw "invalid EC private scalar"
  if !r.atEnd then
    let (field, r) ← r.readTLV
    field.requireTag ⟨.contextSpecific, true, 1⟩ "EC public key"
    let publicKey ← DER.decode field.contents
    publicKey.requireTag .bitString "EC public key"
    checkPublic key publicKey.contents
    r.requireEnd "ECPrivateKey"
  return key

/-- Decode a standalone RFC 5915 named-curve ECPrivateKey. -/
def decodeSEC1 (der : ByteArray) : Except String PrivateKey :=
  ecPrivateKey der none

private def decodeInner (algorithm : AlgorithmIdentifier) (bytes : ByteArray) :
    Except String PrivateKey := do
  if algorithm.oid == OID.ed25519 then
    unless algorithm.parameters.isNone do throw "Ed25519 parameters must be absent"
    let inner ← DER.decode bytes
    inner.requireTag .octetString "Ed25519 CurvePrivateKey"
    unless inner.contents.size == 32 do throw "Ed25519 seed must contain 32 bytes"
    return .ed25519 inner.contents
  if algorithm.oid == OID.ecPublicKey then
    let some parameters := algorithm.parameters | throw "missing PKCS#8 EC parameters"
    return ← ecPrivateKey bytes (some (← parameters.asOID))
  if algorithm.oid == OID.rsaEncryption then
    let some parameters := algorithm.parameters | throw "missing rsaEncryption NULL"
    Certificate.parseNull parameters "rsaEncryption parameters"
    return ← decodePKCS1 bytes
  if algorithm.oid == OID.rsassaPss then
    let .rsa key ← decodePKCS1 bytes | throw "expected RSA private key"
    if let some value := algorithm.parameters then
      let params ← Signature.parsePSSParameters algorithm
      -- A trailerField equal to the DEFAULT must be omitted in DER.
      if (← DER.decodeAll value.contents).any (·.tag.number == 3) then
        throw "explicit PSS default trailer field"
      unless params.saltLength ≤ params.hash.length do throw "PSS salt minimum exceeds TLS salt length"
      return .rsa { key with pssDigestBytes? := some params.hash.length }
    return .rsa key
  throw "unsupported PKCS#8 private key algorithm"

private def orderedSet (contents : ByteArray) : Except String (Array DER.TLV) := do
  let members ← DER.decodeAll contents
  for i in [1:members.size] do
    if Certificate.byteArrayLess members[i]!.encoded members[i-1]!.encoded then
      throw "noncanonical private key attribute ordering"
  pure members

/-- AttributeValue is an open type. Accept only DER forms we can validate,
including nested SEQUENCEs and ordered SETs, with a depth bound. -/
private def checkAttributeValue (depth : Nat) (value : DER.TLV) : Except String Unit := do
  let depth + 1 := depth | throw "private key attribute nesting limit"
  unless value.tag.tagClass == .universal do throw "unsupported private key attribute tag"
  let context := "private key attribute"
  match value.tag.number with
  | 1 => discard (Certificate.parseBoolean value context)
  | 2 => Certificate.checkIntegerEncoding value context
  | 3 => discard (Certificate.parseBitString value context)
  | 4 => pure () -- OCTET STRING
  | 5 => Certificate.parseNull value context
  | 6 => discard value.asOID
  | 16 | 17 =>
    let children ← if value.tag == .set then orderedSet value.contents else DER.decodeAll value.contents
    for child in children do checkAttributeValue depth child
  | _ =>
    unless (← Certificate.decodeNameText value).isSome do
      throw "unsupported private key attribute value"

/-- Validate optional PKCS#8 attributes before discarding them. -/
private def checkAttributes (contents : ByteArray) : Except String Unit := do
  for attr in ← orderedSet contents do
    attr.requireTag .sequence "Attribute"
    let (oid, r) ← attr.reader.readTLV
    let _ ← oid.asOID
    let (values, r) ← r.readTLV
    r.requireEnd "Attribute"
    values.requireTag .set "attribute values"
    let members ← orderedSet values.contents
    if members.isEmpty then throw "empty attribute values"
    for member in members do checkAttributeValue 32 member

/-- RFC 5958 OneAsymmetricKey. Version 2 carries an implicitly tagged public
key, which must match the private material. -/
def decodePKCS8 (der : ByteArray) : Except String PrivateKey := do
  let (v, r) ← version (← sequence der)
  unless v ≤ 1 do throw "invalid PKCS#8 version"
  let (alg, r) ← r.readTLV
  let algorithm ← Certificate.parseAlgorithmIdentifier alg
  let (value, r) ← r.readTLV
  value.requireTag .octetString "PKCS#8 private key"
  let key ← decodeInner algorithm value.contents
  let r ← if r.bytes[r.offset]? == some 0xa0 then do
      let (attrs, r) ← r.readTLV
      checkAttributes attrs.contents
      pure r
    else pure r
  if v == 1 then
    let (pub, r) ← r.readTLV
    pub.requireTag ⟨.contextSpecific, false, 1⟩ "PKCS#8 public key"
    checkPublic key pub.contents
    r.requireEnd "OneAsymmetricKey"
  else
    r.requireEnd "PrivateKeyInfo"
  pure key

/-- Determine the DER container from the field following the version.
The three accepted schemas are disjoint, so there is no fallback on error. -/
def decodeDER (der : ByteArray) : Except String PrivateKey := do
  let (_, r) ← version (← sequence der)
  let (field, _) ← r.readTLV
  if field.tag == .sequence then return ← decodePKCS8 der
  if field.tag == .octetString then return ← decodeSEC1 der
  if field.tag == .integer then return ← decodePKCS1 der
  throw "unsupported private key container"

/-- Decode exactly one unencrypted PEM key. The armor label determines the
DER schema. Encrypted material, unrelated blocks and trailing text fail. -/
def decodePEM (text : String) : Except String PrivateKey := do
  unless text.utf8ByteSize ≤ 32768 do throw "private key PEM exceeds 32 KiB"
  let #[block] ← PEM.decodeBlocks text | throw "expected one private key PEM block"
  let trimmed := text.trimAscii
  -- The generic PEM scanner ignores explanatory text outside the block.
  -- Require its actual END line to be the last non-whitespace line.
  let closing := s!"-----END {block.label}-----"
  unless trimmed.startsWith s!"-----BEGIN {block.label}-----" &&
      (trimmed.endsWith ("\n" ++ closing) || trimmed.endsWith ("\r" ++ closing)) do
    throw "unexpected text outside private key PEM block"
  match block.label with
  | "PRIVATE KEY" => decodePKCS8 block.der
  | "EC PRIVATE KEY" => decodeSEC1 block.der
  | "RSA PRIVATE KEY" => decodePKCS1 block.der
  | _ => throw "unsupported private key PEM label"

end PrivateKey
end TLS13.X509
