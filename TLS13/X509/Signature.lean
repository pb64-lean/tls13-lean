module

public import HaclStar.Signature
public import HaclStar.ECDSA
public import TLS13.X509.RSA
public import TLS13.KeySchedule

set_option backward.do.legacy true

public section

/-!
Signature verification over the public-key model parsed from X.509.

ECDSA signature framing and RSASSA-PSS AlgorithmIdentifier parameters are
validated in Lean. Elliptic-curve arithmetic uses HACL* and the isolated,
bounded native ECDSA provider;
RSA verification, whose inputs are entirely public, is implemented with Lean
`Nat` arithmetic in `TLS13.X509.RSA`.
-/

namespace TLS13
namespace X509
namespace Signature

inductive Scheme where
  | ecdsaP256Sha256
  | ecdsa (hash : HaclStar.ECDSA.Hash)
  | ed25519
  | rsaPKCS1v15Sha256
  | rsaPKCS1v15Sha384
  | rsaPKCS1v15Sha512
  | rsaPSSSha256 (saltLength : Nat)
  | rsaPSSSha384 (saltLength : Nat)
  | rsaPSSSha512 (saltLength : Nat)
  deriving Repr, BEq, DecidableEq

/-- TLS 1.3 signature schemes accepted for either role in CertificateVerify.
PKCS#1 v1.5 is intentionally absent: TLS 1.3 permits it for certificate-chain
signatures, but not for CertificateVerify. -/
inductive CertificateVerifyScheme where
  | ecdsaSecp256r1Sha256
  | ecdsaSecp384r1Sha384
  | ecdsaSecp521r1Sha512
  | ed25519
  | rsaPssRsaeSha256
  | rsaPssRsaeSha384
  | rsaPssRsaeSha512
  | rsaPssPssSha256
  | rsaPssPssSha384
  | rsaPssPssSha512
  deriving Repr, BEq, DecidableEq

def CertificateVerifyScheme.code : CertificateVerifyScheme → UInt16
  | .ecdsaSecp256r1Sha256 => 0x0403
  | .ecdsaSecp384r1Sha384 => 0x0503
  | .ecdsaSecp521r1Sha512 => 0x0603
  | .ed25519 => 0x0807
  | .rsaPssRsaeSha256 => 0x0804
  | .rsaPssRsaeSha384 => 0x0805
  | .rsaPssRsaeSha512 => 0x0806
  | .rsaPssPssSha256 => 0x0809
  | .rsaPssPssSha384 => 0x080a
  | .rsaPssPssSha512 => 0x080b

def CertificateVerifyScheme.signatureScheme : CertificateVerifyScheme → Scheme
  | .ecdsaSecp256r1Sha256 => .ecdsaP256Sha256
  | .ecdsaSecp384r1Sha384 => .ecdsa .sha384
  | .ecdsaSecp521r1Sha512 => .ecdsa .sha512
  | .ed25519 => .ed25519
  | .rsaPssRsaeSha256 | .rsaPssPssSha256 => .rsaPSSSha256 32
  | .rsaPssRsaeSha384 | .rsaPssPssSha384 => .rsaPSSSha384 48
  | .rsaPssRsaeSha512 | .rsaPssPssSha512 => .rsaPSSSha512 64

def CertificateVerifyScheme.rsaHash? : CertificateVerifyScheme → Option RSA.Hash
  | .rsaPssRsaeSha256 | .rsaPssPssSha256 => some .sha256
  | .rsaPssRsaeSha384 | .rsaPssPssSha384 => some .sha384
  | .rsaPssRsaeSha512 | .rsaPssPssSha512 => some .sha512
  | _ => none

structure PSSParameters where
  hash : RSA.Hash := .sha256
  saltLength : Nat
  deriving Repr, BEq, Inhabited

/-- P-256's prime subgroup order. -/
def p256Order : Nat := HaclStar.ECDSA.Curve.p256.order

private def parsePositiveInteger
    (value : DER.TLV) (context : String) (maxOctets : Nat) :
    Except String Nat := do
  value.requireTag DER.Tag.integer context
  if value.contents.isEmpty then
    throw s!"{context} INTEGER is empty"
  if value.contents.size > maxOctets then
    throw s!"{context} INTEGER exceeds {maxOctets} octets"
  let first := value.contents.get! 0
  if first ≥ 0x80 then
    throw s!"{context} INTEGER is negative"
  if value.contents.size > 1 &&
      first == 0x00 && value.contents.get! 1 < 0x80 then
    throw s!"{context} INTEGER has redundant sign padding"
  let value :=
    value.contents.foldl
      (fun result octet => result * 256 + octet.toNat) 0
  if value == 0 then
    throw s!"{context} INTEGER must be positive"
  pure value

private def parseNonnegativeInteger
    (value : DER.TLV) (context : String) (maxOctets : Nat) :
    Except String Nat := do
  value.requireTag DER.Tag.integer context
  if value.contents.isEmpty then
    throw s!"{context} INTEGER is empty"
  if value.contents.size > maxOctets then
    throw s!"{context} INTEGER exceeds {maxOctets} octets"
  let first := value.contents.get! 0
  if first ≥ 0x80 then
    throw s!"{context} INTEGER is negative"
  if value.contents.size > 1 &&
      first == 0x00 && value.contents.get! 1 < 0x80 then
    throw s!"{context} INTEGER has redundant sign padding"
  pure (value.contents.foldl
    (fun result octet => result * 256 + octet.toNat) 0)

/-- Decode a canonical DER ECDSA-Sig-Value using the selected curve's exact
positive scalar range, returning that curve's fixed-width r and s. -/
def parseECDSASignature (curve : HaclStar.ECDSA.Curve) (signature : ByteArray) :
    Except String (ByteArray × ByteArray) := do
  let sequence ← DER.decode signature
  sequence.requireTag DER.Tag.sequence "ECDSA-Sig-Value"
  let (rValue, reader) ← sequence.reader.readTLV
  let (sValue, reader) ← reader.readTLV
  reader.requireEnd "ECDSA-Sig-Value"
  let r ← parsePositiveInteger rValue "ECDSA r" (curve.scalarBytes + 1)
  let s ← parsePositiveInteger sValue "ECDSA s" (curve.scalarBytes + 1)
  if r ≥ curve.order then
    throw s!"ECDSA r is outside the {curve.name} scalar range"
  if s ≥ curve.order then
    throw s!"ECDSA s is outside the {curve.name} scalar range"
  pure (← RSA.i2osp r curve.scalarBytes, ← RSA.i2osp s curve.scalarBytes)

def parseECDSAP256Signature (signature : ByteArray) :
    Except String (ByteArray × ByteArray) := parseECDSASignature .p256 signature

private def parseAlgorithmIdentifierTLV (value : DER.TLV) :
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

private def requireNull (value : DER.TLV) (context : String) :
    Except String Unit := do
  value.requireTag DER.Tag.null context
  unless value.contents.isEmpty do
    throw s!"{context} NULL must be empty"

private def parsePSSHash (algorithm : AlgorithmIdentifier) : Except String RSA.Hash := do
  if let some parameters := algorithm.parameters then requireNull parameters "PSS hash parameters"
  if algorithm.oid == OID.sha256 then return .sha256
  if algorithm.oid == OID.sha384 then return .sha384
  if algorithm.oid == OID.sha512 then return .sha512
  throw s!"unsupported PSS hash algorithm {algorithm.oid}"

private def unwrapExplicit
    (value : DER.TLV) (number : Nat) (context : String) :
    Except String DER.TLV := do
  value.requireTag
    { tagClass := .contextSpecific, constructed := true, number } context
  let (inner, reader) ← value.reader.readTLV
  reader.requireEnd context
  pure inner

/-- Parse RFC 4055 parameters for either an SPKI or a signature. Both hash
fields must be explicit because the defaults select SHA-1. An omitted salt
length means 20, and trailer field 1 may be explicit or omitted. -/
private def parsePSSParameters (algorithm : AlgorithmIdentifier) :
    Except String PSSParameters := do
  unless algorithm.oid == OID.rsassaPss do
    throw s!"expected id-RSASSA-PSS, got {algorithm.oid}"
  let some parameters := algorithm.parameters
    | throw "RSASSA-PSS signature parameters must be present"
  parameters.requireTag DER.Tag.sequence "RSASSA-PSS-params"
  let mut reader := parameters.reader
  let mut previousTag : Option Nat := none
  let mut selected := none
  let mut maskHash := none
  let mut saltLength := 20
  while !reader.atEnd do
    let (field, next) ← reader.readTLV
    unless field.tag.tagClass == .contextSpecific &&
        field.tag.constructed && field.tag.number ≤ 3 do
      throw "RSASSA-PSS-params contains an unexpected field"
    match previousTag with
    | some previous =>
      if field.tag.number ≤ previous then
        throw "RSASSA-PSS-params fields are duplicated or out of order"
    | none => pure ()
    let inner ← unwrapExplicit field field.tag.number "RSASSA-PSS parameter"
    match field.tag.number with
    | 0 =>
      selected := some (← parsePSSHash (← parseAlgorithmIdentifierTLV inner))
    | 1 =>
      let maskAlgorithm ← parseAlgorithmIdentifierTLV inner
      unless maskAlgorithm.oid == OID.mgf1 do
        throw s!"unsupported PSS mask generation algorithm {maskAlgorithm.oid}"
      let some maskHashValue := maskAlgorithm.parameters
        | throw "MGF1 parameters must contain a hash AlgorithmIdentifier"
      maskHash := some (← parsePSSHash (← parseAlgorithmIdentifierTLV maskHashValue))
    | 2 =>
      let parsed ←
        parseNonnegativeInteger inner "RSASSA-PSS saltLength" 8
      if parsed == 20 then
        throw "RSASSA-PSS saltLength DEFAULT 20 must be omitted in DER"
      saltLength := parsed
    | 3 =>
      let trailer ←
        parseNonnegativeInteger inner "RSASSA-PSS trailerField" 8
      unless trailer == 1 do
        throw s!"unsupported RSASSA-PSS trailerField {trailer}"
    | _ => throw "unreachable RSASSA-PSS parameter"
    previousTag := some field.tag.number
    reader := next
  let some hash := selected | throw "RSASSA-PSS default SHA-1 hash is unsupported"
  unless maskHash == some hash do throw "RSASSA-PSS requires MGF1 with the signature hash"
  return { hash, saltLength }

/-- X.509 signatures accepted by the TLS profile require a digest-width salt.
An SPKI uses the same syntax but its salt length is a minimum (RFC 4055 §3.3). -/
def parsePSSSignatureParameters (algorithm : AlgorithmIdentifier) : Except String PSSParameters := do
  let parameters ← parsePSSParameters algorithm
  unless parameters.saltLength == parameters.hash.length do
    throw "RSASSA-PSS signature salt length must equal the digest width"
  return parameters

def parsePSSSha256Parameters (algorithm : AlgorithmIdentifier) : Except String PSSParameters := do
  let parameters ← parsePSSSignatureParameters algorithm
  unless parameters.hash == .sha256 do throw "expected RSASSA-PSS with SHA-256"
  return parameters

private def parametersAbsent (algorithm : AlgorithmIdentifier) : Bool :=
  algorithm.parameters.isNone

/-- SHA-2 PKCS#1 signatures accept only absent or DER NULL parameters. -/
def pkcs1SignatureHash? (algorithm : AlgorithmIdentifier) : Option RSA.Hash := do
  if let some parameters := algorithm.parameters then
    guard (parameters.tag == DER.Tag.null && parameters.contents.isEmpty)
  if algorithm.oid == OID.sha256WithRSAEncryption then return .sha256
  if algorithm.oid == OID.sha384WithRSAEncryption then return .sha384
  if algorithm.oid == OID.sha512WithRSAEncryption then return .sha512
  none

/-- Check the RFC 4055 restrictions carried by a PSS-only RSA public key.
Absent SPKI parameters impose no restriction. Present parameters fix
the hash/MGF/trailer and establish a minimum salt length. -/
def pssKeyAllows
    (spki : SubjectPublicKeyInfo) (signatureParameters : PSSParameters) : Bool :=
  if spki.algorithm.oid == OID.rsaEncryption then
    true
  else if spki.algorithm.oid == OID.rsassaPss then
    match spki.algorithm.parameters with
    | none => true
    | some _ =>
      match parsePSSParameters spki.algorithm with
      | .ok keyParameters =>
        signatureParameters.hash == keyParameters.hash &&
          signatureParameters.saltLength ≥ keyParameters.saltLength
      | .error _ => false
  else
    false

/-- Verify one supported signature scheme against a parsed public key. -/
def verify
    (scheme : Scheme) (publicKey : PublicKey)
    (message signature : ByteArray) : Bool :=
  match scheme, publicKey with
  | .ecdsaP256Sha256, .p256 point =>
    match parseECDSAP256Signature signature with
    | .ok (r, s) =>
      HaclStar.Signature.ecdsaP256Sha256 point message r s
    | .error _ => false
  | .ecdsa hash, .p224 point =>
    match parseECDSASignature .p224 signature with
    | .ok (r, s) => HaclStar.ECDSA.verify .p224 hash point message r s
    | .error _ => false
  | .ecdsa hash, .p256 point =>
    match parseECDSASignature .p256 signature with
    | .ok (r, s) => HaclStar.ECDSA.verify .p256 hash point message r s
    | .error _ => false
  | .ecdsa hash, .p384 point =>
    match parseECDSASignature .p384 signature with
    | .ok (r, s) => HaclStar.ECDSA.verify .p384 hash point message r s
    | .error _ => false
  | .ecdsa hash, .p521 point =>
    match parseECDSASignature .p521 signature with
    | .ok (r, s) => HaclStar.ECDSA.verify .p521 hash point message r s
    | .error _ => false
  | .ed25519, .ed25519 key =>
    HaclStar.Signature.ed25519 key message signature
  | .rsaPKCS1v15Sha256, .rsa key =>
    RSA.verify key .pkcs1v15Sha256 message signature
  | .rsaPKCS1v15Sha384, .rsa key =>
    RSA.verify key .pkcs1v15Sha384 message signature
  | .rsaPKCS1v15Sha512, .rsa key =>
    RSA.verify key .pkcs1v15Sha512 message signature
  | .rsaPSSSha256 saltLength, .rsa key =>
    RSA.verify key (.pssSha256 saltLength) message signature
  | .rsaPSSSha384 saltLength, .rsa key =>
    RSA.verify key (.pssSha384 saltLength) message signature
  | .rsaPSSSha512 saltLength, .rsa key =>
    RSA.verify key (.pssSha512 saltLength) message signature
  | _, _ => false

/-- A P-224 issuer signature uses the independently selected X.509 digest and
the actual DER-decoded scalar pair consumed by the native verifier. -/
theorem verify_p224_source {hash point message signature}
    (accepted : verify (.ecdsa hash) (.p224 point) message signature = true) :
    ∃ r s, parseECDSASignature .p224 signature = .ok (r, s) ∧
      HaclStar.ECDSA.verify .p224 hash point message r s = true := by
  change (match parseECDSASignature .p224 signature with
    | .ok (r, s) => HaclStar.ECDSA.verify .p224 hash point message r s
    | .error _ => false) = true at accepted
  cases parsed : parseECDSASignature .p224 signature with
  | ok pair => exact ⟨pair.1, pair.2, rfl, by simpa only [parsed] using accepted⟩
  | error _ => simp only [parsed] at accepted; cases accepted

/-- Whether a leaf SPKI is permitted for the selected TLS 1.3
CertificateVerify scheme. RFC 9846 §4.3.3 requires identical parameters
when a PSS key is restricted, including the digest-width salt length.
X.509 issuer checks use the minimum salt length in `pssKeyAllows`. -/
def certificateVerifySchemeCompatible
    (scheme : CertificateVerifyScheme) (spki : SubjectPublicKeyInfo) : Bool :=
  match scheme with
  | .ecdsaSecp256r1Sha256 =>
    spki.algorithm.oid == OID.ecPublicKey &&
      (spki.key matches .p256 _)
  | .ecdsaSecp384r1Sha384 =>
    spki.algorithm.oid == OID.ecPublicKey && (spki.key matches .p384 _)
  | .ecdsaSecp521r1Sha512 =>
    spki.algorithm.oid == OID.ecPublicKey && (spki.key matches .p521 _)
  | .ed25519 =>
    spki.algorithm.oid == OID.ed25519 &&
      (spki.key matches .ed25519 _)
  | .rsaPssRsaeSha256 | .rsaPssRsaeSha384 | .rsaPssRsaeSha512 =>
    spki.algorithm.oid == OID.rsaEncryption &&
      (spki.key matches .rsa _)
  | .rsaPssPssSha256 | .rsaPssPssSha384 | .rsaPssPssSha512 =>
    spki.algorithm.oid == OID.rsassaPss && (spki.key matches .rsa _) &&
      (spki.algorithm.parameters.isNone ||
        (parsePSSSignatureParameters spki.algorithm).toOption.any fun params =>
          scheme.rsaHash? == some params.hash)

/-- RFC 8446 server CertificateVerify input:
64 spaces, the server context string, one zero separator, and the negotiated
transcript hash. The signature algorithm's hash is independent of this hash. -/
def serverCertificateVerifyContent (transcriptHash : ByteArray) (hash : KeySchedule.Hash := .sha256) :
    Except String ByteArray := do
  unless transcriptHash.size == hash.length do
    throw s!"CertificateVerify transcript hash must contain exactly \
      {hash.length} bytes"
  let spaces := ByteArray.mk (Array.replicate 64 0x20)
  let context := "TLS 1.3, server CertificateVerify".toUTF8
  pure (((spaces ++ context).push 0x00) ++ transcriptHash)

/-- Role-separated RFC 8446 client CertificateVerify input. -/
def clientCertificateVerifyContent (transcriptHash : ByteArray) (hash : KeySchedule.Hash := .sha256) :
    Except String ByteArray := do
  unless transcriptHash.size == hash.length do
    throw s!"CertificateVerify transcript hash must contain exactly {hash.length} bytes"
  let spaces := ByteArray.mk (Array.replicate 64 0x20)
  pure (((spaces ++ "TLS 1.3, client CertificateVerify".toUTF8).push 0) ++ transcriptHash)

/-- Check the negotiated client CertificateVerify scheme against the leaf SPKI
and the client-specific RFC 8446 context. -/
def verifyClientCertificateVerify (spki : SubjectPublicKeyInfo)
    (transcriptHash signature : ByteArray) (hash : KeySchedule.Hash := .sha256)
    (scheme : CertificateVerifyScheme := .ed25519) : Bool :=
  certificateVerifySchemeCompatible scheme spki &&
    match clientCertificateVerifyContent transcriptHash hash with
    | .error _ => false
    | .ok content => verify scheme.signatureScheme spki.key content signature

/-- Verify a TLS 1.3 server CertificateVerify against the leaf SPKI and the
negotiated transcript hash through Certificate, inclusive. ECDSA and RSA hash
the constructed content with their selected signature hash; Ed25519 receives the whole content and
performs PureEdDSA hashing internally. -/
def verifyServerCertificateVerify
    (scheme : CertificateVerifyScheme) (spki : SubjectPublicKeyInfo)
    (transcriptHash signature : ByteArray) (hash : KeySchedule.Hash := .sha256) : Bool :=
  if !certificateVerifySchemeCompatible scheme spki then
    false
  else
    match serverCertificateVerifyContent transcriptHash hash with
    | .error _ => false
    | .ok content => verify scheme.signatureScheme spki.key content signature

/-- Dispatch an X.509 signature AlgorithmIdentifier. This checks the signature
algorithm parameters and the issuer SPKI algorithm restrictions in addition
to the cryptographic signature. -/
def verifyX509
    (algorithm : AlgorithmIdentifier) (spki : SubjectPublicKeyInfo)
    (message signature : ByteArray) : Bool :=
  if algorithm.oid == OID.ecdsaWithSha256 then
    spki.algorithm.oid == OID.ecPublicKey &&
      parametersAbsent algorithm &&
      verify (.ecdsa .sha256) spki.key message signature
  else if algorithm.oid == OID.ecdsaWithSha384 then
    spki.algorithm.oid == OID.ecPublicKey &&
      parametersAbsent algorithm && verify (.ecdsa .sha384) spki.key message signature
  else if algorithm.oid == OID.ecdsaWithSha512 then
    spki.algorithm.oid == OID.ecPublicKey &&
      parametersAbsent algorithm && verify (.ecdsa .sha512) spki.key message signature
  else if algorithm.oid == OID.ed25519 then
    spki.algorithm.oid == OID.ed25519 &&
      parametersAbsent algorithm &&
      verify .ed25519 spki.key message signature
  else if let some hash := pkcs1SignatureHash? algorithm then
    let scheme := match hash with
      | .sha256 => Scheme.rsaPKCS1v15Sha256
      | .sha384 => Scheme.rsaPKCS1v15Sha384
      | .sha512 => Scheme.rsaPKCS1v15Sha512
    spki.algorithm.oid == OID.rsaEncryption && verify scheme spki.key message signature
  else if algorithm.oid == OID.rsassaPss then
    match parsePSSSignatureParameters algorithm with
    | .ok parameters =>
      let scheme := match parameters.hash with
        | .sha256 => Scheme.rsaPSSSha256 parameters.saltLength
        | .sha384 => Scheme.rsaPSSSha384 parameters.saltLength
        | .sha512 => Scheme.rsaPSSSha512 parameters.saltLength
      pssKeyAllows spki parameters && verify scheme spki.key message signature
    | .error _ => false
  else
    false

end Signature
end X509
end TLS13
