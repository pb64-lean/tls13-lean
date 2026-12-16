module

public import Tls.Signing
public import TLS13.X509
public import Std.Sync.Mutex

set_option backward.do.legacy true

public section

/-- Preserve all parsed private material, including two-prime CRT parameters
and PSS digest restrictions, at the TLS identity boundary. -/
def TLS13.X509.PrivateKey.toSigningKey : TLS13.X509.PrivateKey → Tls.Signing.Key
  | .ed25519 seed => .ed25519 seed
  | .p256 scalar => .p256 scalar
  | .p384 scalar => .p384 scalar
  | .p521 scalar => .p521 scalar
  | .rsa key => .rsa key

namespace Tls

/-- Validated TLS certificate/key pair. No Repr instance; never log this
value. A snapshot is immutable and can be shared by in-flight handshakes. -/
structure Identity where
  private mk ::
  certificateChain : Array ByteArray
  signingKey : Signing.Key
  subjectPublicKeyInfo : TLS13.X509.SubjectPublicKeyInfo
  purpose : TLS13.X509.Chain.Purpose

namespace Identity

/-- RFC 9846 §4.5.1.2 requires X.509v3 throughout the TLS certificate list.
The standalone X.509 decoder also accepts older versions. -/
def decodeCertificate (der : ByteArray) : Except String TLS13.X509.Certificate :=
  match TLS13.X509.Certificate.decode der with
  | .error error => .error error
  | .ok certificate =>
    if certificate.tbsCertificate.version == .v3 then .ok certificate
    else .error "TLS requires X.509v3 certificates"

open TLS13.X509 in
/-- Match the issuer's X.509 signature, independently of the leaf's TLS
signing key. A supplied issuer binds ECDSA to its curve and distinguishes
rsa_pss_rsae from rsa_pss_pss (RFC 9846 §4.3.3). -/
private def signatureOffered (alg : AlgorithmIdentifier)
    (issuer : Option SubjectPublicKeyInfo) (offers : Array UInt16) : Bool := Id.run do
  let compatible := fun (scheme : Signing.Scheme) =>
    offers.contains scheme.code && issuer.all (Signature.certificateVerifySchemeCompatible scheme)
  if alg.oid == OID.ed25519 then return compatible .ed25519
  if alg.oid == ⟨#[1,3,101,113]⟩ then
    return alg.parameters.isNone && offers.contains 0x0808 &&
      issuer.all (·.algorithm.oid == alg.oid)
  -- The ECDSA signature OID identifies only the digest. The issuer's
  -- public key must identify the curve for these three TLS schemes.
  let ecdsa := fun (scheme : Signing.Scheme) => issuer.isSome && compatible scheme
  if alg.oid == OID.ecdsaWithSha256 then return ecdsa .ecdsaSecp256r1Sha256
  if alg.oid == OID.ecdsaWithSha384 then return ecdsa .ecdsaSecp384r1Sha384
  if alg.oid == OID.ecdsaWithSha512 then return ecdsa .ecdsaSecp521r1Sha512
  if alg.oid == OID.rsassaPss then
    let .ok params := Signature.parsePSSSignatureParameters alg | return false
    let (rsae, pss) : Signing.Scheme × Signing.Scheme := match params.hash with
      | .sha256 => (.rsaPssRsaeSha256, .rsaPssPssSha256)
      | .sha384 => (.rsaPssRsaeSha384, .rsaPssPssSha384)
      | .sha512 => (.rsaPssRsaeSha512, .rsaPssPssSha512)
    -- An omitted issuer leaves the key OID unknown. Do not guess a
    -- particular variant from the child's key or the signature OID.
    if issuer.isNone then return compatible rsae && compatible pss
    -- Compare DER bytes only. Parsed TLVs also retain their input offsets,
    -- which differ between the issuer's SPKI and the child's signature.
    return compatible rsae || (compatible pss && issuer.all fun key =>
      key.algorithm.parameters.all fun p => alg.parameters.any (·.encoded == p.encoded))
  if alg.oid == ⟨#[1,2,840,10045,4,1]⟩ then
    return alg.parameters.isNone && offers.contains 0x0203 &&
      issuer.all (·.algorithm.oid == OID.ecPublicKey)
  unless issuer.all (·.algorithm.oid == OID.rsaEncryption) do return false
  if alg.oid == ⟨#[1,2,840,113549,1,1,5]⟩ || alg.oid == ⟨#[1,3,14,3,2,29]⟩ then
    return offers.contains 0x0201 &&
      alg.parameters.all (fun p => p.tag == DER.Tag.null && p.contents.isEmpty)
  return match Signature.pkcs1SignatureHash? alg with
    | some .sha256 => offers.contains 0x0401
    | some .sha384 => offers.contains 0x0501
    | some .sha512 => offers.contains 0x0601
    | none => false

open TLS13.X509 in
/-- RFC 9846 §4.5.1.2. Check every transmitted signature, including that
on the last intermediate when the root was omitted. We do not know the peer's
trust anchors. Exempt provably self-signed certificates only, since equal
names alone do not distinguish a self-signature from a CA key rollover. -/
def chainSignaturesOffered (chain : Array Certificate) (offers : Array UInt16) : Bool := Id.run do
  for i in [:chain.size] do
    let cert := chain[i]!
    let tbs := cert.tbsCertificate
    -- A rollover CA can reuse the issuer name with a different key and curve.
    let issuer := chain[i+1]?.filter fun next =>
      next.tbsCertificate.subject.matchesKey tbs.issuer.comparisonKey &&
        Signature.verifyX509 cert.signatureAlgorithm next.tbsCertificate.subjectPublicKeyInfo
          tbs.encoded cert.signature
    if signatureOffered cert.signatureAlgorithm (issuer.map (·.tbsCertificate.subjectPublicKeyInfo))
        offers then continue
    unless cert.isSelfIssued do return false
    unless Signature.verifyX509 cert.signatureAlgorithm tbs.subjectPublicKeyInfo
      tbs.encoded cert.signature do return false
  return true

/-- Access the seed of an Ed25519 identity without treating other key
representations as Ed25519 seeds. -/
def ed25519Seed? (identity : Identity) : Option ByteArray :=
  match identity.signingKey with
  | .ed25519 seed => some seed
  | _ => none

/-- Require a usable TLS 1.3 signing family and match the leaf key itself.
RSA retains both public components. Its native private operation separately
checks each result against that public key before returning a signature. -/
private def matchesLeaf (key : Signing.Key) (spki : TLS13.X509.SubjectPublicKeyInfo) : Bool :=
  key.compatible spki &&
  match key, spki.key with
  | .ed25519 seed, .ed25519 _ =>
    let challenge := "tls13-lean local identity key consistency check v1".toUTF8
    TLS13.X509.Signature.verify .ed25519 spki.key challenge
      (HaclStar.Signature.ed25519Sign seed challenge)
  | .p256 scalar, .p256 point => HaclStar.P256.publicKey scalar == some point
  | .p384 scalar, .p384 point => HaclStar.ECDSA.publicKey .p384 scalar == some point
  | .p521 scalar, .p521 point => HaclStar.ECDSA.publicKey .p521 scalar == some point
  | .rsa material, .rsa publicKey =>
    publicKey.modulus == TLS13.X509.RSA.os2ip material.n &&
      publicKey.exponent == TLS13.X509.RSA.os2ip material.e &&
      TLS13.X509.PrivateKey.consistentRSA material
  | _, _ => false

/-- Validate local credentials before publishing them. Peer trust, revocation,
and application identity mapping remain separate policies. Bounds apply before
DER decoding. -/
def createWithKey (chain : Array ByteArray) (key : Signing.Key)
    (purpose : TLS13.X509.Chain.Purpose) (now : Int)
    (requireExplicitPurpose : Bool := false) : Except String Identity := do
  unless !chain.isEmpty && chain.size ≤ 10 do
    throw "identity certificate chain must contain between 1 and 10 certificates"
  unless chain.foldl (fun total der => total + der.size) 0 ≤ 1048576 do
    throw "identity certificate chain exceeds 1 MiB"
  unless key.inputValid do
    throw "identity signing key has invalid component widths or scalar"
  let parsed ← chain.mapM decodeCertificate
  let leaf := parsed[0]!
  for certificate in parsed do
    let validity := certificate.tbsCertificate.validity
    unless validity.notBefore.unixSeconds ≤ now && now ≤ validity.notAfter.unixSeconds do
      throw "identity certificate is not currently valid"
    unless TLS13.X509.Chain.permitsPurpose certificate purpose do
      throw "identity certificate purpose is not permitted"
  unless TLS13.X509.Chain.permitsPurpose leaf purpose requireExplicitPurpose do
    throw "identity requires an explicit certificate purpose"
  unless TLS13.X509.Chain.leafKeyUsagePermitsDigitalSignature leaf do
    throw "identity certificate does not permit digital signatures"
  let spki := leaf.tbsCertificate.subjectPublicKeyInfo
  unless matchesLeaf key spki do
    throw "identity key does not match certificate or is unsupported for TLS 1.3"
  pure ⟨chain, key, spki, purpose⟩

/-- Convenience constructor for an Ed25519 seed. -/
def create (chain : Array ByteArray) (key : ByteArray)
    (purpose : TLS13.X509.Chain.Purpose) (now : Int)
    (requireExplicitPurpose : Bool := false) : Except String Identity :=
  createWithKey chain (.ed25519 key) purpose now requireExplicitPurpose

end Identity

/-- A coherent certificate/key generation, captured exactly once at handshake
creation. Rotation never mutates an existing connection's credentials. -/
structure IdentitySnapshot where
  generation : Nat
  identity : Identity

structure IdentityStore where
  private mk ::
  private current : Std.Mutex IdentitySnapshot

def IdentityStore.create (identity : Identity) : IO IdentityStore := do
  pure ⟨← Std.Mutex.new { generation := 0, identity }⟩

def IdentityStore.snapshot (store : IdentityStore) : IO IdentitySnapshot :=
  store.current.atomically get

/-- Call `Identity.create` before rotation; failures leave the store untouched.
The single atomic update publishes the pair and generation together. -/
def IdentityStore.rotate (store : IdentityStore) (identity : Identity) : IO Nat :=
  store.current.atomically <| modifyGet fun current =>
    let next := { generation := current.generation + 1, identity }
    (next.generation, next)

end Tls
