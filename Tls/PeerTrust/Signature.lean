module

public import TLS13.X509.Signature

set_option backward.do.legacy true
public section
/- Receiving verification behavior adapted from Go 1.24.8 crypto/x509.
Copyright The Go Authors; BSD-3-Clause. See GO-LICENSE. -/
namespace Tls.PeerTrust.Signature
open TLS13.X509

private def oid (arcs : Array Nat) : OID := ⟨arcs⟩

private def parseAlgorithm (value : DER.TLV) : Except String AlgorithmIdentifier := do
  value.requireTag DER.Tag.sequence "AlgorithmIdentifier"
  let (name, reader) ← value.reader.readTLV
  let name ← name.asOID
  let parameters ← if reader.atEnd then pure none else pure (some (← reader.readTLV).1)
  return {oid := name, parameters, encoded := value.encoded}

private def explicit (reader : DER.Reader) (number : Nat) : Except String (DER.TLV × DER.Reader) := do
  let (field, reader) ← reader.readTLV
  field.requireTag {tagClass := .contextSpecific, constructed := true, number} "PSS parameter"
  let (value, _) ← field.reader.readTLV
  return (value, reader)

private def positive (value : DER.TLV) : Except String Nat := do
  value.requireTag DER.Tag.integer "PSS integer"
  if value.contents.isEmpty || value.contents.size > 8 || value.contents.get! 0 ≥ 128 then
    throw "invalid PSS integer"
  return value.contents.foldl (fun n b => n*256 + b.toNat) 0

private def nullOrAbsent (value : AlgorithmIdentifier) : Bool :=
  value.parameters.all fun p => p.tag == DER.Tag.null && p.contents.isEmpty

/-- Go accepts exactly the three SHA2 PSS profiles, with matching MGF hash,
salt length equal to hash length and trailer 1. -/
def pssHash (algorithm : AlgorithmIdentifier) : Except String RSA.Hash := do
  let some value := algorithm.parameters | throw "unsupported PSS parameters"
  value.requireTag DER.Tag.sequence "PSS parameters"
  let (hashValue, reader) ← explicit value.reader 0
  let hash ← parseAlgorithm hashValue
  let (maskValue, reader) ← explicit reader 1
  let mask ← parseAlgorithm maskValue
  let some maskHash := mask.parameters | throw "missing MGF parameters"
  let maskHash ← parseAlgorithm maskHash
  let (saltValue, reader) ← explicit reader 2
  let salt ← positive saltValue
  let trailer ← if reader.atEnd then pure 1 else do
    let (value, _) ← explicit reader 3
    positive value
  unless nullOrAbsent hash && mask.oid == OID.mgf1 && maskHash.oid == hash.oid &&
      nullOrAbsent maskHash && trailer == 1 do throw "unsupported PSS parameters"
  if hash.oid == OID.sha256 && salt == 32 then return .sha256
  if hash.oid == oid #[2,16,840,1,101,3,4,2,2] && salt == 48 then return .sha384
  if hash.oid == oid #[2,16,840,1,101,3,4,2,3] && salt == 64 then return .sha512
  throw "unsupported PSS parameters"

private def keyKind : PublicKey → String
  | .rsa _ => "*rsa.PublicKey"
  | .p224 _ | .p256 _ | .p384 _ | .p521 _ => "*ecdsa.PublicKey"
  | .ed25519 _ => "ed25519.PublicKey"
  | .unsupported => "<nil>"

private def mismatched (wanted : String) (key : PublicKey) : String :=
  s!"x509: signature algorithm specifies an {wanted} public key, but have public key of type {keyKind key}"

private def rsaHash (hash : RSA.Hash) : RSA.PeerHash := match hash with
  | .sha256 => .sha256 | .sha384 => .sha384 | .sha512 => .sha512

/-- Application chain signatures retain exact signed bytes and source hash
selection. This API is separate from the stricter TLS identity profile. -/
def verify (child issuer : Certificate) (allowWeakRSA : Bool := false) : Except String Unit := do
  let algorithm := child.signatureAlgorithm
  let key := issuer.tbsCertificate.subjectPublicKeyInfo.key
  let message := child.tbsCertificate.encoded
  let signature := child.signature
  if algorithm.oid == oid #[1,2,840,113549,1,1,4] then
    throw "x509: cannot verify signature: insecure algorithm MD5-RSA"
  if algorithm.oid == oid #[1,2,840,113549,1,1,5] || algorithm.oid == oid #[1,3,14,3,2,29] then
    throw "x509: cannot verify signature: insecure algorithm SHA1-RSA"
  if algorithm.oid == oid #[1,2,840,10045,4,1] then
    throw "x509: cannot verify signature: insecure algorithm ECDSA-SHA1"
  if algorithm.oid == oid #[1,2,840,10040,4,3] then
    throw "x509: cannot verify signature: insecure algorithm DSA-SHA1"
  if issuer.tbsCertificate.subjectPublicKeyInfo.algorithm.oid == oid #[1,2,840,10040,4,1] then
    throw "x509: cannot verify signature: algorithm unimplemented"
  if algorithm.oid == OID.rsassaPss then
    let hash ← (pssHash algorithm).mapError (fun _ => "x509: cannot verify signature: algorithm unimplemented")
    let .rsa rsa := key | throw (mismatched "RSA" key)
    if !allowWeakRSA && rsa.modulus.log2+1 < 1024 then
      throw s!"crypto/rsa: {rsa.modulus.log2+1}-bit keys are insecure (see https://go.dev/pkg/crypto/rsa#hdr-Minimum_key_size)"
    unless RSA.verifyPeerPSS rsa hash (hash.digest message) signature allowWeakRSA do
      throw "crypto/rsa: verification error"
  else if algorithm.oid == OID.sha256WithRSAEncryption ||
      algorithm.oid == oid #[1,2,840,113549,1,1,12] || algorithm.oid == oid #[1,2,840,113549,1,1,13] then
    let .rsa rsa := key | throw (mismatched "RSA" key)
    if !allowWeakRSA && rsa.modulus.log2+1 < 1024 then
      throw s!"crypto/rsa: {rsa.modulus.log2+1}-bit keys are insecure (see https://go.dev/pkg/crypto/rsa#hdr-Minimum_key_size)"
    let hash := if algorithm.oid == OID.sha256WithRSAEncryption then RSA.Hash.sha256
      else if algorithm.oid == oid #[1,2,840,113549,1,1,12] then .sha384 else .sha512
    unless RSA.verifyPeerPKCS1 rsa (rsaHash hash) (hash.digest message) signature allowWeakRSA do
      throw "crypto/rsa: verification error"
  else if algorithm.oid == OID.ecdsaWithSha256 || algorithm.oid == OID.ecdsaWithSha384 ||
      algorithm.oid == OID.ecdsaWithSha512 then
    unless key matches .p224 _ | .p256 _ | .p384 _ | .p521 _ do throw (mismatched "ECDSA" key)
    let hash := if algorithm.oid == OID.ecdsaWithSha256 then HaclStar.ECDSA.Hash.sha256
      else if algorithm.oid == OID.ecdsaWithSha384 then .sha384 else .sha512
    unless TLS13.X509.Signature.verify (.ecdsa hash) key message signature do
      throw "x509: ECDSA verification failure"
  else if algorithm.oid == OID.ed25519 && algorithm.parameters.isNone then
    let .ed25519 _ := key | throw (mismatched "Ed25519" key)
    unless TLS13.X509.Signature.verify .ed25519 key message signature do
      throw "x509: Ed25519 verification failure"
  else throw "x509: cannot verify signature: algorithm unimplemented"

end Tls.PeerTrust.Signature
