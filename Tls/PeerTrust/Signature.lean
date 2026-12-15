module

public import TLS13.X509.Signature

set_option backward.do.legacy true
public section
/- Receiving verification behavior adapted from Go 1.24.8 crypto/x509.
Copyright The Go Authors; BSD-3-Clause. See GO-LICENSE. -/
namespace Tls.PeerTrust.Signature
open TLS13.X509

private def oid (arcs : Array Nat) : OID := ⟨arcs⟩

/-- The receiving and strict paths share the SHA-2 PSS parameter profile. -/
def pssHash (algorithm : AlgorithmIdentifier) : Except String RSA.Hash :=
  (TLS13.X509.Signature.parsePSSSignatureParameters algorithm).map (·.hash)

private def keyKind : PublicKey → String
  | .rsa _ => "*rsa.PublicKey"
  | .p224 _ | .p256 _ | .p384 _ | .p521 _ => "*ecdsa.PublicKey"
  | .ed25519 _ => "ed25519.PublicKey"
  | .unsupported => "<nil>"

private def mismatched (wanted : String) (key : PublicKey) : String :=
  s!"x509: signature algorithm specifies an {wanted} public key, but have public key of type {keyKind key}"

private def checkRSAMinimum (key : RSAPublicKey) (allowWeakRSA : Bool) : Except String Unit := do
  let bits := key.modulus.log2 + 1
  if !allowWeakRSA && bits < RSA.minRSABits then
    throw s!"crypto/rsa: {bits}-bit key is below the {RSA.minRSABits}-bit minimum"

/-- Application chain signatures retain exact signed bytes and source hash
selection. This API is separate from the stricter TLS identity profile. -/
def verify (child issuer : Certificate) (allowWeakRSA : Bool := false) : Except String Unit := do
  let algorithm := child.signatureAlgorithm
  let spki := issuer.tbsCertificate.subjectPublicKeyInfo
  let key := spki.key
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
    checkRSAMinimum rsa allowWeakRSA
    unless TLS13.X509.Signature.pssKeyAllows spki {hash, saltLength := hash.length} &&
        RSA.verifyPeerPSS rsa hash (hash.digest message) signature allowWeakRSA do
      throw "crypto/rsa: verification error"
  else if let some hash := TLS13.X509.Signature.pkcs1SignatureHash? algorithm then
    let .rsa rsa := key | throw (mismatched "RSA" key)
    checkRSAMinimum rsa allowWeakRSA
    unless spki.algorithm.oid == OID.rsaEncryption &&
        RSA.verifyPeerPKCS1 rsa hash.peerHash (hash.digest message) signature allowWeakRSA do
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
