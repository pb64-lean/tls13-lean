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

/-- Access the seed of an Ed25519 identity without treating other key
representations as Ed25519 seeds. -/
def ed25519Seed? (identity : Identity) : Option ByteArray :=
  match identity.signingKey with
  | .ed25519 seed => some seed
  | _ => none

open TLS13.X509.RSA in
/-- Reject malformed CRT components before signing. Bound their byte lengths
before converting to integers, just as `Key.inputValid` does for the exponent. -/
private def validCRT (crt : HaclStar.RSA.CRT) (width modulus : Nat) : Bool :=
  [crt.p, crt.q, crt.dp, crt.dq, crt.qInv].all (fun bytes =>
    bytes.size ≤ width && bytes[0]?.any (· != 0)) &&
  let p := os2ip crt.p
  let q := os2ip crt.q
  let dp := os2ip crt.dp
  let dq := os2ip crt.dq
  let qInv := os2ip crt.qInv
  1 < p && p < modulus && 1 < q && q < modulus && p * q == modulus &&
    0 < dp && dp < p && 0 < dq && dq < q && 0 < qInv && qInv < p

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
    let bits := Signing.rsaBits material
    let d := TLS13.X509.RSA.os2ip material.d
    TLS13.X509.RSA.minRSABits ≤ bits && bits ≤ TLS13.X509.RSA.maxRSABits &&
      material.n[0]? != some 0 && material.e[0]? != some 0 && material.d[0]? != some 0 &&
      1 < d && d < publicKey.modulus &&
      publicKey.modulus % 2 == 1 && publicKey.exponent ≤ 0x7fffffff &&
      publicKey.modulus == TLS13.X509.RSA.os2ip material.n &&
      publicKey.exponent == TLS13.X509.RSA.os2ip material.e &&
      material.crt.all (fun crt => validCRT crt material.n.size publicKey.modulus)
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
  let parsed ← chain.mapM TLS13.X509.Certificate.decode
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
