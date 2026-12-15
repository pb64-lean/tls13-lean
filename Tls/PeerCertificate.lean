module

public import Tls.Handshake
public import TLS13.X509.Signature

set_option backward.do.legacy true

public section

namespace Tls.PeerCertificate

local instance : LawfulBEq ByteArray where
  eq_of_beq := by
    intro a b equal
    cases a with | mk a =>
      cases b with | mk b =>
        have same : (a == b) = true := equal
        exact congrArg ByteArray.mk (eq_of_beq same)
  rfl := by
    intro a
    exact beq_self_eq_true a.data

/-- Peer presentation retained byte-for-byte after Finished authentication. -/
structure Identity where
  certificates : Array ByteArray := #[]
  ocspResponse : ByteArray := .empty
  signedCertificateTimestamps : Array ByteArray := #[]
  deriving BEq, ReflBEq, LawfulBEq, Inhabited

structure Parsed where
  identity : Identity
  certificates : Array TLS13.X509.Certificate
  leaf : Option TLS13.X509.Certificate
  deriving Inhabited

inductive AdmissionError where
  | badCertificate (description : String)
  | unsupportedCertificate
  deriving Repr, BEq

def maxCertificateBody : Nat := 262144

private def readLeafMetadata (extensions : Array Handshake.Extension)
    (identity : Identity) : Except String Identity := do
  let mut identity := identity
  for ext in extensions do
    let kind := ext.extensionType
    let reader : Handshake.Reader := {bytes := ext.data}
    if kind == 5 then
      let (statusType, reader) ← reader.readUInt8
      let (response, reader) ← reader.readVector24
      unless statusType == 1 && !response.isEmpty do throw "invalid OCSP response"
      reader.requireEnd "OCSP response"
      identity := {identity with ocspResponse := response}
    else if kind == 18 then
      let (list, reader) ← reader.readVector16
      reader.requireEnd "SCT extension"
      if list.isEmpty then throw "empty SCT list"
      let mut entries : Handshake.Reader := {bytes := list}
      for _ in [:list.size] do
        if entries.atEnd then break
        let (sct, next) ← entries.readVector16
        if sct.isEmpty then throw "empty SCT"
        identity := {identity with signedCertificateTimestamps := identity.signedCertificateTimestamps.push sct}
        entries := next
      entries.requireEnd "SCT list"
  pure identity

/-- Request-only OCSP/SCT metadata. The extension parser enforces
uniqueness for all types, including those whose payload is ignored. -/
def decodeLeafExtensions (bytes : ByteArray) (identity : Identity) : Except String Identity := do
  readLeafMetadata (← Handshake.parseExtensions bytes) identity

private def parseField {α : Type} (result : Except String α) : Except Handshake.CertificateError α :=
  result.mapError Handshake.CertificateError.malformed

/-- The request-only CertificateRequest solicits OCSP and SCT. Check every
entry against that offer in strict mode. Stored ticket metadata and the Go
profile retain the original permissive handling of other extensions. -/
private def decodeList (bytes : ByteArray) (strict : Bool) :
    Except Handshake.CertificateError Identity := do
  let (list, rest) ← parseField ({bytes} : Handshake.Reader).readVector24
  parseField (rest.requireEnd "certificate list")
  let mut cursor : Handshake.Reader := {bytes := list}
  let mut identity : Identity := {}
  for _ in [:list.size] do
    if cursor.atEnd then break
    let (certificate, next) ← parseField cursor.readVector24
    let (bytes, next) ← parseField next.readVector16
    let extensions ← parseField (Handshake.parseExtensions bytes)
    if strict then
      if let some ext := extensions.find? (fun e => e.extensionType != 5 && e.extensionType != 18) then
        throw (Handshake.certificateEntryError ext.extensionType)
    if identity.certificates.isEmpty then
      identity ← parseField (readLeafMetadata extensions identity)
    identity := {identity with certificates := identity.certificates.push certificate}
    cursor := next
  parseField (cursor.requireEnd "certificate entries")
  pure identity

def decodeListTLS13 (bytes : ByteArray) : Except String Identity :=
  (decodeList bytes false).mapError Handshake.CertificateError.render

private def encodeListUnchecked (identity : Identity) : Except String ByteArray := do
  let mut leafExtensions := ByteArray.empty
  if !identity.ocspResponse.isEmpty then
    let response ← Handshake.encodeVector24 identity.ocspResponse
    leafExtensions := leafExtensions ++ Handshake.appendUInt16 .empty 5 ++
      (← Handshake.encodeVector16 (ByteArray.mk #[1] ++ response))
  if !identity.signedCertificateTimestamps.isEmpty then
    let mut list := ByteArray.empty
    for sct in identity.signedCertificateTimestamps do
      if sct.isEmpty then throw "empty SCT"
      list := list ++ (← Handshake.encodeVector16 sct)
    leafExtensions := leafExtensions ++ Handshake.appendUInt16 .empty 18 ++
      (← Handshake.encodeVector16 (← Handshake.encodeVector16 list))
  let mut output := ByteArray.empty
  for i in [:identity.certificates.size] do
    output := output ++ (← Handshake.encodeVector24 identity.certificates[i]!) ++
      (← Handshake.encodeVector16 (if i == 0 then leafExtensions else .empty))
  Handshake.encodeVector24 output

/-- Tickets may only publish an encoding that the production receiving codec
recovers exactly. This also rejects metadata without a leaf certificate. -/
def encodeListTLS13 (identity : Identity) : Except String ByteArray :=
  match encodeListUnchecked identity with
  | .error error => .error error
  | .ok bytes =>
    if bytes.size < 3 then .error "certificate list lacks its uint24 prefix"
    else match decodeListTLS13 bytes with
    | .ok recovered =>
      if recovered == identity then .ok bytes else .error "certificate identity did not roundtrip"
    | .error error => .error error

private def decodeBodyTLS13 (body : ByteArray) (profile : CompatProfile) :
    Except Handshake.CertificateError Identity := do
  let (context, reader) ← parseField ({bytes := body} : Handshake.Reader).readVector8
  unless context.isEmpty do throw (.malformed "nonempty Certificate request context")
  decodeList (body.extract reader.offset body.size) (profile == .strict)

def decodeRequestedTLS13 (message : Handshake.Message) (profile : CompatProfile) :
    Except Handshake.CertificateError Identity :=
  if message.msgType != Handshake.certificateType then .error (.malformed "expected Certificate")
  else if message.body.size > maxCertificateBody then .error (.malformed "Certificate body exceeds limit")
  else decodeBodyTLS13 message.body profile

def decodeTLS13 (message : Handshake.Message) : Except String Identity :=
  (decodeRequestedTLS13 message .go124).mapError Handshake.CertificateError.render

private def decodeBodyTLS12 (body : ByteArray) : Except String Identity := do
  let (list, reader) ← ({bytes := body} : Handshake.Reader).readVector24
  reader.requireEnd "Certificate"
  let mut cursor : Handshake.Reader := {bytes := list}
  let mut certificates := #[]
  for _ in [:list.size] do
    if cursor.atEnd then break
    let (certificate, next) ← cursor.readVector24
    certificates := certificates.push certificate
    cursor := next
  cursor.requireEnd "certificate entries"
  pure {certificates}

def decodeTLS12 (message : Handshake.Message) : Except String Identity :=
  if message.msgType != Handshake.certificateType then .error "expected Certificate"
  else if message.body.size > maxCertificateBody then .error "Certificate body exceeds limit"
  else decodeBodyTLS12 message.body

theorem decodeTLS12_bound {message : Handshake.Message} {identity : Identity}
    (accepted : decodeTLS12 message = .ok identity) : message.body.size ≤ maxCertificateBody := by
  unfold decodeTLS12 at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · omega

theorem decodeRequestedTLS13_bound {message : Handshake.Message} {identity : Identity}
    {profile : CompatProfile} (accepted : decodeRequestedTLS13 message profile = .ok identity) :
    message.body.size ≤ maxCertificateBody := by
  unfold decodeRequestedTLS13 at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · omega

theorem decodeTLS13_bound {message : Handshake.Message} {identity : Identity}
    (accepted : decodeTLS13 message = .ok identity) : message.body.size ≤ maxCertificateBody := by
  unfold decodeTLS13 at accepted
  cases h : decodeRequestedTLS13 message .go124 with
  | error e => rw [h] at accepted; cases accepted
  | ok _ => exact decodeRequestedTLS13_bound h

/-- Receiving CertificateVerify permits an empty vector syntactically. Its
scheme is checked before the actual verifier rejects an empty signature. -/
def decodeCertificateVerify (message : Handshake.Message) : Except String Handshake.CertificateVerify := do
  unless message.msgType == Handshake.certificateVerifyType do throw "expected CertificateVerify"
  let (algorithm, reader) ← ({bytes := message.body} : Handshake.Reader).readUInt16
  let (signature, reader) ← reader.readVector16
  reader.requireEnd "CertificateVerify"
  pure {algorithm, signature, encoded := message.encoded}

def supportedLeaf : TLS13.X509.PublicKey → Bool
  | .unsupported => false
  | .ed25519 key => HaclStar.Signature.admissibleEd25519Key key
  | _ => true

/-- The request-only offer contains only RSAE schemes for RSA. An RSASSA-PSS
SPKI cannot satisfy any of them, even when its parameters are absent.
Reapply the same restriction to tickets, which carry no signature scheme. -/
def requestSPKICompatible (spki : TLS13.X509.SubjectPublicKeyInfo) : Bool :=
  supportedLeaf spki.key && match spki.key with
    | .rsa _ => spki.algorithm.oid == TLS13.X509.OID.rsaEncryption
    | .ed25519 _ => spki.algorithm.oid == TLS13.X509.OID.ed25519
    | _ => spki.algorithm.oid == TLS13.X509.OID.ecPublicKey

def rsaWithinLimit (maximum : Nat) : TLS13.X509.Certificate → Bool
  | certificate => match certificate.tbsCertificate.subjectPublicKeyInfo.key with
    | .rsa key => key.modulus.log2 + 1 ≤ maximum
    | _ => true

/-- One production admission step, shared by every leaf and nonleaf. -/
def parseForAdmission (bytes : ByteArray) (maxRSABits : Nat) :
    Except AdmissionError TLS13.X509.Certificate :=
  match TLS13.X509.Certificate.decodePeer bytes with
  | .error error => .error (.badCertificate error)
  | .ok certificate =>
    if certificate.tbsCertificate.version ≠ .v3 then
      .error (.badCertificate "TLS requires an X.509 v3 certificate")
    else if rsaWithinLimit maxRSABits certificate then .ok certificate
    else .error (.badCertificate "RSA modulus exceeds configured maximum")

theorem parseForAdmission_source {bytes : ByteArray} {maximum : Nat}
    {certificate : TLS13.X509.Certificate}
    (accepted : parseForAdmission bytes maximum = .ok certificate) :
    TLS13.X509.Certificate.decodePeer bytes = .ok certificate ∧
      certificate.tbsCertificate.version = .v3 ∧
      rsaWithinLimit maximum certificate = true := by
  unfold parseForAdmission at accepted
  split at accepted
  · cases accepted
  · rename_i parsed decoded
    split at accepted
    · cases accepted
    · rename_i version
      split at accepted
      · rename_i bounded
        cases accepted
        exact ⟨decoded, by simpa using version, bounded⟩
      · cases accepted

/-- Every DER is parsed and every RSA modulus checked before leaf-family
admission. RequestClientCert imposes no PKIX, time or EKU policy. -/
def admitIdentity (identity : Identity) (maxRSABits : Nat := TLS13.X509.RSA.maxRSABits) :
    Except AdmissionError Parsed := do
  let mut certificates := #[]
  for bytes in identity.certificates do
    let certificate ← parseForAdmission bytes maxRSABits
    certificates := certificates.push certificate
  let leaf := certificates[0]?
  if let some certificate := leaf then
    unless supportedLeaf certificate.tbsCertificate.subjectPublicKeyInfo.key do
      throw .unsupportedCertificate
  pure {identity, certificates, leaf}

/-- Parse every DER in a requested ticket. Both validity endpoints are
inclusive. Keep the parsed chain for the current connection's RSA policy. -/
private def restorableChain? (identity : Identity) (requested : Bool) (now : Int) :
    Option (TLS13.X509.Certificate × Array TLS13.X509.Certificate) :=
  if !requested then none
  else match identity.certificates.mapM TLS13.X509.Certificate.decodePeer with
    | .error _ => none
    | .ok certificates => match certificates[0]? with
      | none => none
      | some leaf =>
        if certificates.all (fun c => c.tbsCertificate.version == .v3) ∧
            requestSPKICompatible leaf.tbsCertificate.subjectPublicKeyInfo ∧
            leaf.tbsCertificate.validity.notBefore.unixSeconds * 1000000000 ≤ now ∧
            now ≤ leaf.tbsCertificate.validity.notAfter.unixSeconds * 1000000000 then
          some (leaf, certificates)
        else none

def restorable (identity : Identity) (requested : Bool) (now : Int) : Bool :=
  identity.certificates.isEmpty || (restorableChain? identity requested now).isSome

/-- Recheck current receiving limits, even when the provider authenticated a
ticket originally issued under a more permissive policy. -/
def restorableWithPolicy (identity : Identity) (requested : Bool) (now : Int)
    (allowWeakRSA : Bool) (maximumPeerRSABits : Nat)
    (profile : CompatProfile := .strict) : Bool :=
  identity.certificates.isEmpty || (restorableChain? identity requested now).any fun (leaf, certs) =>
    certs.all (rsaWithinLimit maximumPeerRSABits) &&
    match leaf.tbsCertificate.subjectPublicKeyInfo.key with
    | .rsa key => TLS13.X509.RSA.validPeerKey key allowWeakRSA
    | .p224 _ => profile == .go124
    | .unsupported => false
    | _ => true

def restorableWithRSA (identity : Identity) (requested : Bool) (now : Int)
    (allowWeakRSA : Bool) : Bool :=
  restorableWithPolicy identity requested now allowWeakRSA TLS13.X509.RSA.maxRSABits

theorem restorableWithPolicy_restorable {identity : Identity} {requested allowWeakRSA : Bool}
    {now : Int} {maximum : Nat} {profile : CompatProfile}
    (accepted : restorableWithPolicy identity requested now allowWeakRSA maximum profile = true) :
    restorable identity requested now = true := by
  unfold restorableWithPolicy at accepted
  unfold restorable
  cases h : restorableChain? identity requested now <;> simp_all

theorem restorableWithRSA_restorable {identity : Identity} {requested allowWeakRSA : Bool} {now : Int}
    (accepted : restorableWithRSA identity requested now allowWeakRSA = true) :
    restorable identity requested now = true :=
  restorableWithPolicy_restorable accepted

theorem restorable_empty {identity : Identity} (requested : Bool) (now : Int)
    (empty : identity.certificates.isEmpty = true) : restorable identity requested now = true := by
  simp only [restorable, empty, Bool.true_or]

theorem restorable_source {identity : Identity} {now : Int}
    (nonempty : identity.certificates.isEmpty = false)
    (accepted : restorable identity true now = true) :
    ∃ certificates leaf,
      identity.certificates.mapM TLS13.X509.Certificate.decodePeer = .ok certificates ∧
      certificates[0]? = some leaf ∧
      certificates.all (fun c => c.tbsCertificate.version == .v3) = true ∧
      requestSPKICompatible leaf.tbsCertificate.subjectPublicKeyInfo = true ∧
      leaf.tbsCertificate.validity.notBefore.unixSeconds * 1000000000 ≤ now ∧
      now ≤ leaf.tbsCertificate.validity.notAfter.unixSeconds * 1000000000 := by
  simp only [restorable, nonempty, Bool.false_or, restorableChain?, Bool.not_true,
    Bool.false_eq_true, ite_false] at accepted
  split at accepted
  · cases accepted
  · rename_i certificates decoded
    split at accepted
    · cases accepted
    · rename_i leaf selected
      split at accepted
      · exact ⟨certificates, leaf, decoded, selected, by assumption⟩
      · cases accepted

private theorem bind_ok_ex {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem encodeListTLS13_roundtrip {identity : Identity} {bytes : ByteArray}
    (encoded : encodeListTLS13 identity = .ok bytes) : decodeListTLS13 bytes = .ok identity := by
  unfold encodeListTLS13 at encoded
  split at encoded
  · cases encoded
  · rename_i wire source
    split at encoded
    · cases encoded
    · split at encoded
      · rename_i recovered decoded
        split at encoded
        · rename_i equal
          have same : recovered = identity := eq_of_beq equal
          cases encoded
          simpa only [same] using decoded
        · cases encoded
      · cases encoded

theorem encodeListTLS13_minimum {identity : Identity} {bytes : ByteArray}
    (encoded : encodeListTLS13 identity = .ok bytes) : 3 ≤ bytes.size := by
  unfold encodeListTLS13 at encoded
  split at encoded
  · cases encoded
  · rename_i wire source
    split at encoded
    · cases encoded
    · rename_i bounded
      split at encoded
      · split at encoded
        · cases encoded; omega
        · cases encoded
      · cases encoded

abbrev Hash := TLS13.X509.RSA.PeerHash

inductive Scheme where
  | ecdsa (hash : Hash)
  | rsaPKCS1 (hash : Hash)
  | rsaPSS (hash : TLS13.X509.RSA.Hash)
  | ed25519
  deriving Repr, BEq, DecidableEq

/-- Exact pinned non-FIPS receiving offer, including SHA-1 for TLS 1.2. -/
def offeredSchemes : Array UInt16 :=
  #[0x0804,0x0403,0x0807,0x0805,0x0806,0x0401,0x0501,0x0601,0x0503,0x0603,0x0201,0x0203]

def scheme? : UInt16 → Option Scheme
  | 0x0203 => some (.ecdsa .sha1) | 0x0403 => some (.ecdsa .sha256)
  | 0x0503 => some (.ecdsa .sha384) | 0x0603 => some (.ecdsa .sha512)
  | 0x0201 => some (.rsaPKCS1 .sha1) | 0x0401 => some (.rsaPKCS1 .sha256)
  | 0x0501 => some (.rsaPKCS1 .sha384) | 0x0601 => some (.rsaPKCS1 .sha512)
  | 0x0804 => some (.rsaPSS .sha256) | 0x0805 => some (.rsaPSS .sha384)
  | 0x0806 => some (.rsaPSS .sha512) | 0x0807 => some .ed25519
  | _ => none

def tls13Allowed : Scheme → Bool
  | .ecdsa .sha1 | .rsaPKCS1 _ => false
  | _ => true

private def verifyEC (curve : HaclStar.ECDSA.Curve) (hash : Hash)
    (point prepared signature : ByteArray) : Bool :=
  prepared.size == hash.length &&
    match TLS13.X509.Signature.parseECDSASignature curve signature with
    | .ok (r,s) => HaclStar.ECDSA.verifyHandshakeDigest curve point prepared r s
    | .error _ => false

/-- Raw public-key verification. Certificate callers must also enforce
`requestSPKICompatible` before discarding the AlgorithmIdentifier.
TLS 1.3 binds ECDSA hash schemes to exact curves. Go compatibility admits
independent digest and curve choices, including legacy P-224. -/
def verifyPrepared (scheme : Scheme) (key : TLS13.X509.PublicKey)
    (prepared signature : ByteArray) (allowWeakRSA : Bool := false)
    (profile : CompatProfile := .strict) : Bool :=
  match scheme, key with
  | .ecdsa hash, .p224 point => profile == .go124 && verifyEC .p224 hash point prepared signature
  | .ecdsa hash, .p256 point => (profile == .go124 || hash == .sha256) && verifyEC .p256 hash point prepared signature
  | .ecdsa hash, .p384 point => (profile == .go124 || hash == .sha384) && verifyEC .p384 hash point prepared signature
  | .ecdsa hash, .p521 point => (profile == .go124 || hash == .sha512) && verifyEC .p521 hash point prepared signature
  | .rsaPKCS1 hash, .rsa key => TLS13.X509.RSA.verifyPeerPKCS1 key hash prepared signature allowWeakRSA
  | .rsaPSS hash, .rsa key => TLS13.X509.RSA.verifyPeerPSS key hash prepared signature allowWeakRSA
  | .ed25519, .ed25519 key => HaclStar.Signature.ed25519 key prepared signature
  | _, _ => false

/-- Request-only CertificateVerify, retaining the SPKI algorithm restrictions. -/
@[expose] def verifyRequested (scheme : Scheme) (spki : TLS13.X509.SubjectPublicKeyInfo)
    (prepared signature : ByteArray) (allowWeakRSA : Bool := false)
    (profile : CompatProfile := .strict) : Bool :=
  requestSPKICompatible spki && verifyPrepared scheme spki.key prepared signature allowWeakRSA profile

def tls13Prepared (scheme : Scheme) (content : ByteArray) : Option ByteArray :=
  match scheme with
  | .ed25519 => some content
  | .ecdsa .sha256 | .rsaPSS .sha256 => some (HaclStar.sha256 content)
  | .ecdsa .sha384 | .rsaPSS .sha384 => some (HaclStar.sha384 content)
  | .ecdsa .sha512 | .rsaPSS .sha512 => some (HaclStar.sha512 content)
  | _ => none

theorem tls13Prepared_allowed {scheme : Scheme} {content prepared : ByteArray}
    (accepted : tls13Prepared scheme content = some prepared) : tls13Allowed scheme = true := by
  cases scheme with
  | ed25519 => rfl
  | rsaPSS hash => cases hash <;> rfl
  | rsaPKCS1 hash => cases accepted
  | ecdsa hash => cases hash <;> simp_all [tls13Prepared, tls13Allowed]

theorem verifyPrepared_unsupported (scheme : Scheme) (prepared signature : ByteArray) :
    verifyPrepared scheme .unsupported prepared signature = false := by
  cases scheme <;> rfl

theorem tls13Prepared_ed25519 (content : ByteArray) : tls13Prepared .ed25519 content = some content := by
  simp only [tls13Prepared]

end Tls.PeerCertificate
