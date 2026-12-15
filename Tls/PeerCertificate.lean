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

/-- Leaf CertificateEntry extensions follow the receiving contract: unknown
extensions are ignored, repeated OCSP replaces the previous value, and repeated
SCT lists append. Nonleaf entries receive framing checks only. -/
def decodeLeafExtensions (bytes : ByteArray) (identity : Identity) : Except String Identity := do
  let mut identity := identity
  let mut cursor : Handshake.Reader := {bytes}
  for _ in [:bytes.size] do
    if cursor.atEnd then break
    let (kind, rest) ← cursor.readUInt16
    let (data, rest) ← rest.readVector16
    cursor := rest
    let reader : Handshake.Reader := {bytes := data}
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
  cursor.requireEnd "CertificateEntry extensions"
  pure identity

/-- Shared TLS 1.3 and session-ticket certificate_list codec. This deliberately
bypasses the generic extension parser, whose duplicate-extension prohibition
is inappropriate for CertificateEntry. -/
def decodeListTLS13 (bytes : ByteArray) : Except String Identity := do
  let (list, rest) ← ({bytes} : Handshake.Reader).readVector24
  rest.requireEnd "certificate list"
  let mut cursor : Handshake.Reader := {bytes := list}
  let mut identity : Identity := {}
  for _ in [:list.size] do
    if cursor.atEnd then break
    let (certificate, next) ← cursor.readVector24
    let (extensions, next) ← next.readVector16
    if identity.certificates.isEmpty then
      identity ← decodeLeafExtensions extensions identity
    else
      let mut fields : Handshake.Reader := {bytes := extensions}
      for _ in [:extensions.size] do
        if fields.atEnd then break
        let (_, next) ← fields.readUInt16
        let (_, next) ← next.readVector16
        fields := next
      fields.requireEnd "nonleaf CertificateEntry extensions"
    identity := {identity with certificates := identity.certificates.push certificate}
    cursor := next
  cursor.requireEnd "certificate entries"
  pure identity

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

private def decodeBodyTLS13 (body : ByteArray) : Except String Identity := do
  let (context, reader) ← ({bytes := body} : Handshake.Reader).readVector8
  unless context.isEmpty do throw "nonempty Certificate request context"
  decodeListTLS13 (body.extract reader.offset body.size)

def decodeTLS13 (message : Handshake.Message) : Except String Identity :=
  if message.msgType != Handshake.certificateType then .error "expected Certificate"
  else if message.body.size > maxCertificateBody then .error "Certificate body exceeds limit"
  else decodeBodyTLS13 message.body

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

theorem decodeTLS13_bound {message : Handshake.Message} {identity : Identity}
    (accepted : decodeTLS13 message = .ok identity) : message.body.size ≤ maxCertificateBody := by
  unfold decodeTLS13 at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · omega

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
  | _ => true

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
    if rsaWithinLimit maxRSABits certificate then .ok certificate
    else .error (.badCertificate "RSA modulus exceeds configured maximum")

theorem parseForAdmission_source {bytes : ByteArray} {maximum : Nat}
    {certificate : TLS13.X509.Certificate}
    (accepted : parseForAdmission bytes maximum = .ok certificate) :
    TLS13.X509.Certificate.decodePeer bytes = .ok certificate ∧
      rsaWithinLimit maximum certificate = true := by
  unfold parseForAdmission at accepted
  split at accepted
  · cases accepted
  · rename_i parsed decoded
    split at accepted
    · rename_i bounded
      cases accepted
      exact ⟨decoded, bounded⟩
    · cases accepted

/-- Every DER is parsed and every RSA modulus checked before leaf-family
admission. RequestClientCert imposes no PKIX, time or EKU policy. -/
def admit (identity : Identity) (maxRSABits : Nat := TLS13.X509.RSA.maxRSABits) :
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

/-- Parse every DER in a requested ticket and retain the unexpired leaf
for the current connection's key policy check. -/
private def restorableLeaf? (identity : Identity) (requested : Bool) (now : Int) :
    Option TLS13.X509.Certificate :=
  if !requested then none
  else match identity.certificates.mapM TLS13.X509.Certificate.decodePeer with
    | .error _ => none
    | .ok certificates => match certificates[0]? with
      | none => none
      | some leaf =>
        if now ≤ leaf.tbsCertificate.validity.notAfter.unixSeconds * 1000000000 then some leaf else none

/-- Request mode, parsing and expiry conditions shared by all RSA policies. -/
def restorable (identity : Identity) (requested : Bool) (now : Int) : Bool :=
  identity.certificates.isEmpty || (restorableLeaf? identity requested now).isSome

/-- A ticket replaces fresh proof of possession. Reapply the same RSA key
checks as CertificateVerify to the previously authenticated leaf. -/
def restorableWithRSA (identity : Identity) (requested : Bool) (now : Int)
    (allowWeakRSA : Bool) : Bool :=
  identity.certificates.isEmpty || (restorableLeaf? identity requested now).any fun leaf =>
    match leaf.tbsCertificate.subjectPublicKeyInfo.key with
    | .rsa key => TLS13.X509.RSA.validPeerKey key allowWeakRSA
    | _ => true

theorem restorableWithRSA_restorable {identity : Identity} {requested allowWeakRSA : Bool} {now : Int}
    (accepted : restorableWithRSA identity requested now allowWeakRSA = true) :
    restorable identity requested now = true := by
  unfold restorableWithRSA at accepted
  unfold restorable
  cases h : restorableLeaf? identity requested now <;> simp_all

theorem restorable_empty {identity : Identity} (requested : Bool) (now : Int)
    (empty : identity.certificates.isEmpty = true) : restorable identity requested now = true := by
  simp only [restorable, empty, Bool.true_or]

theorem restorable_source {identity : Identity} {now : Int}
    (nonempty : identity.certificates.isEmpty = false)
    (accepted : restorable identity true now = true) :
    ∃ certificates leaf,
      identity.certificates.mapM TLS13.X509.Certificate.decodePeer = .ok certificates ∧
      certificates[0]? = some leaf ∧
      now ≤ leaf.tbsCertificate.validity.notAfter.unixSeconds * 1000000000 := by
  simp only [restorable, nonempty, Bool.false_or, restorableLeaf?, Bool.not_true,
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

/-- `prepared` is the selected digest, except Ed25519 receives the original
signed content. Receiving ECDSA dispatches by key family, independently of the
scheme's named curve. Existing server scheme selection is unchanged. -/
def verifyPrepared (scheme : Scheme) (key : TLS13.X509.PublicKey)
    (prepared signature : ByteArray) (allowWeakRSA : Bool := false) : Bool :=
  match scheme, key with
  | .ecdsa hash, .p224 point => verifyEC .p224 hash point prepared signature
  | .ecdsa hash, .p256 point => verifyEC .p256 hash point prepared signature
  | .ecdsa hash, .p384 point => verifyEC .p384 hash point prepared signature
  | .ecdsa hash, .p521 point => verifyEC .p521 hash point prepared signature
  | .rsaPKCS1 hash, .rsa key => TLS13.X509.RSA.verifyPeerPKCS1 key hash prepared signature allowWeakRSA
  | .rsaPSS hash, .rsa key => TLS13.X509.RSA.verifyPeerPSS key hash prepared signature allowWeakRSA
  | .ed25519, .ed25519 key => HaclStar.Signature.ed25519 key prepared signature
  | _, _ => false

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
