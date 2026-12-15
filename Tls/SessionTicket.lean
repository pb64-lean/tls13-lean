module

public import Tls.Handshake
public import HaclStar.AesGcm
public import HaclStar.ConstantTime
public import HaclStar.Hmac
public import TLS13.KeySchedule

set_option backward.do.legacy true

public section

namespace Tls.SessionTicket

/-- The anonymous server session shared with an authenticated ticket provider.
The provider owns ticket authentication and encoding; these executable rules own
TLS version, expiry, cipher-hash admission and the PSK binder. -/
structure Session where
  version : UInt16
  cipherSuite : UInt16
  createdAt : UInt64
  /-- The first ticket's creation time survives every renewal. -/
  originalCreatedAt : UInt64 := createdAt
  secret : ByteArray
  extMasterSecret : Bool
  peerCertificates : Array ByteArray := #[]
  ocspResponse : ByteArray := .empty
  signedCertificateTimestamps : Array ByteArray := #[]
  deriving Inhabited, BEq

/-- Pure, per-connection capability supplied by the listener. Callbacks capture
its key snapshot and independent ticket IV. The engine drops this capability
when its final server flight has been constructed. -/
structure Config where
  «open» : ByteArray → Option Session
  «seal» : Session → Option ByteArray
  timeNanoseconds : Int
  ageAdd : ByteArray
  /-- Set by Server.start from the current connection's policy, independent
  of the policy in force when the ticket was issued. -/
  allowWeakRSA : Bool := false
  deriving Inhabited

def createdNanoseconds (createdAt : UInt64) : Int :=
  let seconds := Int.ofNat createdAt.toNat
  (if createdAt.toNat < 2^63 then seconds else seconds - 2^64) * 1000000000

def unixSeconds (now : Int) : UInt64 :=
  UInt64.ofNat (((now / 1000000000) % 2^64).toNat)

def expired (now : Int) (createdAt : UInt64) : Bool :=
  now - createdNanoseconds createdAt > 604800000000000

/-! ## Authenticated, versioned server tickets

The wire image is keyId[4] || nonce[12] || ciphertext || GCM tag[16].
The domain separator and key ID are authenticated as additional data. All
integers in the plaintext are big-endian, with a single encoding per field.
Listeners must scope keys to a single authentication policy and use a fresh
nonce for each issuance under a given AES key. -/

structure TicketKey where
  keyId : ByteArray
  secret : ByteArray

structure KeyRing where
  /-- The first entry encrypts. Older entries can still decrypt. -/
  keys : Array TicketKey

def KeyRing.valid (ring : KeyRing) : Bool := Id.run do
  if ring.keys.isEmpty then return false
  let mut ids := #[]
  for key in ring.keys do
    if key.keyId.size != 4 || key.secret.size != 32 || ids.contains key.keyId then return false
    ids := ids.push key.keyId
  return true

private def appendTime (out : ByteArray) (time : UInt64) : ByteArray := Id.run do
  let mut out := out
  for i in [:8] do
    out := out.push (time >>> ((7 - i) * 8).toUInt64).toUInt8
  return out

private def readTime (cursor : Handshake.Reader) : Option (UInt64 × Handshake.Reader) := do
  let (hi, cursor) ← cursor.readUInt32.toOption
  let (lo, cursor) ← cursor.readUInt32.toOption
  return (hi.toUInt64 <<< 32 ||| lo.toUInt64, cursor)

private def appendArray (out : ByteArray) (items : Array ByteArray) : Option ByteArray := do
  let mut out := out ++ (← (Handshake.encodeLength16 items.size).toOption)
  for item in items do
    guard (out.size + 2 + item.size ≤ HaclStar.AesGcm.maxPlaintextBytes)
    out := out ++ (← (Handshake.encodeVector16 item).toOption)
  return out

private def readArray (cursor : Handshake.Reader) : Option (Array ByteArray × Handshake.Reader) := do
  let (count, start) ← cursor.readUInt16.toOption
  guard (2 * count.toNat ≤ start.remaining)
  let mut cursor := start
  let mut items := #[]
  for _ in [:count.toNat] do
    let (item, next) ← cursor.readVector16.toOption
    items := items.push item
    cursor := next
  return (items, cursor)

private def encodeSession (session : Session) : Option ByteArray := do
  let header := Handshake.appendUInt16 (Handshake.appendUInt16 .empty session.version) session.cipherSuite
  let header := appendTime (appendTime header session.createdAt) session.originalCreatedAt
  guard (!session.secret.isEmpty)
  let secret ← (Handshake.encodeVector8 session.secret).toOption
  let out ← appendArray ((header ++ secret).push (if session.extMasterSecret then 1 else 0))
    session.peerCertificates
  guard (out.size + 2 + session.ocspResponse.size ≤ HaclStar.AesGcm.maxPlaintextBytes)
  let ocsp ← (Handshake.encodeVector16 session.ocspResponse).toOption
  appendArray (out ++ ocsp) session.signedCertificateTimestamps

private def decodeSession (bytes : ByteArray) : Option Session := do
  let (version, cursor) ← ({bytes} : Handshake.Reader).readUInt16.toOption
  let (cipherSuite, cursor) ← cursor.readUInt16.toOption
  let (createdAt, cursor) ← readTime cursor
  let (originalCreatedAt, cursor) ← readTime cursor
  let (secret, cursor) ← cursor.readVector8.toOption
  let (flag, cursor) ← cursor.readUInt8.toOption
  guard (!secret.isEmpty && flag ≤ 1)
  let (peerCertificates, cursor) ← readArray cursor
  let (ocspResponse, cursor) ← cursor.readVector16.toOption
  let (signedCertificateTimestamps, cursor) ← readArray cursor
  guard cursor.atEnd
  return {
    version, cipherSuite, createdAt, originalCreatedAt, secret, extMasterSecret := flag == 1
    peerCertificates, ocspResponse, signedCertificateTimestamps}

private def ticketAAD (keyId : ByteArray) : ByteArray :=
  "tls13-lean session ticket v1".toUTF8 ++ keyId

def sealAuthenticated (ring : KeyRing) (nonce12 : ByteArray) (session : Session) : Option ByteArray := do
  guard (ring.valid && nonce12.size == 12)
  let key ← ring.keys[0]?
  let plaintext ← encodeSession session
  let ciphertext ← (HaclStar.AesGcm.seal .aes256 key.secret nonce12 (ticketAAD key.keyId) plaintext).toOption
  return key.keyId ++ nonce12 ++ ciphertext

def openAuthenticated (ring : KeyRing) (ticket : ByteArray) : Option Session := do
  guard (ring.valid && 32 ≤ ticket.size && ticket.size ≤ HaclStar.AesGcm.maxPlaintextBytes + 32)
  let keyId := ticket.extract 0 4
  let key ← ring.keys.find? (·.keyId == keyId)
  let plaintext ← (HaclStar.AesGcm.open .aes256 key.secret (ticket.extract 4 16)
    (ticketAAD keyId) (ticket.extract 16 ticket.size)).toOption
  decodeSession plaintext

private def validTimes (now skew : Int) (session : Session) : Bool :=
  0 ≤ skew && createdNanoseconds session.createdAt ≤ now + skew &&
  createdNanoseconds session.originalCreatedAt ≤ now + skew &&
  createdNanoseconds session.originalCreatedAt ≤ createdNanoseconds session.createdAt + skew &&
  !expired now session.createdAt && !expired now session.originalCreatedAt

/-- One connection's ticket capability. Check both clocks here so the
generic provider's admission and expiry rules remain unchanged. -/
def authenticatedConfig (ring : KeyRing) (nonce12 ageAdd4 : ByteArray)
    (nowNanoseconds : Int) (maxClockSkewNanos : Int := 60_000_000_000) : Config where
  «open» := fun ticket => do
    let session ← openAuthenticated ring ticket
    if validTimes nowNanoseconds maxClockSkewNanos session then some session else none
  «seal» := fun session => do
    guard (ageAdd4.size == 4 && validTimes nowNanoseconds maxClockSkewNanos session)
    sealAuthenticated ring nonce12 session
  timeNanoseconds := nowNanoseconds
  ageAdd := ageAdd4

structure Identity where
  label : ByteArray
  obfuscatedAge : UInt32
  deriving Inhabited, BEq

structure Offer where
  identities : Array Identity := #[]
  binders : Array ByteArray := #[]
  modes : ByteArray := .empty
  /-- Original complete handshake bytes through the identities vector. All
  enclosing lengths retain the values from the complete ClientHello. -/
  truncated : ByteArray := .empty
  deriving Inhabited

def Offer.dhe (offer : Offer) : Bool := offer.modes.data.toList.contains 1

/-- Pinned common syntax: nonempty identities/binders, PSK last, and a possibly
empty modes vector. Binder widths and count agreement are semantic checks. -/
def parseOffer (hello : Handshake.ClientHello) : Except String Offer := do
  if let some renegotiation := hello.extensions.toList.find? (·.extensionType == 65281) then
    let (_, rest) ← ({bytes := renegotiation.data} : Handshake.Reader).readVector8
    rest.requireEnd "renegotiation info"
  if let some early := hello.extensions.toList.find? (·.extensionType == Handshake.earlyDataExtension) then
    unless early.data.isEmpty do throw "nonempty early_data extension"
  let modes ← match hello.extensions.toList.find? (·.extensionType == Handshake.pskKeyExchangeModesExtension) with
    | none => pure ByteArray.empty
    | some ext => do
      let (value, rest) ← ({bytes := ext.data} : Handshake.Reader).readVector8
      rest.requireEnd "PSK modes"
      pure value
  let some ext := hello.extensions.toList.find? (·.extensionType == Handshake.preSharedKeyExtension)
    | return {modes}
  unless hello.extensions.toList.getLast?.map (·.extensionType) == some Handshake.preSharedKeyExtension do
    throw "pre_shared_key must be the last extension"
  let (identitiesBytes, rest) ← ({bytes := ext.data} : Handshake.Reader).readVector16
  let (binderBytes, rest) ← rest.readVector16
  rest.requireEnd "pre_shared_key"
  if identitiesBytes.isEmpty || binderBytes.isEmpty then throw "empty PSK vector"
  let mut identities := #[]
  let mut cursor : Handshake.Reader := {bytes := identitiesBytes}
  for _ in [:identitiesBytes.size] do
    if cursor.atEnd then break
    let (label, next) ← cursor.readVector16
    if label.isEmpty then throw "empty PSK identity"
    let (obfuscatedAge, next) ← next.readUInt32
    identities := identities.push {label, obfuscatedAge : Identity}
    cursor := next
  cursor.requireEnd "PSK identities"
  let mut binders := #[]
  cursor := {bytes := binderBytes}
  for _ in [:binderBytes.size] do
    if cursor.atEnd then break
    let (binder, next) ← cursor.readVector8
    if binder.isEmpty then throw "empty PSK binder"
    binders := binders.push binder
    cursor := next
  cursor.requireEnd "PSK binders"
  if hello.encoded.size < binderBytes.size + 2 then throw "invalid PSK transcript boundary"
  return {
    identities, binders, modes
    truncated := hello.encoded.extract 0 (hello.encoded.size - binderBytes.size - 2)}

inductive Error where
  | binderCount
  | binderMismatch
  deriving Inhabited, BEq, Repr

structure Selection where
  session : Session
  index : UInt16
  earlySecret : ByteArray
  deriving Inhabited

def constantTimeEq (left right : ByteArray) : Bool :=
  HaclStar.ConstantTime.bytesEqual left right

def binder (hash : TLS13.KeySchedule.Hash) (secret transcript : ByteArray) : ByteArray :=
  let early := TLS13.KeySchedule.earlySecretFor hash secret
  let binderKey := TLS13.KeySchedule.deriveSecretFor hash early "res binder" (hash.digest .empty)
  let finishedKey := TLS13.KeySchedule.expandLabelFor hash binderKey "finished" .empty hash.length
  hash.hmac finishedKey (hash.digest transcript)

def admissible (config : Config) (suite : CipherSuite) (session : Session) : Bool :=
  !session.secret.isEmpty && session.secret.size ≤ 255 &&
    session.version == Handshake.tls13Version && !expired config.timeNanoseconds session.createdAt &&
    (CipherSuite.ofCode? session.cipherSuite).any (fun previous => previous.hash == suite.hash)

/-- Ignore ineligible tickets, but fail immediately on the first eligible
identity's bad binder. Fuel counts identities, including rejected candidates. -/
def selectCandidates (config : Config) (suite : CipherSuite) (transcript : ByteArray) :
    Nat → Nat → List (Identity × ByteArray) → Except Error (Option Selection)
  | 0, _, _ => .ok none
  | _, _, [] => .ok none
  | fuel+1, index, (identity, offeredBinder) :: rest =>
    match config.open identity.label with
    | none => selectCandidates config suite transcript fuel (index+1) rest
    | some session =>
      if !admissible config suite session then selectCandidates config suite transcript fuel (index+1) rest
      else if constantTimeEq (binder suite.hash session.secret transcript) offeredBinder then
        .ok (some {
          session, index := index.toUInt16
          earlySecret := TLS13.KeySchedule.earlySecretFor suite.hash session.secret})
      else .error .binderMismatch

def select (config : Config) (suite : CipherSuite) (offer : Offer)
    (transcriptBeforeHello : ByteArray) : Except Error (Option Selection) :=
  if !offer.dhe then .ok none
  else if offer.identities.size != offer.binders.size then .error .binderCount
  else selectCandidates config suite (transcriptBeforeHello ++ offer.truncated) 5 0
    (offer.identities.toList.zip offer.binders.toList)

/-- Derive a fresh PSK using the predicted, framed client Finished. The NST is
not part of this transcript. The actual Finished still gates application reads. -/
def issueSession (config : Config) (suite : CipherSuite) (master transcript expectedFinished : ByteArray) :
    Option Session := do
  let finished ← (Handshake.encodeFinished expectedFinished suite.hash).toOption
  let resumption := TLS13.KeySchedule.deriveSecretFor suite.hash master "res master"
    (suite.hash.digest (transcript ++ finished.encoded))
  let secret := TLS13.KeySchedule.expandLabelFor suite.hash resumption "resumption" .empty suite.hash.length
  return {
    version := Handshake.tls13Version, cipherSuite := suite.code
    createdAt := unixSeconds config.timeNanoseconds, secret, extMasterSecret := false}

def ageAddValue (bytes : ByteArray) : Option UInt32 :=
  if bytes.size == 4 then some (UInt32.ofNat (bytes[0]!.toNat + bytes[1]!.toNat*256 +
      bytes[2]!.toNat*65536 + bytes[3]!.toNat*16777216))
  else none

def issue (config : Config) (suite : CipherSuite) (master transcript expectedFinished : ByteArray) :
    Option Handshake.Message := do
  let session ← issueSession config suite master transcript expectedFinished
  let ticket ← config.seal session
  let age ← ageAddValue config.ageAdd
  (Handshake.encodeNewSessionTicket 604800 age .empty ticket).toOption

end Tls.SessionTicket
