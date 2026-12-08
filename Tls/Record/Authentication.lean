module

public import Tls.Record.Laws
public import Tls.Authentication.Role
import all Tls.Record
import all Tls.Record.Laws

set_option backward.do.legacy true

public section

namespace Tls.Record

private theorem outer_type_eq (contentType : ContentType)
    (accepted : ¬(contentType != .applicationData) = true) : contentType = .applicationData := by
  cases contentType
  · exact False.elim (accepted rfl)
  · exact False.elim (accepted rfl)
  · exact False.elim (accepted rfl)
  · rfl

/-- The byte-level authentication query made by one successful record read. -/
structure Opened (keys next : TrafficKeys) (record : RawRecord) (plaintext : Plaintext) where
  nonce : ByteArray
  inner : ByteArray
  typePosition : Nat
  nonceChecked : keys.nonce = .ok nonce
  decrypted : keys.suite.decrypt keys.key nonce record.header record.fragment = some inner
  advanced : advance keys = .ok next
  outerType : record.contentType = .applicationData
  version : record.legacyVersion = legacyRecordVersion
  innerLength : inner.size = record.fragment.size - aeadTagLength
  bounded : inner.size ≤ maxInnerPlaintextLength
  typeFound : findInnerContentType inner = some typePosition
  typeDecoded : ContentType.ofUInt8? (inner.get! typePosition) = some plaintext.contentType
  fragment : plaintext.fragment = inner.extract 0 typePosition
  padding : plaintext.paddingLength = inner.size - typePosition - 1

theorem open_has_authenticated_bytes (keys next : TrafficKeys) (record : RawRecord) (plaintext : Plaintext)
    (opened : «open» keys record = .ok (next, plaintext)) : Nonempty (Opened keys next record plaintext) := by
  unfold «open» at opened
  split at opened
  · cases opened
  · split at opened
    · cases opened
    · rename_i outer
      split at opened
      · cases opened
      · rename_i version
        split at opened
        · cases opened
        · split at opened
          · cases opened
          · split at opened
            · cases opened
            · rename_i advanced advanceEq
              split at opened
              · cases opened
              · rename_i nonce nonceEq
                split at opened
                · cases opened
                · rename_i inner decrypted
                  split at opened
                  · cases opened
                  · rename_i length
                    split at opened
                    · cases opened
                    · rename_i bounded
                      split at opened
                      · cases opened
                      · rename_i position found
                        split at opened
                        · cases opened
                        · rename_i contentType decoded
                          split at opened
                          · cases opened
                          · cases opened
                            exact ⟨⟨nonce, inner, position, nonceEq, decrypted, advanceEq,
                              outer_type_eq _ outer,
                              by simpa using version,
                              by simpa using length, by omega, found, decoded, rfl, rfl⟩⟩

/-- An observed honest encryption, with its exact directional key and header. -/
structure Encryption where
  session : Nat
  sender : Nat
  role : Tls.Authentication.Role
  epoch : Nat
  suite : CipherSuite
  key : ByteArray
  nonce : ByteArray
  header : ByteArray
  inner : ByteArray
  ciphertext : ByteArray
  encrypted : suite.encrypt key nonce header inner = ciphertext

/-- A successful call to the executable record writer. -/
structure SealSource where
  keys : TrafficKeys
  next : TrafficKeys
  contentType : ContentType
  fragment : ByteArray
  paddingLength : Nat
  wire : ByteArray
  sealed : «seal» keys contentType fragment paddingLength = .ok (next, wire)

def SealSource.encryption (source : SealSource) (sender session : Nat)
    (role : Tls.Authentication.Role) (epoch : Nat) : Encryption where
  session := session
  sender := sender
  role := role
  epoch := epoch
  suite := source.keys.suite
  key := source.keys.key
  nonce := nonceOf source.keys.iv source.keys.seq
  header := encodeHeader .applicationData legacyRecordVersion
    (source.fragment.size + 1 + source.paddingLength + aeadTagLength)
  inner := innerPlaintext source.contentType source.fragment source.paddingLength
  ciphertext := sealedCiphertext source.keys source.contentType source.fragment
    source.paddingLength (nonceOf source.keys.iv source.keys.seq)
  encrypted := rfl

theorem SealSource.nonce (source : SealSource) (sender session : Nat)
    (role : Tls.Authentication.Role) (epoch : Nat) :
    source.keys.nonce = .ok (source.encryption sender session role epoch).nonce :=
  seal_nonce source.sealed

private theorem seal_wire_bytes {keys next : TrafficKeys} {contentType : ContentType}
    {fragment wire : ByteArray} {paddingLength : Nat}
    (sealed : «seal» keys contentType fragment paddingLength = .ok (next, wire)) :
    wire = encodeHeader .applicationData legacyRecordVersion
      (fragment.size + 1 + paddingLength + aeadTagLength) ++
      sealedCiphertext keys contentType fragment paddingLength (nonceOf keys.iv keys.seq) := by
  have canonical := seal_nonce sealed
  unfold «seal» at sealed
  repeat' first | split at sealed | cases sealed
  rename_i nonce checked _ _
  have same := Except.ok.inj (checked.symm.trans canonical)
  rw [same]

theorem SealSource.wire_bytes (source : SealSource) (sender session : Nat)
    (role : Tls.Authentication.Role) (epoch : Nat) :
    source.wire = (source.encryption sender session role epoch).header ++
      (source.encryption sender session role epoch).ciphertext :=
  seal_wire_bytes source.sealed

theorem SealSource.advances (source : SealSource) :
    source.next = { source.keys with seq := source.keys.seq + 1 } ∧
      source.next.seq.toNat = source.keys.seq.toNat + 1 :=
  ⟨seal_keys source.sealed, seal_seq_succ source.sealed⟩

theorem SealSource.interpreted (source : SealSource) (sender session : Nat)
    (role : Tls.Authentication.Role) (epoch : Nat) {position : Nat} {contentType : ContentType}
    (found : findInnerContentType (source.encryption sender session role epoch).inner = some position)
    (decoded : ContentType.ofUInt8?
      ((source.encryption sender session role epoch).inner.get! position) = some contentType) :
    source.contentType = contentType ∧
      (source.encryption sender session role epoch).inner.extract 0 position = source.fragment ∧
      (source.encryption sender session role epoch).inner.size - position - 1 = source.paddingLength := by
  change findInnerContentType
    (innerPlaintext source.contentType source.fragment source.paddingLength) = some position at found
  rw [findInnerContentType_innerPlaintext] at found
  have positionEq := Option.some.inj found
  rw [← positionEq] at decoded ⊢
  change ContentType.ofUInt8?
    ((innerPlaintext source.contentType source.fragment source.paddingLength).get! source.fragment.size) =
    some contentType at decoded
  rw [get!_innerPlaintext_type, ContentType.ofUInt8?_toUInt8] at decoded
  exact ⟨Option.some.inj decoded, extract_innerPlaintext ..,
    by simp only [encryption, size_innerPlaintext]; omega⟩

/-- Application-assigned ownership of one concrete record-writing call. -/
structure RegisteredSeal where
  sender : Nat
  session : Nat
  role : Tls.Authentication.Role
  epoch : Nat
  source : SealSource

def RegisteredSeal.encryption (registered : RegisteredSeal) : Encryption :=
  registered.source.encryption registered.sender registered.session registered.role registered.epoch

def SealOrigins (sources : List RegisteredSeal) (history : List Encryption) : Prop :=
  ∀ event ∈ history, ∃ source ∈ sources, source.encryption = event

theorem seal_origins (sources : List RegisteredSeal) :
    SealOrigins sources (sources.map RegisteredSeal.encryption) := by
  intro event member
  exact List.mem_map.mp member

/-- The encryption history before an explicit position in a finite schedule. -/
def PriorSealHistory (schedule : List RegisteredSeal) (position : Nat)
    (history : List Encryption) : Prop :=
  position ≤ schedule.length ∧
    history = (schedule.take position).map RegisteredSeal.encryption

theorem PriorSealHistory.origins {schedule : List RegisteredSeal} {position : Nat}
    {history : List Encryption} (prior : PriorSealHistory schedule position history) :
    SealOrigins (schedule.take position) history := by
  rw [prior.2]
  exact seal_origins _

theorem SealOrigins.executable {sources : List RegisteredSeal} {history : List Encryption}
    (origins : SealOrigins sources history) {event : Encryption} (member : event ∈ history) :
    ∃ registered ∈ sources,
      event = registered.source.encryption registered.sender registered.session
        registered.role registered.epoch ∧
      registered.source.keys.nonce = .ok event.nonce ∧
      registered.source.wire = event.header ++ event.ciphertext := by
  obtain ⟨registered, source, equal⟩ := origins event member
  subst event
  exact ⟨registered, source, rfl, registered.source.nonce ..,
    registered.source.wire_bytes ..⟩

theorem SealOrigins.application_source {sources : List RegisteredSeal} {history : List Encryption}
    (origins : SealOrigins sources history) {event : Encryption} (member : event ∈ history)
    {position : Nat} {bytes : ByteArray}
    (found : findInnerContentType event.inner = some position)
    (decoded : ContentType.ofUInt8? (event.inner.get! position) = some .applicationData)
    (fragment : bytes = event.inner.extract 0 position) :
    ∃ registered ∈ sources, registered.encryption = event ∧
      registered.source.contentType = .applicationData ∧
      bytes = registered.source.fragment ∧
      registered.source.wire = event.header ++ event.ciphertext := by
  obtain ⟨registered, sourceMember, equal⟩ := origins event member
  subst event
  obtain ⟨contentType, bytes, _⟩ := registered.source.interpreted
    registered.sender registered.session registered.role registered.epoch found decoded
  exact ⟨registered, sourceMember, rfl, contentType, fragment.trans bytes,
    registered.source.wire_bytes ..⟩

/-- Integrity for the finite collection of decryption queries under study.
The premise is restricted to uncompromised keys and successful queries; it
does not assert global invertibility or collision freedom of byte strings. -/
def QueryIntegrity (history : List Encryption)
    (secretKey : ByteArray → Prop) (queries : List (TrafficKeys × RawRecord)) : Prop :=
  ∀ keys record, (keys, record) ∈ queries → secretKey keys.key →
    ∀ nonce inner, keys.nonce = .ok nonce →
      keys.suite.decrypt keys.key nonce record.header record.fragment = some inner →
      ∃ event ∈ history, event.key = keys.key ∧ event.nonce = nonce ∧
        event.header = record.header ∧ event.inner = inner ∧ event.ciphertext = record.fragment ∧
        event.suite = keys.suite

theorem open_has_encryption_origin (keys next : TrafficKeys) (record : RawRecord) (plaintext : Plaintext)
    (history : List Encryption) (secretKey : ByteArray → Prop) (queries : List (TrafficKeys × RawRecord))
    (integrity : QueryIntegrity history secretKey queries) (queried : (keys, record) ∈ queries)
    (secret : secretKey keys.key) (opened : «open» keys record = .ok (next, plaintext)) :
    ∃ event ∈ history, ∃ typePosition,
      event.key = keys.key ∧ keys.nonce = .ok event.nonce ∧ event.header = record.header ∧
      event.ciphertext = record.fragment ∧ findInnerContentType event.inner = some typePosition ∧
      ContentType.ofUInt8? (event.inner.get! typePosition) = some plaintext.contentType ∧
      plaintext.fragment = event.inner.extract 0 typePosition ∧
      plaintext.paddingLength = event.inner.size - typePosition - 1 ∧ event.suite = keys.suite := by
  obtain ⟨evidence⟩ := open_has_authenticated_bytes keys next record plaintext opened
  obtain ⟨event, member, key, nonce, header, inner, ciphertext, suite⟩ :=
    integrity keys record queried secret evidence.nonce evidence.inner evidence.nonceChecked evidence.decrypted
  refine ⟨event, member, evidence.typePosition, key, ?_, header, ciphertext, ?_, ?_, ?_, ?_, suite⟩
  · simpa only [nonce] using evidence.nonceChecked
  · simpa only [inner] using evidence.typeFound
  · simpa only [inner] using evidence.typeDecoded
  · simpa only [inner] using evidence.fragment
  · simpa only [inner] using evidence.padding

end Tls.Record
