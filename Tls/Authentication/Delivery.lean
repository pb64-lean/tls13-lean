module

public import Tls.Authentication.Primitives
public import Tls.Record.Authentication
public import Tls.Client.Authentication
public import Tls.Server.Authentication
import all Tls.Record.Authentication

set_option backward.do.legacy true

public section

namespace Tls.Authentication

/-- Public identifiers assigned by the caller to a directional traffic epoch. -/
structure EpochIdentity where
  principal : Nat
  role : Role
  session : Nat
  epoch : Nat
  deriving DecidableEq

structure KeyAssignment where
  identity : EpochIdentity
  key : ByteArray

/-- Key separation only among the registrations in this finite execution. -/
def FiniteKeySeparation (assignments : List KeyAssignment) : Prop :=
  ∀ first ∈ assignments, ∀ second ∈ assignments,
    first.key = second.key → first.identity = second.identity

def encryptionIdentity (event : Record.Encryption) : EpochIdentity :=
  ⟨event.sender, event.role, event.session, event.epoch⟩

/-- Honest encryption calls are registered under their actual directional key. -/
def RegisteredEncryptions (assignments : List KeyAssignment)
    (history : List Record.Encryption) : Prop :=
  ∀ event ∈ history, KeyAssignment.mk (encryptionIdentity event) event.key ∈ assignments

/-- AEAD integrity for the concrete queries under consideration, interpreted
by a byte-level primitive model. `history` is the prior honest encryption
history supplied by the execution model, not a set of future encryptions. -/
def ModelQueryIntegrity (model : HaclStar.Model) (history : List Record.Encryption)
    (secretKey : ByteArray → Prop) (queries : List (Record.TrafficKeys × Record.RawRecord)) : Prop :=
  ∀ keys record, (keys, record) ∈ queries → secretKey keys.key →
    ∀ nonce inner, keys.nonce = .ok nonce →
      model.decryptFor keys.suite keys.key nonce record.header record.fragment = some inner →
      ∃ event ∈ history, event.key = keys.key ∧ event.nonce = nonce ∧
        event.header = record.header ∧ event.inner = inner ∧ event.ciphertext = record.fragment ∧
        event.suite = keys.suite

theorem model_query_integrity {model : HaclStar.Model} (ffi : model.Corresponds)
    {history : List Record.Encryption} {secretKey : ByteArray → Prop}
    {queries : List (Record.TrafficKeys × Record.RawRecord)}
    (integrity : ModelQueryIntegrity model history secretKey queries) :
    Record.QueryIntegrity history secretKey queries := by
  simpa only [ModelQueryIntegrity, Record.QueryIntegrity, HaclStar.Model.decryptFor_corresponds ffi] using integrity

/-- Exact origin of a successfully opened application's bytes. The identity
comes from finite, non-colliding key registrations; the bytes come from AEAD
integrity. Neither premise assumes that application delivery is authentic. -/
theorem record_has_peer_origin {model : HaclStar.Model} (ffi : model.Corresponds)
    {history : List Record.Encryption} {secretKey : ByteArray → Prop}
    {queries : List (Record.TrafficKeys × Record.RawRecord)}
    {assignments : List KeyAssignment} {identity : EpochIdentity}
    {keys next : Record.TrafficKeys} {record : Record.RawRecord} {plaintext : Record.Plaintext}
    (integrity : ModelQueryIntegrity model history secretKey queries)
    (separated : FiniteKeySeparation assignments)
    (registered : RegisteredEncryptions assignments history)
    (receiving : KeyAssignment.mk identity keys.key ∈ assignments)
    (queried : (keys, record) ∈ queries) (secret : secretKey keys.key)
    (opened : Record.«open» keys record = .ok (next, plaintext)) :
    ∃ event ∈ history, ∃ position,
      event.sender = identity.principal ∧ event.role = identity.role ∧
      event.session = identity.session ∧ event.epoch = identity.epoch ∧
      event.key = keys.key ∧ keys.nonce = .ok event.nonce ∧ event.header = record.header ∧
      event.ciphertext = record.fragment ∧
      model.encryptFor event.suite event.key event.nonce event.header event.inner = event.ciphertext ∧
      Record.findInnerContentType event.inner = some position ∧
      Record.ContentType.ofUInt8? (event.inner.get! position) = some plaintext.contentType ∧
      plaintext.fragment = event.inner.extract 0 position ∧
      plaintext.paddingLength = event.inner.size - position - 1 ∧ event.suite = keys.suite := by
  obtain ⟨event, member, position, key, nonce, header, ciphertext, found, decoded, fragment, padding, suite⟩ :=
    Record.open_has_encryption_origin keys next record plaintext history secretKey queries
      (model_query_integrity ffi integrity) queried secret opened
  have same : encryptionIdentity event = identity :=
    separated _ (registered event member) _ receiving key
  have principal := congrArg EpochIdentity.principal same
  have role := congrArg EpochIdentity.role same
  have session := congrArg EpochIdentity.session same
  have epoch := congrArg EpochIdentity.epoch same
  exact ⟨event, member, position, principal, role, session, epoch, key, nonce, header, ciphertext,
    by simpa only [HaclStar.Model.encryptFor_corresponds ffi] using event.encrypted, found, decoded, fragment, padding, suite⟩

/-- The finite cryptographic context for one actual receive query. All
credentials, session registrations, and prior history are caller-owned. -/
structure ReadContext (model : HaclStar.Model) (identity : EpochIdentity)
    (keys : Record.TrafficKeys) (record : Record.RawRecord) where
  prior : List Record.Encryption
  assignments : List KeyAssignment
  queries : List (Record.TrafficKeys × Record.RawRecord)
  secretKey : ByteArray → Prop
  integrity : ModelQueryIntegrity model prior secretKey queries
  separated : FiniteKeySeparation assignments
  registered : RegisteredEncryptions assignments prior
  receiving : KeyAssignment.mk identity keys.key ∈ assignments
  queried : (keys, record) ∈ queries
  secret : secretKey keys.key

def ApplicationOrigin (history : List Record.Encryption) (identity : EpochIdentity)
    (keys : Record.TrafficKeys) (record : Record.RawRecord) (bytes : ByteArray) : Prop :=
  ∃ event ∈ history, ∃ position,
    event.sender = identity.principal ∧ event.role = identity.role ∧
    event.session = identity.session ∧ event.epoch = identity.epoch ∧
    event.key = keys.key ∧ keys.nonce = .ok event.nonce ∧ event.header = record.header ∧
    event.ciphertext = record.fragment ∧
    Record.findInnerContentType event.inner = some position ∧
    Record.ContentType.ofUInt8? (event.inner.get! position) = some .applicationData ∧
    bytes = event.inner.extract 0 position ∧ event.suite = keys.suite

theorem client_delivery_origin {config : Client.Config} (delivery : Client.Delivery config)
    {model : HaclStar.Model} (ffi : model.Corresponds) {identity : EpochIdentity}
    (context : ReadContext model identity delivery.keys delivery.record) :
    ApplicationOrigin context.prior identity delivery.keys delivery.record delivery.plaintext.fragment := by
  obtain ⟨event, member, position, principal, role, session, epoch, key, nonce, header, ciphertext,
    _, found, decoded, fragment, _, suite⟩ := record_has_peer_origin ffi context.integrity
      context.separated context.registered context.receiving context.queried context.secret delivery.opened
  rw [delivery.application] at decoded
  exact ⟨event, member, position, principal, role, session, epoch, key, nonce, header, ciphertext,
    found, decoded, fragment, suite⟩

/-- An arbitrary fragmented run produces an ordered list of actual reads.
Each read has its own authenticated handshake and receive-key lineage; a
finite cryptographic context establishes the origin of its exact plaintext. -/
theorem client_run_authenticated_delivery {config : Client.Config} {initial out : Client.Output}
    {ops : List Client.Op} (started : Client.start config = .ok initial)
    (executed : Client.run initial.state ops = .ok out) :
    ∃ deliveries : List (Client.Delivery config),
      out.plaintext = Client.deliveryBytes deliveries ∧
      ∀ delivery ∈ deliveries,
        (if delivery.before.resumed then Nonempty (Client.ResumedAuthentication config delivery.before)
         else Nonempty (Client.PeerAuthentication config delivery.before)) ∧
        Client.ApplicationReadKeys config (Client.authenticationView delivery.before) delivery.keys ∧
        ∀ (model : HaclStar.Model), model.Corresponds → ∀ identity,
          ∀ context : ReadContext model identity delivery.keys delivery.record,
            ApplicationOrigin context.prior identity delivery.keys delivery.record delivery.plaintext.fragment := by
  obtain ⟨deliveries, bytes⟩ := Client.start_run_deliveries started executed
  refine ⟨deliveries, bytes, ?_⟩
  intro delivery _
  refine ⟨?_, delivery.application_read_keys,
    fun _ ffi _ context => client_delivery_origin delivery ffi context⟩
  split
  · exact delivery.resumed_authentication (by assumption)
  · exact delivery.peer_authentication (Bool.eq_false_iff.mpr (by assumption))

theorem server_delivery_origin {config : Server.Config}
    (delivery : Server.Authentication.Delivery config)
    {model : HaclStar.Model} (ffi : model.Corresponds) {identity : EpochIdentity}
    (context : ReadContext model identity delivery.keys delivery.record) :
    ApplicationOrigin context.prior identity delivery.keys delivery.record delivery.plaintext.fragment := by
  obtain ⟨event, member, position, principal, role, session, epoch, key, nonce, header, ciphertext,
    _, found, decoded, fragment, _, suite⟩ := record_has_peer_origin ffi context.integrity
      context.separated context.registered context.receiving context.queried context.secret delivery.opened
  rw [delivery.application] at decoded
  exact ⟨event, member, position, principal, role, session, epoch, key, nonce, header, ciphertext,
    found, decoded, fragment, suite⟩

theorem server_run_authenticated_delivery {config : Server.Config} {out : Server.Output}
    {ops : List Server.Op} (executed : Server.run (Server.start config) ops = .ok out) :
    ∃ deliveries : List (Server.Authentication.Delivery config),
      out.plaintext = Server.Authentication.deliveryBytes deliveries ∧
      ∀ delivery ∈ deliveries,
        Server.Authentication.ApplicationReadKeys config
          (Server.Authentication.view delivery.before) delivery.keys ∧
        ∀ (model : HaclStar.Model), model.Corresponds → ∀ identity,
          ∀ context : ReadContext model identity delivery.keys delivery.record,
            ApplicationOrigin context.prior identity delivery.keys delivery.record delivery.plaintext.fragment := by
  obtain ⟨deliveries, bytes⟩ := Server.Authentication.start_run_deliveries executed
  refine ⟨deliveries, bytes, ?_⟩
  intro delivery _
  exact ⟨delivery.application_read_keys, fun _ ffi _ context => server_delivery_origin delivery ffi context⟩

end Tls.Authentication
