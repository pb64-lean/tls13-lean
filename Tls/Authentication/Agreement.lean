module

import all Tls.Hybrid
public import HaclStar.Model
public import Tls.Handshake
public import Tls.CipherSuite.Laws
public import Tls.Client.StartSource
public import Tls.Client.HelloLaws
public import Tls.Handshake.ServerHelloLaws
public import Tls.Server.Authentication
public import Tls.Server.TranscriptLaws
public import Tls.Authentication.Signing
public import Tls.Authentication.Keys
public import Tls.Authentication.Peers
public import Tls.Authentication.Finished
import all Tls.Handshake
import all Tls.Server
import all Tls.Server.Authentication
import all Tls.Server.TranscriptLaws
import all Tls.Client
import all Tls.Client.Authentication
import all Tls.Authentication.Signing
import all Tls.Authentication.Keys
import all Tls.Authentication.Finished
import all TLS13.KeySchedule

set_option backward.do.legacy true

public section

namespace Tls.Authentication.Agreement

/-- The retained transcript bytes encode exactly these parsed fields. -/
def Canonical (message : Handshake.Message) : Prop :=
  Handshake.frame message.msgType message.body = .ok message

def transcriptBytes (messages : List Handshake.Message) : ByteArray :=
  messages.foldr (fun message rest => message.encoded ++ rest) ByteArray.empty

def CanonicalTranscript (messages : List Handshake.Message) : Prop :=
  ∀ message ∈ messages, Canonical message

/-- Equal framed prefixes identify both the parsed message and the residual
bytes. This is decoding determinism, without a hash or parser assumption. -/
theorem canonical_prefix_unique {first second : Handshake.Message}
    {left right : ByteArray} (firstCanonical : Canonical first)
    (secondCanonical : Canonical second)
    (same : first.encoded ++ left = second.encoded ++ right) :
    first = second ∧ left = right := by
  have decoded := Handshake.decodeOne_frame firstCanonical left
  rw [same, Handshake.decodeOne_frame secondCanonical right] at decoded
  have pair := Except.ok.inj decoded
  exact ⟨(congrArg Prod.fst pair).symm, (congrArg Prod.snd pair).symm⟩

/-- A pair of equal canonical transcript prefixes has the same two messages,
even when later handshake fields differ in length. -/
theorem canonical_pair_unique {first₁ first₂ second₁ second₂ : Handshake.Message}
    {left right : ByteArray}
    (a : Canonical first₁) (b : Canonical first₂)
    (c : Canonical second₁) (d : Canonical second₂)
    (same : first₁.encoded ++ (first₂.encoded ++ left) =
      second₁.encoded ++ (second₂.encoded ++ right)) :
    first₁ = second₁ ∧ first₂ = second₂ ∧ left = right := by
  obtain ⟨first, rest⟩ := canonical_prefix_unique a c same
  obtain ⟨second, rest⟩ := canonical_prefix_unique b d rest
  exact ⟨first, second, rest⟩

theorem Canonical.of_takeMessage {buffer rest : ByteArray} {message : Handshake.Message}
    (parsed : Handshake.takeMessage? buffer = .ok (some (message, rest))) : Canonical message :=
  Handshake.takeMessage?_canonical parsed

theorem Canonical.of_decode {bytes : ByteArray} {message : Handshake.Message}
    (parsed : Handshake.decode bytes = .ok message) : Canonical message :=
  Handshake.decode_canonical parsed

/-- An actual pair of directional DH calls with their generated public
shares. Both results must refer to the same pair of ephemeral scalars. -/
structure DhPair where
  group : Handshake.NamedGroup
  clientPrivate : ByteArray
  serverPrivate : ByteArray
  clientPublic : ByteArray
  serverPublic : ByteArray
  clientShared : ByteArray
  serverShared : ByteArray

def DhPair.Accepted (model : HaclStar.Model) (pair : DhPair) : Prop :=
  match pair.group with
  | .x25519 =>
      model.x25519Base pair.clientPrivate = pair.clientPublic ∧
      model.x25519Base pair.serverPrivate = pair.serverPublic ∧
      model.x25519 pair.clientPrivate pair.serverPublic = some pair.clientShared ∧
      model.x25519 pair.serverPrivate pair.clientPublic = some pair.serverShared
  | .secp256r1 =>
      model.p256Public pair.clientPrivate = some pair.clientPublic ∧
      model.p256Public pair.serverPrivate = some pair.serverPublic ∧
      model.p256 pair.clientPrivate pair.serverPublic = some pair.clientShared ∧
      model.p256 pair.serverPrivate pair.clientPublic = some pair.serverShared

  | .secp384r1 =>
      model.ecPublic .p384 pair.clientPrivate = some pair.clientPublic ∧
      model.ecPublic .p384 pair.serverPrivate = some pair.serverPublic ∧
      model.ecdh .p384 pair.clientPrivate pair.serverPublic = some pair.clientShared ∧
      model.ecdh .p384 pair.serverPrivate pair.clientPublic = some pair.serverShared

  | .secp521r1 =>
      model.ecPublic .p521 pair.clientPrivate = some pair.clientPublic ∧
      model.ecPublic .p521 pair.serverPrivate = some pair.serverPublic ∧
      model.ecdh .p521 pair.clientPrivate pair.serverPublic = some pair.clientShared ∧
      model.ecdh .p521 pair.serverPrivate pair.clientPublic = some pair.serverShared

  | .x25519mlkem768 =>
      ∃ seed keys coins,
        model.mlkemKeygen seed = some keys ∧
        pair.clientPublic = Hybrid.clientShare model pair.clientPrivate keys ∧
        Hybrid.encapsulate model pair.serverPrivate coins pair.clientPublic =
          some (pair.serverPublic, pair.serverShared) ∧
        Hybrid.decapsulate model pair.clientPrivate keys.privateKey pair.serverPublic = some pair.clientShared

/-- Correctness of classical DH and hybrid KEM/DH agreement, restricted to the actual paired calls in a
finite execution. Secrecy and independent freshness are separate obligations. -/
def DhAgreement (model : HaclStar.Model) (pairs : List DhPair) : Prop :=
  ∀ pair ∈ pairs, pair.Accepted model → pair.clientShared = pair.serverShared

theorem DhPair.shared_eq {model : HaclStar.Model} {pairs : List DhPair} {pair : DhPair}
    (agreement : DhAgreement model pairs) (member : pair ∈ pairs)
    (accepted : pair.Accepted model) : pair.clientShared = pair.serverShared :=
  agreement pair member accepted

/-- Source coverage for a registered server flight: the server was reached
from start and its canonical ClientHello handler returned this exact flight. -/
structure ServerSource (call : Signing.ServerCall) where
  config : Server.Config
  original : Server.State
  prepared : call.before = { original with suite := call.before.suite }
  history : Server.Authentication.History (Server.start config) original
  hello : Server.Authentication.ExactHelloContext original call

theorem clientHello_messageType {config : Client.Config} {initial : Client.Output}
    (source : Client.HelloSource config initial) :
    source.hello.msgType = Handshake.clientHelloType := by
  obtain ⟨body, framed⟩ := Handshake.encodeClientHello_frame source.encoded
  exact congrArg Handshake.Message.msgType (Handshake.frame_spec framed).2

theorem serverHello_canonical {call : Signing.ServerCall} (emission : Signing.ServerEmission call) :
    Canonical emission.hello :=
  Handshake.decode_canonical (Handshake.encodeServerHello_decode emission.helloEncoded)

/-- Signed transcript agreement identifies the actual two hello messages.
A server retry transcript cannot match this client's initial ClientHello
prefix, because its first canonical message has a different type. -/
theorem server_signed_hellos_append {call : Signing.ServerCall} (source : ServerSource call)
    (emission : Signing.ServerEmission call) {clientHello serverHello : Handshake.Message}
    {following appended : ByteArray}
    (clientCanonical : Canonical clientHello) (serverCanonical : Canonical serverHello)
    (clientType : clientHello.msgType = Handshake.clientHelloType)
    (transcript : clientHello.encoded ++ (serverHello.encoded ++ following) =
      emission.transcript ++ appended) :
    call.transcriptPrefix = clientHello.encoded ∧
      Handshake.parseClientHello clientHello = .ok call.hello ∧ serverHello = emission.hello := by
  obtain ⟨message, canonical, parsed, location, _⟩ := source.hello
  rcases location with ⟨_, initial⟩ | ⟨retryPhase, retry⟩
  · have same : clientHello.encoded ++ (serverHello.encoded ++ following) =
        message.encoded ++ (emission.hello.encoded ++
          (emission.extensions.encoded ++ (emission.request ++
            (emission.certificate.encoded ++ appended)))) := by
      rw [transcript, emission.transcriptEq, initial]
      simp only [ByteArray.append_assoc]
    obtain ⟨first, second, _⟩ := canonical_pair_unique clientCanonical serverCanonical
      canonical (serverHello_canonical emission) same
    exact ⟨initial.trans (congrArg Handshake.Message.encoded first).symm,
      first ▸ parsed, second⟩
  · obtain ⟨hash, retryMessage, hashCanonical, hashType, _, retryTranscript⟩ :=
      source.history.retry_prefix retryPhase
    have same : clientHello.encoded ++ (serverHello.encoded ++ following) =
        hash.encoded ++ (retryMessage.encoded ++ (message.encoded ++
          (emission.hello.encoded ++ (emission.extensions.encoded ++
            (emission.request ++ (emission.certificate.encoded ++ appended)))))) := by
      rw [transcript, emission.transcriptEq, retry, retryTranscript]
      simp only [ByteArray.append_assoc]
    have first := (canonical_prefix_unique clientCanonical hashCanonical same).1
    have different : Handshake.clientHelloType ≠ Handshake.messageHashType := by decide
    exact False.elim (different (clientType.symm.trans
      ((congrArg Handshake.Message.msgType first).trans hashType)))

theorem server_signed_hellos {call : Signing.ServerCall} (source : ServerSource call)
    (emission : Signing.ServerEmission call) {clientHello serverHello : Handshake.Message}
    {following : ByteArray}
    (clientCanonical : Canonical clientHello) (serverCanonical : Canonical serverHello)
    (clientType : clientHello.msgType = Handshake.clientHelloType)
    (transcript : clientHello.encoded ++ (serverHello.encoded ++ following) = emission.transcript) :
    call.transcriptPrefix = clientHello.encoded ∧
      Handshake.parseClientHello clientHello = .ok call.hello ∧ serverHello = emission.hello :=
  server_signed_hellos_append source emission clientCanonical serverCanonical clientType
    (following := following) (appended := ByteArray.empty)
    (by simpa only [ByteArray.append_empty] using transcript)

/-- Match the actual signed hello prefix in either handshake shape. In the
retry case, decoding the first two frames identifies both message_hash and
HRR before the same argument identifies CH2 and the final ServerHello. -/
private theorem signed_flight {config : Client.Config} {view : Client.State}
    (client : ClientKeySource config view) {call : Signing.ServerCall}
    (source : ServerSource call) (server : Signing.ServerEmission call)
    {following appended : ByteArray}
    (transcript : client.helloBefore.transcript ++ (client.helloMessage.encoded ++ following) =
      server.transcript ++ appended) :
    call.transcriptPrefix = client.helloBefore.transcript ∧
      Handshake.parseClientHello client.flight.message = .ok call.hello ∧
      client.helloMessage = server.hello := by
  have canonical := Handshake.decode_canonical (Handshake.encodeClientHello_decode client.flight.encoded)
  rcases client.flight.layout with direct | ⟨hash, retry, framed, kind, retryCanonical, layout⟩
  · obtain ⟨body, frame⟩ := Handshake.encodeClientHello_frame client.flight.encoded
    have ty := congrArg Handshake.Message.msgType (Handshake.frame_spec frame).2
    rw [direct] at transcript ⊢
    exact server_signed_hellos_append source server canonical client.helloCanonical ty transcript
  · obtain ⟨message, framedHello, parsed, location, _⟩ := source.hello
    rw [layout, server.transcriptEq] at transcript
    rcases location with ⟨_, initial⟩ | ⟨retryPhase, prefixEq⟩
    · rw [initial] at transcript
      simp only [ByteArray.append_assoc] at transcript
      have same := (canonical_prefix_unique framed framedHello transcript).1
      have ty : message.msgType = Handshake.clientHelloType := by
        replace parsed := Handshake.detailed_of_parseClientHello parsed
        unfold Handshake.parseClientHelloDetailed at parsed
        split at parsed
        · exact eq_of_beq (by assumption)
        · cases parsed
      have different : Handshake.messageHashType ≠ Handshake.clientHelloType := by decide
      exact False.elim (different (kind.symm.trans ((congrArg Handshake.Message.msgType same).trans ty)))
    · obtain ⟨serverHash, serverRetry, hashFramed, _, retryFramed, bytes⟩ :=
        source.history.retry_prefix retryPhase
      rw [prefixEq, bytes] at transcript
      simp only [ByteArray.append_assoc] at transcript
      obtain ⟨hashEq, retryEq, rest⟩ := canonical_pair_unique framed retryCanonical hashFramed retryFramed transcript
      obtain ⟨first, second, _⟩ := canonical_pair_unique canonical client.helloCanonical
        framedHello (serverHello_canonical server) rest
      refine ⟨?_, first ▸ parsed, second⟩
      rw [prefixEq, bytes, layout, hashEq, retryEq, first]

def clientPrivate (state : Client.State) (group : Handshake.NamedGroup) : ByteArray :=
  match group with
  | .x25519 => state.x25519Private
  | .secp256r1 => state.p256Private.getD ByteArray.empty

  | .secp384r1 => state.p384Private.getD ByteArray.empty

  | .secp521r1 => state.p521Private.getD ByteArray.empty
  | .x25519mlkem768 => state.x25519Private

def serverPrivate (state : Server.State) (group : Handshake.NamedGroup) : ByteArray :=
  match group with
  | .x25519 => state.x25519Private
  | .secp256r1 => state.p256Private.getD ByteArray.empty

  | .secp384r1 => state.p384Private.getD ByteArray.empty

  | .secp521r1 => state.p521Private.getD ByteArray.empty
  | .x25519mlkem768 => state.x25519Private

def DhResult (model : HaclStar.Model) (group : Handshake.NamedGroup)
    (privateKey publicKey shared : ByteArray) : Prop :=
  match group with
  | .x25519 => model.x25519 privateKey publicKey = some shared
  | .secp256r1 => model.p256 privateKey publicKey = some shared

  | .secp384r1 => model.ecdh .p384 privateKey publicKey = some shared

  | .secp521r1 => model.ecdh .p521 privateKey publicKey = some shared
  | .x25519mlkem768 => Hybrid.SecretResult model privateKey publicKey shared

def ClientShare (hello : Handshake.ClientHello) (group : Handshake.NamedGroup)
    (publicKey : ByteArray) : Prop := Server.clientShare? hello group = some publicKey

theorem server_exchange_inputs {call : Signing.ServerCall}
    (emission : Signing.ServerEmission call) :
    ∃ clientPublic,
      ClientShare call.hello call.group clientPublic ∧
      PeerEphemeralPublic .native call.group (serverPrivate call.before call.group)
        emission.publicShare ∧
      DhResult .native call.group (serverPrivate call.before call.group)
        clientPublic emission.sharedSecret := by
  have checked := emission.exchange
  unfold Signing.ServerExchange Server.keyExchange at checked
  split at checked
  · rename_i clientPublic selected
    cases group : call.group with
    | x25519 =>
        simp only [group] at checked
        rw [group] at selected
        obtain ⟨_, checked⟩ := Server.unless_ok checked
        split at checked
        · rename_i shared exchanged
          have pair := Except.ok.inj checked
          have publicEq := congrArg Prod.fst pair
          have sharedEq := congrArg Prod.snd pair
          change shared = emission.sharedSecret at sharedEq
          exact ⟨clientPublic, selected, publicEq, by
            simpa only [DhResult, serverPrivate, HaclStar.Model.native, sharedEq] using exchanged⟩
        · cases checked
    | secp256r1 =>
        simp only [group] at checked
        rw [group] at selected
        split at checked
        · rename_i privateKey privateSelected
          obtain ⟨_, checked⟩ := Server.unless_ok checked
          split at checked
          · rename_i publicKey generated
            split at checked
            · rename_i shared exchanged
              have pair := Except.ok.inj checked
              have publicEq := congrArg Prod.fst pair
              have sharedEq := congrArg Prod.snd pair
              change publicKey = emission.publicShare at publicEq
              change shared = emission.sharedSecret at sharedEq
              refine ⟨clientPublic, selected, ?_, ?_⟩
              · simpa only [PeerEphemeralPublic, serverPrivate, group,
                  privateSelected, Option.getD_some, HaclStar.Model.native,
                  publicEq] using generated
              · simpa only [DhResult, serverPrivate, group, privateSelected,
                  Option.getD_some, HaclStar.Model.native, sharedEq] using exchanged
            · cases checked
          · cases checked
        · cases checked
    | secp384r1 =>
        simp only [group] at checked
        rw [group] at selected
        split at checked
        · rename_i privateKey privateSelected
          obtain ⟨_, checked⟩ := Server.unless_ok checked
          split at checked
          · rename_i publicKey generated
            split at checked
            · rename_i shared exchanged
              have pair := Except.ok.inj checked
              have publicEq := congrArg Prod.fst pair
              have sharedEq := congrArg Prod.snd pair
              change publicKey = emission.publicShare at publicEq
              change shared = emission.sharedSecret at sharedEq
              refine ⟨clientPublic, selected, ?_, ?_⟩
              · simpa only [PeerEphemeralPublic, serverPrivate, group,
                  privateSelected, Option.getD_some, HaclStar.Model.native,
                  publicEq] using generated
              · simpa only [DhResult, serverPrivate, group, privateSelected,
                  Option.getD_some, HaclStar.Model.native, sharedEq] using exchanged
            · cases checked
          · cases checked
        · cases checked
    | secp521r1 =>
        simp only [group] at checked
        rw [group] at selected
        split at checked
        · rename_i privateKey privateSelected
          obtain ⟨_, checked⟩ := Server.unless_ok checked
          split at checked
          · rename_i publicKey generated
            split at checked
            · rename_i shared exchanged
              have pair := Except.ok.inj checked
              have publicEq := congrArg Prod.fst pair
              have sharedEq := congrArg Prod.snd pair
              change publicKey = emission.publicShare at publicEq
              change shared = emission.sharedSecret at sharedEq
              refine ⟨clientPublic, selected, ?_, ?_⟩
              · simpa only [PeerEphemeralPublic, serverPrivate, group,
                  privateSelected, Option.getD_some, HaclStar.Model.native,
                  publicEq] using generated
              · simpa only [DhResult, serverPrivate, group, privateSelected,
                  Option.getD_some, HaclStar.Model.native, sharedEq] using exchanged
            · cases checked
          · cases checked
        · cases checked
    | x25519mlkem768 =>
        simp only [group] at checked
        rw [group] at selected
        split at checked
        · rename_i coins configured
          obtain ⟨_, checked⟩ := Server.unless_ok checked
          split at checked
          · rename_i output called
            have same := Except.ok.inj checked
            have source := Hybrid.encapsulate_source called
            obtain ⟨_, _, kem, _, _, publicEq, _⟩ := source
            refine ⟨clientPublic, selected, ?_, ?_⟩
            · simp only [PeerEphemeralPublic, serverPrivate, group, HaclStar.Model.native]
              exact ⟨kem.ciphertext, (congrArg Prod.fst same).symm.trans publicEq⟩
            · simp only [DhResult, serverPrivate, group]
              exact .inr ⟨coins, emission.publicShare, by simpa only [same] using called⟩
          · cases checked
        · cases checked
  · cases checked

theorem client_exchange_input {before : Client.State} {hello : Handshake.ServerHello}
    {shared : ByteArray} (exchanged : ClientExchange before hello shared) :
    DhResult .native hello.selectedGroup (clientPrivate before hello.selectedGroup)
      hello.keyExchange shared := by
  cases group : hello.selectedGroup with
  | x25519 => simpa only [ClientExchange, DhResult, clientPrivate, group,
      HaclStar.Model.native] using exchanged
  | secp256r1 =>
      simp only [ClientExchange, group] at exchanged
      obtain ⟨privateKey, selected, exchanged⟩ := exchanged
      simpa only [DhResult, clientPrivate, group, selected, Option.getD_some,
        HaclStar.Model.native] using exchanged

  | secp384r1 =>
      simp only [ClientExchange, group] at exchanged
      obtain ⟨privateKey, selected, exchanged⟩ := exchanged
      simpa only [DhResult, clientPrivate, group, selected, Option.getD_some,
        HaclStar.Model.native] using exchanged

  | secp521r1 =>
      simp only [ClientExchange, group] at exchanged
      obtain ⟨privateKey, selected, exchanged⟩ := exchanged
      simpa only [DhResult, clientPrivate, group, selected, Option.getD_some,
        HaclStar.Model.native] using exchanged
  | x25519mlkem768 =>
      simp only [ClientExchange, group] at exchanged
      obtain ⟨keys, selected, exchanged⟩ := exchanged
      exact .inl ⟨keys.privateKey, exchanged⟩

theorem generated_client_share {config : Client.Config} {initial : Client.Output}
    {before : Client.State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {publicKey : ByteArray}
    (flight : Client.HelloFlight config initial before)
    (parsed : Handshake.parseClientHello flight.message = .ok hello)
    (selected : ClientShare hello group publicKey) :
    PeerEphemeralPublic .native group (clientPrivate before group) publicKey := by
  have shares := Handshake.encodeClientHello_parse_share flight.encoded parsed group
  unfold ClientShare Server.clientShare? at selected
  rw [shares] at selected
  split at selected
  case isFalse => cases selected
  have xprivate := flight.x25519Private
  have p256private := flight.p256Private
  have p384private := flight.p384Private
  have p521private := flight.p521Private
  cases group with
  | x25519 =>
    have equal := Option.some.inj selected
    simpa only [PeerEphemeralPublic, clientPrivate, HaclStar.Model.native, xprivate, Client.originalOffer] using equal
  | secp256r1 =>
    cases privateSelected : config.p256Private with
    | none =>
      have absent := flight.source.p256Absent privateSelected
      change flight.source.p256Public = some publicKey at selected
      rw [absent] at selected
      cases selected
    | some privateKey =>
      have generated := (flight.source.p256Selected privateKey privateSelected).trans selected
      simpa only [PeerEphemeralPublic, clientPrivate, HaclStar.Model.native,
        p256private, privateSelected, Option.getD_some] using generated
  | secp384r1 =>
    cases privateSelected : config.p384Private with
    | none =>
      have absent := flight.source.p384Absent privateSelected
      change flight.source.p384Public = some publicKey at selected
      rw [absent] at selected
      cases selected
    | some privateKey =>
      have generated := (flight.source.p384Selected privateKey privateSelected).trans selected
      simpa only [PeerEphemeralPublic, clientPrivate, HaclStar.Model.native,
        p384private, privateSelected, Option.getD_some] using generated
  | secp521r1 =>
    cases privateSelected : config.p521Private with
    | none =>
      have absent := flight.source.p521Absent privateSelected
      change flight.source.p521Public = some publicKey at selected
      rw [absent] at selected
      cases selected
    | some privateKey =>
      have generated := (flight.source.p521Selected privateKey privateSelected).trans selected
      simpa only [PeerEphemeralPublic, clientPrivate, HaclStar.Model.native,
        p521private, privateSelected, Option.getD_some] using generated
  | x25519mlkem768 =>
    change flight.source.mlkemKeys.map (Hybrid.clientShare .native config.x25519Private) = some publicKey at selected
    obtain ⟨keys, present, equal⟩ := Option.map_eq_some_iff.mp selected
    simp only [PeerEphemeralPublic, clientPrivate, xprivate, HaclStar.Model.native]
    exact ⟨keys.publicKey, equal.symm⟩


/-- The two actual endpoint exchanges identified by their signed hello prefix. -/
structure Pairing {config : Client.Config} {view : Client.State}
    (client : ClientKeySource config view) {call : Signing.ServerCall}
    (server : Signing.ServerEmission call) where
  clientPublic : ByteArray
  transcriptPrefix : call.transcriptPrefix = client.helloBefore.transcript
  clientParsed : Handshake.parseClientHello client.flight.message = .ok call.hello
  serverMessage : client.helloMessage = server.hello
  suite : client.finishedBefore.suite = call.before.suite
  group : client.hello.selectedGroup = call.group
  serverPublic : client.hello.keyExchange = server.publicShare
  selectedClient : ClientShare call.hello call.group clientPublic
  clientGenerated : PeerEphemeralPublic .native call.group
    (clientPrivate client.helloBefore call.group) clientPublic
  serverGenerated : PeerEphemeralPublic .native call.group
    (serverPrivate call.before call.group) server.publicShare
  serverExchanged : DhResult .native call.group (serverPrivate call.before call.group)
    clientPublic server.sharedSecret

/-- An actual signed ServerHello has no selected identity. The client
therefore used the zero-PSK branch even if it initially offered a ticket. -/
theorem Pairing.noPSK {config : Client.Config} {view : Client.State}
    {client : ClientKeySource config view} {call : Signing.ServerCall}
    {server : Signing.ServerEmission call} (paired : Pairing client server) :
    client.helloBefore.selectedPSK client.hello = none := by
  have parsed := client.helloParsed
  rw [paired.serverMessage] at parsed
  have absent := Handshake.encodeServerHello_parsed_noPSK server.helloEncoded parsed
  simp [Client.State.selectedPSK, Client.selectedTicket, absent]

/-- All witnesses for one client exchange agree on the parsed ClientHello,
including its cookie and the precise key_share list. -/
theorem Pairing.same_client_hello {config : Client.Config} {view : Client.State}
    {client : ClientKeySource config view} {call₁ call₂ : Signing.ServerCall}
    {server₁ : Signing.ServerEmission call₁} {server₂ : Signing.ServerEmission call₂}
    (first : Pairing client server₁) (second : Pairing client server₂) :
    call₁.hello = call₂.hello :=
  Except.ok.inj (first.clientParsed.symm.trans second.clientParsed)

def Pairing.pair {config : Client.Config} {view : Client.State}
    {client : ClientKeySource config view} {call : Signing.ServerCall}
    {server : Signing.ServerEmission call} (paired : Pairing client server) : DhPair where
  group := call.group
  clientPrivate := clientPrivate client.helloBefore call.group
  serverPrivate := serverPrivate call.before call.group
  clientPublic := paired.clientPublic
  serverPublic := server.publicShare
  clientShared := client.shared
  serverShared := server.sharedSecret

/-- Paired hybrid handshakes bind the client's configured KEM seed and retained
private key to the exact offered public key, and bind the server's supplied
coins to encapsulation of that offer. This is input ownership and call identity;
ML-KEM arithmetic and agreement are separate native assumptions. -/
theorem Pairing.hybrid_kem_inputs {config : Client.Config} {view : Client.State}
    {client : ClientKeySource config view} {call : Signing.ServerCall}
    {server : Signing.ServerEmission call} (paired : Pairing client server)
    (hybrid : call.group = .x25519mlkem768) :
    ∃ seed keys coins,
      config.mlkemSeed = some seed ∧ HaclStar.MLKEM768.keygen seed = some keys ∧
      client.helloBefore.mlkemKeys = some keys ∧ call.before.mlkemEntropy = some coins ∧
      paired.clientPublic = Hybrid.clientShare .native config.x25519Private keys ∧
      Hybrid.encapsulate .native call.before.x25519Private coins paired.clientPublic =
        some (server.publicShare, server.sharedSecret) ∧
      Hybrid.decapsulate .native client.helloBefore.x25519Private keys.privateKey server.publicShare =
        some client.shared := by
  have clientGroup := paired.group.trans hybrid
  have exchanged := client.exchanged
  simp only [ClientExchange, clientGroup] at exchanged
  obtain ⟨keys, retained, decapsulated⟩ := exchanged
  have initiallyRetained : client.initial.state.mlkemKeys = some keys :=
    client.flight.mlkemKeys.symm.trans retained
  obtain ⟨seed, configured, generated⟩ := client.flight.source.mlkem_source initiallyRetained
  have initialKeys := client.flight.source.mlkemRetained.symm.trans initiallyRetained
  have share := paired.selectedClient
  unfold ClientShare at share
  rw [hybrid] at share
  have parsedShare := Handshake.encodeClientHello_parse_share
    client.flight.encoded paired.clientParsed .x25519mlkem768
  split at parsedShare
  case isFalse =>
    have absent : Server.clientShare? call.hello .x25519mlkem768 = none := parsedShare
    rw [absent] at share
    cases share
  change Server.clientShare? call.hello .x25519mlkem768 =
    client.flight.source.mlkemKeys.map (Hybrid.clientShare .native config.x25519Private) at parsedShare
  rw [initialKeys] at parsedShare
  have offered : paired.clientPublic = Hybrid.clientShare .native config.x25519Private keys :=
    (Option.some.inj (parsedShare.symm.trans share)).symm
  have checked := server.exchange
  change Server.ExchangeChecked call.before call.hello call.group server.publicShare server.sharedSecret at checked
  rw [hybrid] at checked
  obtain ⟨coins, peer, supplied, selected, encapsulated⟩ := Server.exchange_hybrid_source checked
  have peerEq := Option.some.inj (selected.symm.trans share)
  rw [peerEq] at encapsulated
  rw [paired.serverPublic] at decapsulated
  exact ⟨seed, keys, coins, configured, generated, retained, supplied, offered, encapsulated, decapsulated⟩

/-- For the production hybrid exchange, agreement is equivalent to agreement
on *both* primitive outputs. The witnesses are the actual directional calls.
Their exact widths also let `Hybrid.combiner_robustness` reduce a prediction
of the full secret to one of either still-hidden contribution. -/
theorem hybrid_pq_robustness {config : Client.Config} {view : Client.State}
    {client : ClientKeySource config view} {call : Signing.ServerCall}
    {server : Signing.ServerEmission call} (paired : Pairing client server)
    (hybrid : call.group = .x25519mlkem768) :
    ∃ keys coins clientKem clientX serverKem serverX,
      client.helloBefore.mlkemKeys = some keys ∧ call.before.mlkemEntropy = some coins ∧
      HaclStar.MLKEM768.decapsulate keys.privateKey (server.publicShare.extract 0 1088) =
        some clientKem ∧
      HaclStar.X25519.ecdh client.helloBefore.x25519Private
        (server.publicShare.extract 1088 server.publicShare.size) = some clientX ∧
      HaclStar.MLKEM768.encapsulate (paired.clientPublic.extract 0 1184) coins = some serverKem ∧
      HaclStar.X25519.ecdh call.before.x25519Private
        (paired.clientPublic.extract 1184 paired.clientPublic.size) = some serverX ∧
      client.shared = clientKem ++ clientX ∧ clientKem.size = 32 ∧ clientX.size = 32 ∧
      server.sharedSecret = serverKem.sharedSecret ++ serverX ∧
      serverKem.sharedSecret.size = 32 ∧ serverX.size = 32 ∧
      (client.shared = server.sharedSecret ↔
        clientKem = serverKem.sharedSecret ∧ clientX = serverX) := by
  obtain ⟨_, keys, coins, _, _, retained, supplied, _, encapsulated, decapsulated⟩ :=
    paired.hybrid_kem_inputs hybrid
  obtain ⟨_, cx, ck, cxCall, ckCall, clientEq, ckSize, cxSize⟩ :=
    Hybrid.decapsulate_source decapsulated
  obtain ⟨_, sx, sk, sxCall, skCall, _, serverEq, skSize, sxSize⟩ :=
    Hybrid.encapsulate_source encapsulated
  refine ⟨keys, coins, ck, cx, sk, sx, retained, supplied, ckCall, cxCall, skCall, sxCall,
    clientEq, ckSize, cxSize, serverEq, skSize, sxSize, ?_⟩
  rw [clientEq, serverEq]
  exact Hybrid.combiner_injective ckSize cxSize skSize sxSize

theorem Pairing.accepted {model : HaclStar.Model} (corresponds : model.Corresponds)
    {config : Client.Config} {view : Client.State} {client : ClientKeySource config view}
    {call : Signing.ServerCall} {server : Signing.ServerEmission call}
    (paired : Pairing client server) : paired.pair.Accepted model := by
  have clientExchange := client_exchange_input client.exchanged
  rw [paired.group, paired.serverPublic] at clientExchange
  have c := paired.clientGenerated
  have s := paired.serverGenerated
  have exchanged := paired.serverExchanged
  cases group : call.group <;>
    simp only [pair, DhPair.Accepted, PeerEphemeralPublic, DhResult,
      group, HaclStar.Model.native] at c s clientExchange exchanged ⊢
  · exact ⟨by simpa only [corresponds.x25519Base] using c,
      by simpa only [corresponds.x25519Base] using s,
      by simpa only [corresponds.x25519] using clientExchange,
      by simpa only [corresponds.x25519] using exchanged⟩
  · exact ⟨by simpa only [corresponds.p256Public] using c,
      by simpa only [corresponds.p256Public] using s,
      by simpa only [corresponds.p256] using clientExchange,
      by simpa only [corresponds.p256] using exchanged⟩
  · exact ⟨by simpa only [corresponds.ecPublic] using c,
      by simpa only [corresponds.ecPublic] using s,
      by simpa only [corresponds.ecdh] using clientExchange,
      by simpa only [corresponds.ecdh] using exchanged⟩
  · exact ⟨by simpa only [corresponds.ecPublic] using c,
      by simpa only [corresponds.ecPublic] using s,
      by simpa only [corresponds.ecdh] using clientExchange,
      by simpa only [corresponds.ecdh] using exchanged⟩
  · obtain ⟨seed, keys, coins, configured, generated, retained, supplied, offered, encapsulated, decapsulated⟩ :=
      paired.hybrid_kem_inputs group
    have xprivate : client.helloBefore.x25519Private = config.x25519Private :=
      client.flight.x25519Private
    refine ⟨seed, keys, coins, ?_, ?_, ?_, ?_⟩
    · simpa only [corresponds.mlkemKeygen] using generated
    · simpa only [Hybrid.clientShare, HaclStar.Model.native, clientPrivate, group,
        xprivate, corresponds.x25519Base] using offered
    · simpa only [Hybrid.encapsulate_corresponds corresponds, serverPrivate, group] using encapsulated
    · simpa only [Hybrid.decapsulate_corresponds corresponds, clientPrivate, group] using decapsulated

theorem Pairing.shared_eq {model : HaclStar.Model} {pairs : List DhPair}
    (corresponds : model.Corresponds) (agreement : DhAgreement model pairs)
    {config : Client.Config} {view : Client.State} {client : ClientKeySource config view}
    {call : Signing.ServerCall} {server : Signing.ServerEmission call}
    (paired : Pairing client server) (member : paired.pair ∈ pairs) :
    client.shared = server.sharedSecret :=
  paired.pair.shared_eq agreement member (paired.accepted corresponds)

theorem Pairing.initial_transcript {config : Client.Config} {view : Client.State}
    {client : ClientKeySource config view} {call : Signing.ServerCall}
    {server : Signing.ServerEmission call} (paired : Pairing client server) :
    client.helloBefore.transcript = call.transcriptPrefix :=
  paired.transcriptPrefix.symm

theorem Pairing.peer_public {model : HaclStar.Model} (corresponds : model.Corresponds)
    {config : Client.Config} {view : Client.State} {client : ClientKeySource config view}
    {call : Signing.ServerCall} {server : Signing.ServerEmission call}
    (paired : Pairing client server) :
    PeerEphemeralPublic model client.hello.selectedGroup
      (serverPrivate call.before call.group) client.hello.keyExchange := by
  rw [paired.group, paired.serverPublic]
  have generated := paired.serverGenerated
  cases group : call.group <;>
    simp only [PeerEphemeralPublic, group, HaclStar.Model.native,
      corresponds.x25519Base, corresponds.p256Public, corresponds.ecPublic] at generated ⊢ <;> exact generated

theorem Pairing.dh_query_accepted {model : HaclStar.Model} (corresponds : model.Corresponds)
    {config : Client.Config} {view : Client.State} {client : ClientKeySource config view}
    {call : Signing.ServerCall} {server : Signing.ServerEmission call}
    (paired : Pairing client server) :
    (client.dhQuery (serverPrivate call.before call.group)).Accepted model :=
  client.dhQuery_accepted corresponds _ (paired.peer_public corresponds)

/-- Secrecy is applied to the same two independently generated scalars whose
public shares were identified by the actual signed transcript. -/
theorem Pairing.shared_secret {model : HaclStar.Model} (corresponds : model.Corresponds)
    {unknown : ByteArray → Prop} {independent : ByteArray → ByteArray → Prop}
    {queries : List DhQuery} (secrecy : DhSecrecy model unknown independent queries)
    {config : Client.Config} {view : Client.State} {client : ClientKeySource config view}
    {call : Signing.ServerCall} {server : Signing.ServerEmission call}
    (paired : Pairing client server)
    (queried : client.dhQuery (serverPrivate call.before call.group) ∈ queries)
    (fresh : independent (clientPrivate client.helloBefore call.group)
      (serverPrivate call.before call.group))
    (clientSecret : unknown (clientPrivate client.helloBefore call.group))
    (serverSecret : unknown (serverPrivate call.before call.group)) : unknown client.shared := by
  have group := paired.group
  apply secrecy _ queried (paired.dh_query_accepted corresponds)
  · cases selected : call.group <;>
      simpa only [ClientKeySource.dhQuery, group, selected, clientPrivate] using fresh
  · cases selected : call.group <;>
      simpa only [ClientKeySource.dhQuery, group, selected, clientPrivate] using clientSecret
  · exact serverSecret

/-- Actual transcript agreement determines the two generated ephemeral shares;
the remaining agreement premise concerns only the paired primitive DH calls. -/
theorem client_server_pair_extended {config : Client.Config} {view : Client.State}
    (client : ClientKeySource config view) {call : Signing.ServerCall}
    (source : ServerSource call) (server : Signing.ServerEmission call)
    {clientAppended serverAppended : ByteArray}
    (transcript : client.finishedBefore.transcript ++ clientAppended =
      server.transcript ++ serverAppended) :
    Nonempty (Pairing client server) := by
  have layout : client.helloBefore.transcript ++ (client.helloMessage.encoded ++
      (Client.transcriptMessages client.following ++ clientAppended)) =
        server.transcript ++ serverAppended := by
    rw [client.transcript] at transcript
    simpa only [ByteArray.append_assoc] using transcript
  obtain ⟨prefixEq, parsed, message⟩ := signed_flight client source server layout
  have serverParsed := client.helloParsed
  rw [message] at serverParsed
  obtain ⟨group, publicShare⟩ :=
    Handshake.encodeServerHello_parsed_keyShare server.helloEncoded serverParsed
  obtain ⟨clientPublic, selected, generated, exchanged⟩ := server_exchange_inputs server
  have encodedSuite := Handshake.encodeServerHello_parsed_suite server.helloEncoded serverParsed
  have chosen := client.helloSuite
  rw [encodedSuite, CipherSuite.code_roundtrip] at chosen
  have suite := client.suiteRetained.trans (Option.some.inj chosen).symm
  exact ⟨⟨clientPublic, prefixEq, parsed, message, suite, group, publicShare,
    selected, generated_client_share client.flight parsed selected,
    generated, exchanged⟩⟩

theorem client_server_pair {config : Client.Config} {view : Client.State}
    (client : ClientKeySource config view) {call : Signing.ServerCall}
    (source : ServerSource call) (server : Signing.ServerEmission call)
    {appended : ByteArray}
    (transcript : client.finishedBefore.transcript = server.transcript ++ appended) :
    Nonempty (Pairing client server) :=
  client_server_pair_extended client source server (clientAppended := ByteArray.empty)
    (serverAppended := appended) (by simpa only [ByteArray.append_empty] using transcript)

structure ServerPairing {serverConfig : Server.Config} {state : Server.State}
    {policy : Server.ClientAuthPolicy} (peer : Peers.ServerEvidence.Peer serverConfig state policy)
    {clientConfig : Client.Config} {view : Client.State}
    (client : ClientKeySource clientConfig view) where
  negotiated : Server.Authentication.NegotiatedHello serverConfig peer.certificateBefore
  finished : ServerFinishedEmission negotiated.call
  paired : Pairing client finished.signing
  pendingKeys : state.clientApplicationKeys? = negotiated.call.after.clientApplicationKeys?

/-- The client signature identifies the same generated hellos and pending
receiving epoch as the server's own complete execution. -/
theorem server_client_pair {serverConfig : Server.Config} {state : Server.State}
    {policy : Server.ClientAuthPolicy} (peer : Peers.ServerEvidence.Peer serverConfig state policy)
    {clientConfig : Client.Config} {view : Client.State}
    (client : ClientKeySource clientConfig view) {bytes : ByteArray}
    (signing : Signing.ClientEmission client.finishedBefore
      (client.finishedBefore.transcript ++ client.finishedMessage.encoded) bytes)
    (transcript : (client.finishedBefore.transcript ++ client.finishedMessage.encoded) ++
      signing.certificate.encoded = peer.signatureBefore.transcript) :
    Nonempty (ServerPairing peer client) := by
  obtain ⟨negotiated⟩ := peer.certificateHistory.negotiated_hello
    (by rw [peer.certificatePolicy]; rfl) peer.certificatePhase peer.certificateUnreceived
  obtain ⟨finished⟩ := negotiated.call.finished_emission
  have policyEq := congrArg Server.State.clientAuth negotiated.retained
  have originalPolicy : negotiated.call.before.clientAuth = some policy :=
    finished.policy.symm.trans (policyEq.symm.trans peer.certificatePolicy)
  have fullTranscript := finished.transcript
  rw [originalPolicy] at fullTranscript
  simp only [Option.isSome_some, Bool.true_or, ↓reduceIte] at fullTranscript
  have previousTranscript := congrArg Server.State.transcript negotiated.retained
  change peer.certificateBefore.transcript = negotiated.call.after.transcript at previousTranscript
  have equality : client.finishedBefore.transcript ++
      (client.finishedMessage.encoded ++ signing.certificate.encoded) =
      finished.signing.transcript ++
        (finished.signing.verify.encoded ++ (finished.message.encoded ++ peer.certificateMessage.encoded)) := by
    rw [peer.certificateTranscript, previousTranscript, fullTranscript] at transcript
    simpa only [ByteArray.append_assoc] using transcript
  obtain ⟨paired⟩ := client_server_pair_extended client
    ⟨serverConfig, negotiated.original, negotiated.prepared, negotiated.history, negotiated.context⟩ finished.signing equality
  have pending := congrArg Server.State.clientApplicationKeys? negotiated.retained
  exact ⟨⟨negotiated, finished, paired, peer.pendingKeys.trans pending⟩⟩

def clientSendingDerivation {config : Client.Config} {view : Client.State}
    (client : ClientKeySource config view) : KeyDerivation :=
  applicationDerivation client.shared
    (client.finishedBefore.transcript ++ client.finishedMessage.encoded) "c ap traffic" client.finishedBefore.suite
    (client.helloBefore.selectedPSK client.hello)

/-- The server's pending key is derived from the exact authenticated client's
shared secret and accepted server Finished, with the client-sending label. -/
theorem ServerPairing.receiving_refines {serverConfig : Server.Config} {state : Server.State}
    {policy : Server.ClientAuthPolicy} {peer : Peers.ServerEvidence.Peer serverConfig state policy}
    {clientConfig : Client.Config} {view : Client.State}
    {client : ClientKeySource clientConfig view} (paired : ServerPairing peer client)
    {keys : Record.TrafficKeys} (selected : state.clientApplicationKeys? = some keys)
    (shared : client.shared = paired.finished.signing.sharedSecret)
    (transcript : client.finishedBefore.transcript =
      paired.finished.signing.transcript ++ paired.finished.signing.verify.encoded)
    (message : client.finishedMessage = paired.finished.message) :
    KeyRefines (clientSendingDerivation client) keys := by
  obtain ⟨pending, installed, derived⟩ := paired.finished.clientKeys
  have same := Option.some.inj (installed.symm.trans (paired.pendingKeys.symm.trans selected))
  subst pending
  apply deriveTrafficKeys_refines
  simp only [clientSendingDerivation, shared, transcript, message, paired.paired.suite, paired.paired.noPSK]
  exact derived

end Tls.Authentication.Agreement
