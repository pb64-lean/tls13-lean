module

public import HaclStar.Model
public import Tls.Handshake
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
import all Tls.Client.Authentication
import all Tls.Authentication.Signing
import all Tls.Authentication.Keys
import all Tls.Authentication.Finished
import all TLS13.KeySchedule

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

/-- Correctness of DH agreement, restricted to the actual paired calls in a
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
  history : Server.Authentication.History (Server.start config) call.before
  hello : Server.Authentication.ExactHelloContext call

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
  · obtain ⟨hash, retryMessage, hashCanonical, hashType, retryTranscript⟩ :=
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

def clientPrivate (state : Client.State) (group : Handshake.NamedGroup) : ByteArray :=
  match group with
  | .x25519 => state.x25519Private
  | .secp256r1 => state.p256Private.getD ByteArray.empty

def serverPrivate (state : Server.State) (group : Handshake.NamedGroup) : ByteArray :=
  match group with
  | .x25519 => state.x25519Private
  | .secp256r1 => state.p256Private.getD ByteArray.empty

def DhResult (model : HaclStar.Model) (group : Handshake.NamedGroup)
    (privateKey publicKey shared : ByteArray) : Prop :=
  match group with
  | .x25519 => model.x25519 privateKey publicKey = some shared
  | .secp256r1 => model.p256 privateKey publicKey = some shared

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

theorem generated_client_share {config : Client.Config} {initial : Client.Output}
    {before : Client.State} {hello : Handshake.ClientHello}
    {group : Handshake.NamedGroup} {publicKey : ByteArray}
    (source : Client.HelloSource config initial)
    (initialView : Client.authenticationView before = Client.authenticationView initial.state)
    (parsed : Handshake.parseClientHello source.hello = .ok hello)
    (selected : ClientShare hello group publicKey) :
    PeerEphemeralPublic .native group (clientPrivate before group) publicKey := by
  have shares := Handshake.encodeClientHello_parse_keyShares source.encoded parsed
  have xprivate : before.x25519Private = config.x25519Private :=
    (congrArg Client.State.x25519Private initialView).trans source.x25519Private
  have pprivate : before.p256Private = config.p256Private :=
    (congrArg Client.State.p256Private initialView).trans source.p256Private
  have xx : (Handshake.NamedGroup.x25519 == Handshake.NamedGroup.x25519) = true := rfl
  have xp : (Handshake.NamedGroup.x25519 == Handshake.NamedGroup.secp256r1) = false := rfl
  have pp : (Handshake.NamedGroup.secp256r1 == Handshake.NamedGroup.secp256r1) = true := rfl
  cases group with
  | x25519 =>
      unfold ClientShare Server.clientShare? at selected
      rw [shares] at selected
      cases present : source.p256Public <;>
        simp [present, xx] at selected
      all_goals
        simpa only [PeerEphemeralPublic, clientPrivate,
          HaclStar.Model.native, xprivate] using selected
  | secp256r1 =>
      unfold ClientShare Server.clientShare? at selected
      rw [shares] at selected
      cases present : source.p256Public with
      | none => simp [present, xp] at selected
      | some key =>
          simp [present, xp, pp] at selected
          cases privateSelected : config.p256Private with
          | none =>
              have absent := source.p256Absent privateSelected
              rw [present] at absent
              cases absent
          | some privateKey =>
              have generated := source.p256Selected privateKey privateSelected
              simpa only [PeerEphemeralPublic, clientPrivate, HaclStar.Model.native,
                pprivate, privateSelected, Option.getD_some, present, selected] using generated

/-- The two actual endpoint exchanges identified by their signed hello prefix. -/
structure Pairing {config : Client.Config} {view : Client.State}
    (client : ClientKeySource config view) {call : Signing.ServerCall}
    (server : Signing.ServerEmission call) where
  initialHello : Client.HelloSource config client.initial
  clientPublic : ByteArray
  transcriptPrefix : call.transcriptPrefix = initialHello.hello.encoded
  clientParsed : Handshake.parseClientHello initialHello.hello = .ok call.hello
  serverMessage : client.helloMessage = server.hello
  group : client.hello.selectedGroup = call.group
  serverPublic : client.hello.keyExchange = server.publicShare
  selectedClient : ClientShare call.hello call.group clientPublic
  clientGenerated : PeerEphemeralPublic .native call.group
    (clientPrivate client.helloBefore call.group) clientPublic
  serverGenerated : PeerEphemeralPublic .native call.group
    (serverPrivate call.before call.group) server.publicShare
  serverExchanged : DhResult .native call.group (serverPrivate call.before call.group)
    clientPublic server.sharedSecret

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
    client.initial.state.transcript = call.transcriptPrefix :=
  paired.initialHello.transcript.trans paired.transcriptPrefix.symm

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
      corresponds.x25519Base, corresponds.p256Public] at generated ⊢ <;> exact generated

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
  obtain ⟨initialHello⟩ := Client.start_hello_source client.started
  have layout : initialHello.hello.encoded ++ (client.helloMessage.encoded ++
      (Client.transcriptMessages client.following ++ clientAppended)) =
        server.transcript ++ serverAppended := by
    rw [client.transcript, initialHello.transcript] at transcript
    simpa only [ByteArray.append_assoc] using transcript
  obtain ⟨prefixEq, parsed, message⟩ := server_signed_hellos_append source server
    initialHello.canonical client.helloCanonical (clientHello_messageType initialHello) layout
  have serverParsed := client.helloParsed
  rw [message] at serverParsed
  obtain ⟨group, publicShare⟩ :=
    Handshake.encodeServerHello_parsed_keyShare server.helloEncoded serverParsed
  obtain ⟨clientPublic, selected, generated, exchanged⟩ := server_exchange_inputs server
  exact ⟨⟨initialHello, clientPublic, prefixEq, parsed, message, group, publicShare,
    selected, generated_client_share initialHello client.initialView parsed selected,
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
    peer.certificatePhase peer.certificateUnreceived
  obtain ⟨finished⟩ := negotiated.call.finished_emission
  have policyEq := congrArg Server.State.clientAuth negotiated.retained
  have originalPolicy : negotiated.call.before.clientAuth = some policy :=
    finished.policy.symm.trans (policyEq.symm.trans peer.certificatePolicy)
  have fullTranscript := finished.transcript
  rw [originalPolicy] at fullTranscript
  simp only [Option.isSome_some, ↓reduceIte] at fullTranscript
  have previousTranscript := congrArg Server.State.transcript negotiated.retained
  change peer.certificateBefore.transcript = negotiated.call.after.transcript at previousTranscript
  have equality : client.finishedBefore.transcript ++
      (client.finishedMessage.encoded ++ signing.certificate.encoded) =
      finished.signing.transcript ++
        (finished.signing.verify.encoded ++ (finished.message.encoded ++ peer.certificateMessage.encoded)) := by
    rw [peer.certificateTranscript, previousTranscript, fullTranscript] at transcript
    simpa only [ByteArray.append_assoc] using transcript
  obtain ⟨paired⟩ := client_server_pair_extended client
    ⟨serverConfig, negotiated.history, negotiated.context⟩ finished.signing equality
  have pending := congrArg Server.State.clientApplicationKeys? negotiated.retained
  exact ⟨⟨negotiated, finished, paired, peer.pendingKeys.trans pending⟩⟩

def clientSendingDerivation {config : Client.Config} {view : Client.State}
    (client : ClientKeySource config view) : KeyDerivation :=
  applicationDerivation client.shared
    (client.finishedBefore.transcript ++ client.finishedMessage.encoded) "c ap traffic"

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
  simp only [clientSendingDerivation, shared, transcript, message]
  exact derived

end Tls.Authentication.Agreement
