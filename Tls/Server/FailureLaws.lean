module

public import Tls.Server
import all Tls.Server

set_option backward.do.legacy true

public section

namespace Tls.Server

/-- The published error prefix contains exactly the ServerHello/optional CCS
and the protected pre-signature bytes, with the keys returned by that seal. -/
def SigningFailureSource (state : State) (hello : Handshake.ClientHello)
    (scheme : Signing.Scheme) (smallRSA : Bool) (initial : Record.TrafficKeys)
    (serverHello : Handshake.Message) (handshakePrefix : ByteArray)
    (flight : SigningFailurePrefix) : Prop :=
  ∃ protectedBytes helloWire ccsWire,
    sealHandshakeFlight initial handshakePrefix 0 ByteArray.empty =
      .ok (flight.writeKeys, protectedBytes) ∧
    Record.encodePlaintext .handshake serverHello.encoded = .ok helloWire ∧
    (if !state.compatibilityCcsSent && !hello.legacySessionId.isEmpty then
      Record.encodePlaintext .changeCipherSpec (ByteArray.empty.push 1)
    else .ok ByteArray.empty) = .ok ccsWire ∧
    flight.wireBytes = helloWire ++ ccsWire ++ protectedBytes ∧
    flight.scheme = scheme ∧ flight.smallRSA = smallRSA

private theorem bind_ok {ε α β : Type} {action : Except ε α}
    {next : α → Except ε β} {returned : β}
    (success : (action >>= next) = .ok returned) :
    ∃ value, action = .ok value ∧ next value = .ok returned := by
  cases action with
  | error error => cases success
  | ok value => exact ⟨value, rfl, success⟩

private theorem record_ok {α : Type} {source : Except Record.Error α} {value : α}
    (success : liftRecord source = .ok value) : source = .ok value := by
  cases source with
  | error error => cases success
  | ok result => cases success; rfl

theorem buildSigningFailurePrefix_protected {state : State} {hello : Handshake.ClientHello}
    {scheme : Signing.Scheme} {smallRSA : Bool} {initial : Record.TrafficKeys}
    {serverHello : Handshake.Message} {handshakePrefix : ByteArray}
    {flight : SigningFailurePrefix}
    (success : buildSigningFailurePrefix state hello scheme smallRSA initial
      serverHello handshakePrefix = .ok flight) :
    SigningFailureSource state hello scheme smallRSA initial serverHello handshakePrefix flight := by
  unfold buildSigningFailurePrefix at success
  obtain ⟨⟨advanced, protectedBytes⟩, sealed, success⟩ := bind_ok success
  obtain ⟨helloWire, encoded, success⟩ := bind_ok success
  split at success
  · rename_i selected
    obtain ⟨ccsWire, ccs, success⟩ := bind_ok success
    cases success
    exact ⟨protectedBytes, helloWire, ccsWire, sealed, record_ok encoded,
      by simp only [selected, ite_true]; exact record_ok ccs, rfl, rfl, rfl⟩
  · rename_i unselected
    cases success
    exact ⟨protectedBytes, helloWire, ByteArray.empty, sealed, record_ok encoded,
      by simp [unselected], rfl, rfl, rfl⟩

/-- Error normalization retains owned output bytes and advanced write keys,
but prevents further reads and releases the retained signing inputs. This is
an output-state property, not a physical memory-zeroization assertion. -/
theorem failure_signing_terminal (state : State) (flight : SigningFailurePrefix)
    (pending : ByteArray) :
    let failed := failureFromError state (.signingFlightFailed flight) pending
    failed.wireBytes = pending ++ flight.wireBytes ∧
    failed.state.writeKeys? = some flight.writeKeys ∧
    failed.state.fatalClosed = true ∧
    failed.state.peerClosed = state.peerClosed ∧
    receiveEOF failed.state = .error .unexpectedEOF ∧
    failed.state.signingKey = none ∧
    failed.state.signingEntropy.nonce = none ∧
    failed.state.signingEntropy.blind = none ∧
    failed.state.x25519Private = ByteArray.empty ∧ failed.state.p256Private = none ∧
    failed.state.p384Private = none ∧ failed.state.p521Private = none ∧ failed.state.mlkemEntropy = none := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [receiveEOF, failureFromError]

end Tls.Server
