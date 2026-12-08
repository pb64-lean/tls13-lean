module

public import Tls.Authentication.Role
public import Tls.Handshake

set_option backward.do.legacy true

public section

namespace Tls.Authentication

/-- An application-assigned endpoint identity, including its protocol role. -/
structure SessionId where
  principal : Nat
  role : Role
  session : Nat
  deriving DecidableEq

structure Ephemeral where
  owner : SessionId
  group : Handshake.NamedGroup
  privateKey : ByteArray

/-- The application assigns a revision to each consumed endpoint state. -/
structure StateUse where
  owner : SessionId
  revision : Nat
  deriving DecidableEq

/-- Finite execution discipline supplied by the caller. Fresh private scalars
belong to one endpoint and group; a state revision is consumed at most once.
The pure API does not prevent callers from copying a state. -/
structure Discipline where
  ephemerals : List Ephemeral
  uses : List StateUse
  fresh : ∀ first ∈ ephemerals, ∀ second ∈ ephemerals,
    first.privateKey = second.privateKey →
      first.owner = second.owner ∧ first.group = second.group
  singleUse : uses.Nodup

def Discipline.Registered (discipline : Discipline) (owner : SessionId)
    (group : Handshake.NamedGroup) (privateKey : ByteArray) : Prop :=
  Ephemeral.mk owner group privateKey ∈ discipline.ephemerals

/-- Independence is a cryptographic assumption about the two registered
inputs, separate from uniqueness of their endpoint assignments. -/
structure Discipline.Exchange (discipline : Discipline)
    (independent : ByteArray → ByteArray → Prop) (localOwner peerOwner : SessionId)
    (group : Handshake.NamedGroup) (localPrivate peerPrivate : ByteArray) : Prop where
  localRegistered : discipline.Registered localOwner group localPrivate
  peerRegistered : discipline.Registered peerOwner group peerPrivate
  distinctOwners : localOwner ≠ peerOwner
  independentInputs : independent localPrivate peerPrivate

theorem Discipline.Exchange.private_ne {discipline : Discipline}
    {independent : ByteArray → ByteArray → Prop} {localOwner peerOwner : SessionId}
    {group : Handshake.NamedGroup} {localPrivate peerPrivate : ByteArray}
    (exchange : discipline.Exchange independent localOwner peerOwner group localPrivate peerPrivate) :
    localPrivate ≠ peerPrivate := by
  intro equal
  exact exchange.distinctOwners (discipline.fresh _ exchange.localRegistered
    _ exchange.peerRegistered equal).1

theorem Discipline.registered_owner {discipline : Discipline}
    {first second : SessionId} {firstGroup secondGroup : Handshake.NamedGroup}
    {privateKey : ByteArray}
    (left : discipline.Registered first firstGroup privateKey)
    (right : discipline.Registered second secondGroup privateKey) :
    first = second ∧ firstGroup = secondGroup :=
  discipline.fresh _ left _ right rfl

theorem Discipline.consume_once (discipline : Discipline)
    {earlier later : List StateUse} {state : StateUse}
    (schedule : discipline.uses = earlier ++ state :: later) :
    state ∉ earlier ∧ state ∉ later := by
  have unique := discipline.singleUse
  rw [schedule, List.nodup_append] at unique
  exact ⟨fun member => unique.2.2 state member state (by simp) rfl,
    (List.nodup_cons.mp unique.2.1).1⟩

end Tls.Authentication
