module

public import TLS13.X509.DER
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

set_option backward.do.legacy true
public section

/- Receiving policy parsing and RFC 9618 graph transitions follow Go 1.24.8
crypto/x509/parser.go and verify.go. Copyright The Go Authors; BSD-3-Clause,
see GO-LICENSE. Policy OIDs retain their content bytes: policy mappings in the
source deliberately do not validate those bytes as numeric OID arcs. -/
namespace TLS13.X509.PeerPolicies

abbrev Policy := ByteArray

def anyPolicy : Policy := ⟨#[85,29,32,0]⟩

/-- Bound the number of entries in each CertificatePolicies or PolicyMappings
extension before allocating further policy data or growing the path graph. -/
def maxPolicyEntries : Nat := 256

structure Data where
  policies : Array Policy := #[]
  mappings : Array (Policy × Policy) := #[]
  requireExplicit : Option Int := none
  inhibitMapping : Option Int := none
  inhibitAny : Option Int := none
  deriving BEq, Inhabited

private def read (reader : DER.Reader) (tag : DER.Tag) : Except String (DER.TLV × DER.Reader) := do
  let (value,next) ← reader.readTLV
  value.requireTag tag
  return (value,next)

private def head (bytes : ByteArray) (tag : DER.Tag) (strict : Bool) : Except String DER.TLV := do
  let (value, tail) ← read (DER.Reader.ofBytes bytes) tag
  if strict then tail.requireEnd "policy extension"
  return value

/-- Go's newOIDFromDER checks minimal base-128 groups without imposing an
artificial arc-size bound or converting the arcs to machine integers. -/
def validOID (bytes : ByteArray) : Bool := Id.run do
  if bytes.isEmpty then return false
  let mut first := true
  for byte in bytes do
    if first && byte == 128 then return false
    first := byte < 128
  return first

private def displayText (value : DER.TLV) : Except String Unit := do
  if value.tag.tagClass != .universal || value.contents.isEmpty then throw "invalid DisplayText"
  let valid := match value.tag.number with
    | 12 => (String.fromUTF8? value.contents).isSome
    | 22 => value.contents.data.all (· ≤ 127)
    | 26 => value.contents.data.all (fun b => 32 ≤ b && b ≤ 126)
    | 30 => value.contents.size % 2 == 0
    | _ => false
  unless valid do throw "invalid DisplayText"

/-- Recognize the two RFC 5280 §4.2.1.4 policy qualifiers. Their original
bytes remain available for display in the enclosing raw extension. -/
private def checkQualifier (id : ByteArray) (value : DER.TLV) (required : Bool) :
    Except String Unit := do
  if id == ByteArray.mk #[43,6,1,5,5,7,2,1] then
    value.requireTag ⟨.universal,false,22⟩ "CPSuri"
    unless value.contents.data.all (· ≤ 127) do throw "invalid CPSuri"
  else if id == ByteArray.mk #[43,6,1,5,5,7,2,2] then
    value.requireTag DER.Tag.sequence "UserNotice"
    let mut fields := value.reader
    if !fields.atEnd then
      let (field, rest) ← fields.readTLV
      if field.tag == DER.Tag.sequence then
        let (organization, cursor) ← field.reader.readTLV
        displayText organization
        let (numbers, cursor) ← read cursor DER.Tag.sequence
        cursor.requireEnd "NoticeReference"
        for number in ← DER.decodeAll numbers.contents do
          number.requireTag DER.Tag.integer "noticeNumber"
        fields := rest
    if !fields.atEnd then
      let (text, rest) ← fields.readTLV
      displayText text
      rest.requireEnd "UserNotice"
  else if required then throw "unrecognized policy qualifier"

private def policies (bytes : ByteArray) (strict critical : Bool) : Except String (Array Policy) := do
  let mut reader := (← head bytes DER.Tag.sequence strict).reader
  if strict && reader.atEnd then throw "empty policy sequence"
  let mut result := #[]
  let mut seen : Std.HashSet Policy := {}
  for _ in [:maxPolicyEntries] do
    if reader.atEnd then return result
    let (entry,next) ← read reader DER.Tag.sequence
    let (oid,fields) ← read entry.reader DER.Tag.objectIdentifier
    unless validOID oid.contents do throw "invalid OID"
    let (duplicate, updated) := seen.containsThenInsert oid.contents
    if duplicate then throw "duplicate policy OID"
    seen := updated
    if strict && !fields.atEnd then
      let (qualifiers, tail) ← read fields DER.Tag.sequence
      tail.requireEnd "PolicyInformation"
      if qualifiers.contents.isEmpty then throw "empty policy qualifiers"
      for qualifier in ← DER.decodeAll qualifiers.contents do
        qualifier.requireTag DER.Tag.sequence "PolicyQualifierInfo"
        let (id, rest) ← read qualifier.reader DER.Tag.objectIdentifier
        unless validOID id.contents do throw "invalid policy qualifier OID"
        let (value, rest) ← rest.readTLV
        rest.requireEnd "PolicyQualifierInfo"
        checkQualifier id.contents value (critical || oid.contents == anyPolicy)
    result := result.push oid.contents
    reader := next
  if reader.atEnd then return result else throw "too many certificate policies"

private def mappings (bytes : ByteArray) (strict : Bool) : Except String (Array (Policy × Policy)) := do
  let mut reader := (← head bytes DER.Tag.sequence strict).reader
  if strict && reader.atEnd then throw "empty policy sequence"
  let mut result := #[]
  for _ in [:maxPolicyEntries] do
    if reader.atEnd then return result
    let (entry,next) ← read reader DER.Tag.sequence
    let (issuer,cursor) ← read entry.reader DER.Tag.objectIdentifier
    let (subject,tail) ← read cursor DER.Tag.objectIdentifier
    if strict then
      tail.requireEnd "PolicyMapping"
      unless validOID issuer.contents && validOID subject.contents do throw "invalid policy mapping OID"
    result := result.push (issuer.contents,subject.contents)
    reader := next
  if reader.atEnd then return result else throw "too many policy mappings"

private def signed (bytes : ByteArray) : Except String Int := do
  if bytes.isEmpty || bytes.size > 8 then throw "invalid integer size"
  if bytes.size > 1 && ((bytes[0]! == 0 && bytes[1]! < 128) ||
      (bytes[0]! == 255 && bytes[1]! ≥ 128)) then throw "non-minimal integer"
  let value := Int.ofNat (DER.Reader.lengthValue bytes)
  return if bytes[0]! < 128 then value else value - 2^(8*bytes.size)

private def constraintTag (number : Nat) : DER.Tag :=
  ⟨.contextSpecific,false,number⟩

private def optionalConstraint (reader : DER.Reader) (number : Nat) :
    Except String (Option Int × DER.Reader) := do
  -- PeekASN1Tag does not parse any unrecognized trailing field.
  if reader.bytes[reader.offset]? != some (UInt8.ofNat (128+number)) then return (none,reader)
  let (value,next) ← read reader (constraintTag number)
  return (some (← signed value.contents),next)

private def constraints (bytes : ByteArray) (strict : Bool) : Except String (Option Int × Option Int) := do
  let reader := (← head bytes DER.Tag.sequence strict).reader
  let (explicit,reader) ← optionalConstraint reader 0
  let (mapping,tail) ← optionalConstraint reader 1
  if strict then
    tail.requireEnd "PolicyConstraints"
    if explicit.isNone && mapping.isNone then throw "empty policy constraints"
    if explicit.any (· < 0) || mapping.any (· < 0) then throw "negative policy constraint"
  return (explicit,mapping)

/-- Both certificate decoders use strict, complete DER framing for path
controls. The standalone Go policy-vector adapter also supports its source's
more permissive input grammar. -/
def parseExtension (data : Data) (oid : OID) (bytes : ByteArray)
    (critical : Bool := false) (strict : Bool := true) :
    Except String Data := do
  if oid.arcs == #[2,5,29,32] then
    return {data with policies := ← (policies bytes strict critical).mapError (fun _ => "x509: invalid certificate policies")}
  else if oid.arcs == #[2,5,29,33] then
    return {data with mappings := ← (mappings bytes strict).mapError (fun _ => "x509: invalid policy mappings extension")}
  else if oid.arcs == #[2,5,29,36] then
    let (explicit,mapping) ← (constraints bytes strict).mapError (fun _ => "x509: invalid policy constraints extension")
    return {data with requireExplicit := explicit, inhibitMapping := mapping}
  else if oid.arcs == #[2,5,29,54] then
    let value ← (do signed (← head bytes DER.Tag.integer strict).contents).mapError
      (fun _ => "x509: invalid inhibit any policy extension")
    if strict && value < 0 then throw "x509: invalid inhibit any policy extension"
    return {data with inhibitAny := some value}
  return data

/-- Source-compatible extension decoding, including ignored qualifiers and
trailing bytes, duplicate-policy rejection, and signed 64-bit counters. -/
def parse (extensions : Array (OID × ByteArray)) : Except String Data :=
  extensions.foldlM (fun data (oid, bytes) => parseExtension data oid bytes (strict := false)) {}

structure CertificateData where
  data : Data := {}
  selfIssued : Bool := false
  deriving Inhabited

/-- Fixed caller defaults are all false with an empty (Any) user policy set.
The explicit options also allow direct adaptation of the pinned graph vectors. -/
structure Options where
  requireExplicit : Bool := false
  inhibitMapping : Bool := false
  inhibitAny : Bool := false
  policies : Array Policy := #[]
  deriving Inhabited

structure Node where
  policy : Policy
  expected : Array Policy
  parents : Array Nat
  depth : Nat
  active : Bool := true
  deriving Inhabited

structure Graph where
  nodes : Array Node := #[⟨anyPolicy,#[anyPolicy],#[],0,true⟩]
  depth : Nat := 0
  deriving Inhabited

private def atDepth (graph : Graph) (depth : Nat) : Array Nat :=
  (Array.range graph.nodes.size).filter fun id => graph.nodes[id]!.active && graph.nodes[id]!.depth == depth

-- RFC 9618 §5.2: pruning the last policy at the current depth ends graph processing.
private def liveGraph? (graph : Graph) : Option Graph :=
  if (atDepth graph graph.depth).isEmpty then none else some graph

private def findPolicy (graph : Graph) (depth : Nat) (policy : Policy) : Option Nat :=
  (atDepth graph depth).find? fun id => graph.nodes[id]!.policy == policy

private def insert (graph : Graph) (policy : Policy) (parents : Array Nat)
    (expected : Array Policy) : Graph :=
  {graph with nodes := graph.nodes.push ⟨policy,expected,parents,graph.depth,true⟩}

private def remove (graph : Graph) (id : Nat) : Graph :=
  {graph with nodes := graph.nodes.mapIdx fun index node =>
    {node with active := node.active && index != id, parents := node.parents.filter (· != id)}}

private def prune (graph : Graph) : Graph := Id.run do
  let mut graph := graph
  for offset in [:graph.depth-1] do
    let depth := graph.depth-1-offset
    for id in atDepth graph depth do
      if !graph.nodes.any (fun child => child.active && child.parents.any (· == id)) then
        graph := remove graph id
  return graph

private def expectedParents (graph : Graph) (policy : Policy) : Array Nat :=
  (atDepth graph (graph.depth-1)).filter fun id =>
    graph.nodes[id]!.expected.any (fun expected => expected == policy)

private def grow (graph : Graph) (data : Data) (allowAny : Bool) : Graph := Id.run do
  let mut graph := {graph with depth := graph.depth+1}
  for policy in data.policies do
    if policy != anyPolicy then
      let mut parents := expectedParents graph policy
      if parents.isEmpty then
        if let some id := findPolicy graph (graph.depth-1) anyPolicy then parents := #[id]
      if !parents.isEmpty then graph := insert graph policy parents #[policy]
  if data.policies.any (· == anyPolicy) && allowAny then
    let previous := graph
    for id in atDepth previous (previous.depth-1) do
      for expected in previous.nodes[id]!.expected do
        if (findPolicy graph graph.depth expected).isNone then
          graph := insert graph expected (expectedParents previous expected) #[expected]
  return prune graph

private def applyMappings (graph : Graph) (data : Data) (allowMapping : Bool) : Graph := Id.run do
  let mut graph := graph
  if !allowMapping then
    for (issuer,_) in data.mappings do
      if let some id := findPolicy graph graph.depth issuer then graph := remove graph id
      graph := prune graph
  else
    -- Group once while retaining the source order of both issuers and subjects.
    let mut issuers := #[]
    let mut subjects : Std.HashMap Policy (Array Policy) := {}
    for (issuer,subject) in data.mappings do
      if !subjects.contains issuer then issuers := issuers.push issuer
      subjects := subjects.alter issuer fun previous => some ((previous.getD #[]).push subject)
    for issuer in issuers do
      let expected := subjects.getD issuer #[]
      if let some id := findPolicy graph graph.depth issuer then
        graph := {graph with nodes := graph.nodes.modify id fun node => {node with expected}}
      else if let some id := findPolicy graph graph.depth anyPolicy then
        -- RFC 9618 §5.4 gives the new issuer and anyPolicy the same parent at depth i-1.
        graph := insert graph issuer graph.nodes[id]!.parents expected
  return graph

def constrain (current : Nat) (counter : Option Int) : Nat :=
  match counter with | some value => if 0 ≤ value then min current value.toNat else current | none => current

structure State where
  graph : Option Graph := some {}
  explicitPolicy : Nat
  policyMapping : Nat
  inhibitAny : Nat
  deriving Inhabited

def initial (count : Nat) (options : Options) : State :=
  ⟨some {},if options.requireExplicit then 0 else count+1,
    if options.inhibitMapping then 0 else count+1,if options.inhibitAny then 0 else count+1⟩

/-- One actual graph transition, ordered from the trust anchor toward the leaf.
None is a policy failure; a state with graph=None can still be acceptable when
no certificate has required an explicit policy. -/
def step (state : State) (certificate : CertificateData) (leaf : Bool) : Option State := do
  -- RFC 5280 §6.1.4(a) applies even when there is no graph or mapping is inhibited.
  if !leaf && certificate.data.mappings.any (fun (issuer,subject) =>
      issuer == anyPolicy || subject == anyPolicy) then failure
  let mut state := state
  if certificate.data.policies.isEmpty then state := {state with graph := none}
  if let some graph := state.graph then
    let graph := grow graph certificate.data (state.inhibitAny > 0 || (!leaf && certificate.selfIssued))
    state := {state with graph := liveGraph? graph}
  if !leaf && !certificate.data.mappings.isEmpty then
    if let some graph := state.graph then
      state := {state with graph := liveGraph? (applyMappings graph certificate.data (state.policyMapping > 0))}
  if state.explicitPolicy == 0 && state.graph.isNone then failure
  if !leaf then
    let subtract := if certificate.selfIssued then 0 else 1
    state := {state with
      explicitPolicy := constrain (state.explicitPolicy-subtract) certificate.data.requireExplicit
      policyMapping := constrain (state.policyMapping-subtract) certificate.data.inhibitMapping
      inhibitAny := constrain (state.inhibitAny-subtract) certificate.data.inhibitAny}
  return state

private def authorityPolicies (graph : Graph) : Array Policy := Id.run do
  let mut result := #[]
  for node in graph.nodes do
    if node.active && node.policy != anyPolicy && node.parents.size == 1 &&
        graph.nodes[node.parents[0]!]!.policy == anyPolicy then result := result.push node.policy
  if (findPolicy graph graph.depth anyPolicy).isSome then result := result.push anyPolicy
  return result

def acceptedPolicies (state : State) (options : Options) : Array Policy :=
  let authority := state.graph.map authorityPolicies |>.getD #[]
  if options.policies.isEmpty || (options.policies.size == 1 && options.policies[0]! == anyPolicy) then authority
  else if authority.any (· == anyPolicy) then options.policies
  else authority.filter fun policy => options.policies.any (· == policy)

def finish (state : State) (leaf : CertificateData) (options : Options) : Bool :=
  let explicit := if leaf.data.requireExplicit == some 0 then 0 else state.explicitPolicy-1
  explicit != 0 || !(acceptedPolicies state options).isEmpty

def evaluate (chain : Array CertificateData) (options : Options := {}) : Option State := do
  let count := chain.size-1
  let mut state := initial count options
  for offset in [:count] do
    let index := count-1-offset
    state ← step state chain[index]! (index == 0)
  return state

/-- The application uses default VerifyOptions: Any user policy, unrestricted
initial counters, and certificate-supplied policy constraints. The trust anchor
is excluded from graph transitions as in the source. -/
def valid (chain : Array CertificateData) (options : Options := {}) : Bool :=
  if chain.size ≤ 1 then true else
    match evaluate chain options with
    | none => false
    | some state => finish state chain[0]! options

theorem constrain_le (current : Nat) (counter : Option Int) : constrain current counter ≤ current := by
  cases counter with
  | none => exact Nat.le_refl _
  | some value =>
    simp only [constrain]
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

theorem finish_required {state : State} {leaf : CertificateData} {options : Options}
    (required : leaf.data.requireExplicit = some 0) (accepted : finish state leaf options = true) :
    (acceptedPolicies state options).isEmpty = false := by
  simpa [finish,required] using accepted

theorem valid_source {chain : Array CertificateData} {options : Options}
    (multiple : 1 < chain.size) (accepted : valid chain options = true) :
    ∃ state, evaluate chain options = some state ∧ finish state chain[0]! options = true := by
  unfold valid at accepted
  simp only [Nat.not_le.mpr multiple,↓reduceIte] at accepted
  split at accepted <;> simp_all

theorem anchor_only (certificate : CertificateData) (options : Options) :
    valid #[certificate] options = true := by simp [valid]

end TLS13.X509.PeerPolicies
