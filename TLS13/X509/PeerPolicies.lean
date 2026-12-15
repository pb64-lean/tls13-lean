module

public import TLS13.X509.DER

set_option backward.do.legacy true
public section

/- Receiving policy parsing and RFC 9618 graph transitions follow Go 1.24.8
crypto/x509/parser.go and verify.go. Copyright The Go Authors; BSD-3-Clause,
see GO-LICENSE. Policy OIDs retain their content bytes: policy mappings in the
source deliberately do not validate those bytes as numeric OID arcs. -/
namespace TLS13.X509.PeerPolicies

abbrev Policy := ByteArray

def anyPolicy : Policy := ⟨#[85,29,32,0]⟩

structure Data where
  policies : Array Policy := #[]
  mappings : Array (Policy × Policy) := #[]
  requireExplicit : Option Int := none
  inhibitMapping : Option Int := none
  inhibitAny : Option Int := none
  deriving Inhabited

private def read (reader : DER.Reader) (tag : DER.Tag) : Except String (DER.TLV × DER.Reader) := do
  let (value,next) ← reader.readTLV
  value.requireTag tag
  return (value,next)

private def head (bytes : ByteArray) (tag : DER.Tag) : Except String DER.TLV := do
  return (← read (DER.Reader.ofBytes bytes) tag).1

/-- Go's newOIDFromDER checks minimal base-128 groups without imposing an
artificial arc-size bound or converting the arcs to machine integers. -/
def validOID (bytes : ByteArray) : Bool := Id.run do
  if bytes.isEmpty then return false
  let mut first := true
  for byte in bytes do
    if first && byte == 128 then return false
    first := byte < 128
  return first

private def policies (bytes : ByteArray) : Except String (Array Policy) := do
  let mut reader := (← head bytes DER.Tag.sequence).reader
  let mut result := #[]
  for _ in [:bytes.size] do
    if reader.atEnd then return result
    let (entry,next) ← read reader DER.Tag.sequence
    let (oid,_) ← read entry.reader DER.Tag.objectIdentifier
    if !validOID oid.contents || result.any (fun old => old == oid.contents) then throw "invalid OID"
    result := result.push oid.contents
    reader := next
  if reader.atEnd then return result else throw "invalid policy sequence"

private def mappings (bytes : ByteArray) : Except String (Array (Policy × Policy)) := do
  let mut reader := (← head bytes DER.Tag.sequence).reader
  let mut result := #[]
  for _ in [:bytes.size] do
    if reader.atEnd then return result
    let (entry,next) ← read reader DER.Tag.sequence
    let (issuer,cursor) ← read entry.reader DER.Tag.objectIdentifier
    let (subject,_) ← read cursor DER.Tag.objectIdentifier
    result := result.push (issuer.contents,subject.contents)
    reader := next
  if reader.atEnd then return result else throw "invalid mapping sequence"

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

private def constraints (bytes : ByteArray) : Except String (Option Int × Option Int) := do
  let reader := (← head bytes DER.Tag.sequence).reader
  let (explicit,reader) ← optionalConstraint reader 0
  let (mapping,_) ← optionalConstraint reader 1
  return (explicit,mapping)

/-- Source-compatible extension decoding, including ignored qualifiers and
trailing bytes, duplicate-policy rejection, and signed 64-bit counters. Duplicate
extension OIDs are rejected by the enclosing receiving certificate parser. -/
def parse (extensions : Array (OID × ByteArray)) : Except String Data := do
  let mut result : Data := {}
  for (oid,bytes) in extensions do
    if oid.arcs == #[2,5,29,32] then
      result := {result with policies := ← (policies bytes).mapError (fun _ => "x509: invalid certificate policies")}
    else if oid.arcs == #[2,5,29,33] then
      result := {result with mappings := ← (mappings bytes).mapError (fun _ => "x509: invalid policy mappings extension")}
    else if oid.arcs == #[2,5,29,36] then
      let (explicit,mapping) ← (constraints bytes).mapError (fun _ => "x509: invalid policy constraints extension")
      result := {result with requireExplicit := explicit, inhibitMapping := mapping}
    else if oid.arcs == #[2,5,29,54] then
      let value ← (do signed (← head bytes DER.Tag.integer).contents).mapError
        (fun _ => "x509: invalid inhibit any policy extension")
      result := {result with inhibitAny := some value}
  return result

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
    let mut seen : Array Policy := #[]
    for (issuer,_) in data.mappings do
      if seen.any (· == issuer) then continue
      seen := seen.push issuer
      let expected := (data.mappings.filter (fun pair => pair.1 == issuer)).map (·.2)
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
