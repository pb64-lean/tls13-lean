import Tls.PeerTrust.Policy
import TLS13.X509.PEM

/- Graph cases adapt Go 1.24.8 crypto/x509/verify_test.go:TestPoliciesValid;
Copyright The Go Authors, BSD-3-Clause (GO-LICENSE). -/
open TLS13.X509 PeerPolicies

private def check (value : Bool) (message : String) : IO Unit :=
  unless value do throw (IO.userError message)

private def get (value : Except String α) : IO α :=
  match value with | .ok result => pure result | .error message => throw (IO.userError message)

private def bytes (values : List Nat) : ByteArray := ⟨(values.map UInt8.ofNat).toArray⟩

private def tlv (tag : Nat) (body : ByteArray) : ByteArray :=
  bytes [tag] ++ (if body.size < 128 then bytes [body.size] else bytes [129,body.size]) ++ body

private def extension (last : Nat) (body : ByteArray) : Array (OID × ByteArray) :=
  #[(⟨#[2,5,29,last]⟩,body)]

private def cp (oid : ByteArray) (qualifiers : ByteArray := .empty) : ByteArray :=
  tlv 48 (tlv 6 oid ++ qualifiers)

private def policyEntryBounds : IO Unit := do
  let sequence := fun (body : ByteArray) => DER.encodeHeader .sequence body.size ++ body
  let oid := fun (index : Nat) => bytes [42, index / 128, index % 128]
  let policies := (Array.range maxPolicyEntries).map oid
  let mappings := policies.map fun p => (p, oid 0)
  let mapping := fun (pair : Policy × Policy) => tlv 48 (tlv 6 pair.1 ++ tlv 6 pair.2)
  let policyBody := policies.foldl (fun body p => body ++ cp p) ByteArray.empty
  let mappingBody := mappings.foldl (fun body pair => body ++ mapping pair) ByteArray.empty
  for strict in [true,false] do
    let decode := fun id body => parseExtension {} id (sequence body) (strict := strict)
    let parsed ← get (decode OID.certificatePolicies policyBody)
    check (parsed.policies == policies) "policy order at the entry limit"
    let mapped ← get (decode OID.policyMappings mappingBody)
    check (mapped.mappings == mappings) "mapping order at the entry limit"
    let extra := oid maxPolicyEntries
    check (!(decode OID.certificatePolicies (policyBody ++ cp extra)).isOk) "excess policies"
    check (!(decode OID.policyMappings (mappingBody ++ mapping (extra, oid 0))).isOk) "excess mappings"
    check (!(decode OID.certificatePolicies (cp (oid 0) ++ cp (oid 1) ++ cp (oid 0))).isOk)
      "non-adjacent duplicate policy"

private def parserCases : IO Unit := do
  let one := bytes [42,3]
  let two := bytes [42,4]
  let parsed ← get (parse (extension 32 (tlv 48 (cp one (bytes [255])) ++ bytes [0])))
  check (parsed.policies == #[one]) "policy qualifiers/trailing bytes should be ignored"
  for input in [bytes [0],tlv 48 (cp one ++ cp one),tlv 48 (cp .empty),
      tlv 48 (cp (bytes [128,1])),tlv 48 (cp (bytes [42,129]))] do
    check (!(parse (extension 32 input)).isOk) "invalid or duplicate policy accepted"
  let enormous := bytes [42,129] ++ ⟨Array.replicate 40 128⟩ ++ bytes [1]
  check ((parse (extension 32 (tlv 48 (cp enormous)))).isOk) "valid large policy arc rejected"
  let mapping ← get (parse (extension 33 (tlv 48 (tlv 48 (tlv 6 .empty ++ tlv 6 (bytes [128]) ++ bytes [255])))))
  check (mapping.mappings == #[(.empty,bytes [128])]) "Go mapping OID bytes were overvalidated"
  check (!(parse (extension 33 (tlv 48 (tlv 48 (tlv 6 one))))).isOk) "missing subject mapping accepted"
  let counter ← get (parse (extension 36 (tlv 48 (tlv 128 (bytes [0]) ++ tlv 129 (bytes [255]) ++ bytes [255]))))
  check (counter.requireExplicit == some 0 && counter.inhibitMapping == some (-1)) "signed policy constraints"
  let reordered ← get (parse (extension 36 (tlv 48 (tlv 129 (bytes [1]) ++ tlv 128 (bytes [0])))))
  check (reordered.requireExplicit.isNone && reordered.inhibitMapping == some 1) "constraint order/trailing semantics"
  for input in [tlv 128 .empty,tlv 128 (bytes [0,1]),tlv 128 (bytes [255,255]),
      tlv 128 (bytes [0,128,0,0,0,0,0,0,0])] do
    check (!(parse (extension 36 (tlv 48 input))).isOk) "invalid int64 constraint accepted"
  let inhibited ← get (parse (extension 54 (tlv 2 (bytes [255]) ++ bytes [255])))
  check (inhibited.inhibitAny == some (-1)) "negative inhibitAny decode/trailing semantics"
  let distinct ← get (parse (extension 32 (tlv 48 (cp one ++ cp two))))
  check (distinct.policies == #[one,two]) "policy order"

private def certificateParserCases : IO Unit := do
  let one := bytes [42,3]
  let parsePolicy := fun oid body => parseExtension {} oid body (critical := true)
  for (oid, value) in [
      (OID.certificatePolicies, tlv 48 .empty),
      (OID.certificatePolicies, tlv 48 (cp one) ++ bytes [0]),
      (OID.certificatePolicies, tlv 48 (cp one (bytes [255]))),
      (OID.policyMappings, tlv 48 (tlv 48 (tlv 6 one ++ tlv 6 .empty))),
      (OID.policyConstraints, tlv 48 .empty),
      (OID.policyConstraints, tlv 48 (tlv 128 (bytes [255]))),
      (OID.policyConstraints, tlv 48 (tlv 129 (bytes [1]) ++ tlv 128 (bytes [0]))),
      (OID.inhibitAnyPolicy, tlv 2 (bytes [255]))] do
    check (!(parsePolicy oid value).isOk) s!"accepted invalid certificate policy field {oid}"
  let qualified := fun id body =>
    tlv 48 (cp one (tlv 48 (tlv 48 (tlv 6 (bytes [43,6,1,5,5,7,2,id]) ++ body))))
  let uri := tlv 22 "https://policy.example.test".toUTF8
  let notice := tlv 48 (tlv 12 "notice".toUTF8)
  for value in [qualified 1 uri, qualified 2 notice] do
    let parsed ← get (parsePolicy OID.certificatePolicies value)
    check (parsed.policies == #[one]) "supported policy qualifier"
  check (!(parsePolicy OID.certificatePolicies (qualified 3 uri)).isOk) "unknown critical policy qualifier"
  check (parseExtension {} OID.certificatePolicies (qualified 3 uri)).isOk "optional policy qualifier"

private def certificate (policies : Array Policy) (explicit : Option Int := none)
    (mapping : Option Int := none) (any : Option Int := none)
    (mappings : Array (Policy × Policy) := #[]) (selfIssued : Bool := false) : CertificateData :=
  ⟨⟨policies,mappings,explicit,mapping,any⟩,selfIssued⟩

private def syntheticCases : IO Unit := do
  let p := bytes [42,3]
  let q := bytes [42,4]
  let root := certificate #[]
  let leaf := certificate #[p]
  check (valid #[root] {requireExplicit := true,policies := #[p]}) "anchor-only policy check"
  check (valid #[certificate #[],root]) "absent policies without explicit constraint"
  check (!valid #[certificate #[] (some 0),root]) "leaf explicit policy without policies"
  check (!valid #[certificate #[],certificate #[p] (some 0),root]) "intermediate explicit requirement"
  check (valid #[leaf,certificate #[p] (some 0),root]) "explicit matching policy"
  check (!valid #[certificate #[q],certificate #[p] (some 0),root]) "disjoint explicit policy"
  let disjoint := #[leaf,certificate #[q],root]
  check (evaluate disjoint {requireExplicit := true}).isNone "disjoint policies must fail during evaluation"
  let some state := evaluate disjoint | throw (IO.userError "optional policies failed evaluation")
  check state.graph.isNone "disjoint policies must exhaust the graph"
  let mapped := certificate #[q] (mappings := #[(q,p)])
  let grouped := certificate #[anyPolicy] (mappings := #[(q,p),(p,q),(q,q)])
  let some groupedState := step (initial 2 {}) grouped false
    | throw (IO.userError "interleaved policy mappings failed")
  let some graph := groupedState.graph | throw (IO.userError "missing policy mapping graph")
  let nodes := graph.nodes.filter (fun node => node.policy != anyPolicy)
  check (nodes.map (fun node => (node.policy,node.expected)) == #[(q,#[p,q]),(p,#[q])])
    "issuer and subject order for interleaved policy mappings"
  check (step (initial 2 {requireExplicit := true, inhibitMapping := true}) mapped false).isNone
    "removing the last policy by mapping inhibition must fail the current step"
  check (valid #[leaf,certificate #[q] (some 0) none none #[(q,p)],root]) "policy mapping"
  check (!valid #[leaf,certificate #[q] (some 0) none none #[(q,p)],
      certificate #[anyPolicy] none (some 0),root]) "inhibited mapping"
  for pair in [(anyPolicy,p),(p,anyPolicy)] do
    let invalid := certificate #[p] (mappings := #[pair])
    check (!valid #[leaf,invalid,root]) "invalid anyPolicy mapping"
    check (!valid #[leaf,invalid,root] {inhibitMapping := true}) "invalid mapping when inhibited"
    check (!valid #[leaf,invalid,certificate #[],root]) "invalid mapping after loss of the policy graph"
    check (valid #[invalid,root]) "leaf does not prepare mappings for a subsequent certificate"
  check (!valid #[certificate #[anyPolicy] (some 0),certificate #[p] none none (some 0),root])
    "inhibit any at final leaf"
  check (valid #[leaf,certificate #[anyPolicy] none none none #[] true,
      certificate #[p] (some 0) none (some 0),root]) "self-issued intermediate Any exception"
  check (valid #[certificate #[],certificate #[p] (some 2),root]) "explicit skip counter remains positive"
  check (!valid #[certificate #[],certificate #[p] (some 1),root]) "explicit skip counter exhausted"
  check (valid #[certificate #[],certificate #[p] (some (-1)),root]) "negative explicit counter ignored"

private def sourceCases (directory : System.FilePath) : IO Unit := do
  let readCert (name : String) : IO ByteArray := do
    let certs ← get (PEM.decodeCertificates (← IO.FS.readFile (directory / s!"policy_{name}.pem")))
    check (certs.size == 1) s!"expected one certificate in {name}"
    return certs[0]!
  for name in ["intermediate_duplicate","intermediate_require_duplicate","leaf_duplicate",
      "intermediate_invalid","leaf_invalid"] do
    let .error message := Certificate.decodePeer (← readCert name)
      | throw (IO.userError s!"accepted invalid policy fixture {name}")
    check (message == "x509: invalid certificate policies") s!"unexpected error for {name}: {message}"
  let names := #["root","root_cross_inhibit_mapping","root2","intermediate","intermediate_any",
    "intermediate_mapped","intermediate_mapped_any","intermediate_mapped_oid3","intermediate_require",
    "intermediate_require1","intermediate_require2","intermediate_require_no_policies","leaf","leaf_any",
    "leaf_none","leaf_oid1","leaf_oid2","leaf_oid3","leaf_oid4","leaf_oid5","leaf_require","leaf_require1"]
  let mut loaded : Array (String × CertificateData) := #[]
  for name in names do
    let decoded ← get (Certificate.decodePeer (← readCert name))
    loaded := loaded.push (name,← get (Tls.PeerTrust.Policy.decode decoded))
  let lookup := fun name => ((loaded.find? (fun pair => pair.1 == name)).map (·.2)).getD default
  let oid := fun number => bytes [42,134,72,134,247,18,4,1,132,183,9,2,number]
  let root := lookup "root"
  let inter := lookup "intermediate"
  let leaf := lookup "leaf"
  let explicit : Options := {requireExplicit := true}
  let test := fun chain options expected label =>
    check (valid chain options == expected) ("Go policy vector: " ++ label)
  test #[leaf,inter,root] explicit true "baseline"
  for selected in [#[1],#[2],#[1,2],#[1,3]] do
    test #[leaf,inter,root] {explicit with policies := selected.map oid} true "accepted user policy"
  test #[leaf,inter,root] {explicit with policies := #[oid 3]} false "disjoint user policy"
  for selected in [1,3] do
    test #[leaf,inter,root] {policies := #[oid selected]} true "no explicit requirement"
    test #[leaf,lookup "intermediate_require",root] {policies := #[oid selected]} (selected == 1)
      "CA explicit requirement"
    test #[lookup "leaf_require",inter,root] {policies := #[oid selected]} (selected == 1)
      "leaf explicit requirement"
  test #[lookup "leaf_none",lookup "intermediate_require",root] explicit false "required absent leaf policies"
  test #[lookup "leaf_require",inter,root] {} true "leaf explicit with Any default"
  for (leafName,interName,expected) in [
      ("leaf","intermediate_require1",false),("leaf","intermediate_require2",true),
      ("leaf_require1","intermediate",true),("leaf_require1","intermediate_require1",false),
      ("leaf_require","intermediate_require2",false)] do
    test #[lookup leafName,lookup interName,root] {policies := #[oid 3]} expected "explicit skip counter"
  test #[leaf,lookup "intermediate_require_no_policies",root] {policies := #[oid 1]} false "required empty graph"
  for (leafName,interName) in [("leaf_any","intermediate"),("leaf","intermediate_any")] do
    for selected in [1,3] do
      test #[lookup leafName,lookup interName,root] {explicit with policies := #[oid selected]} (selected == 1)
        "one Any intersection"
  for selected in [1,3] do
    test #[lookup "leaf_any",lookup "intermediate_any",root] {explicit with policies := #[oid selected]}
      true "both Any"
  test #[root] {explicit with policies := #[oid 1]} true "single trust anchor"
  test #[lookup "leaf_oid1",lookup "intermediate_mapped_oid3",root] {explicit with policies := #[oid 3]}
    true "mapped accepted OID"
  test #[lookup "leaf_oid4",lookup "intermediate_mapped_oid3",root] {explicit with policies := #[oid 4]}
    false "mapping cannot introduce absent issuer"
  test #[lookup "leaf_oid1",lookup "intermediate_mapped_oid3",root]
    {explicit with policies := #[oid 3],inhibitMapping := true} false "caller inhibits mapping"
  test #[lookup "leaf_oid1",lookup "intermediate_mapped_oid3",lookup "root_cross_inhibit_mapping",lookup "root2"]
    {explicit with policies := #[oid 3]} false "CA inhibits mapping"
  -- The leaf matches only issuer 3's expected policies. Its anyPolicy sibling
  -- and the unused mapped issuers must be pruned, leaving a path to the root.
  let some state := evaluate #[lookup "leaf_oid1",lookup "intermediate_mapped_any",root] explicit
    | throw (IO.userError "anyPolicy mapping failed")
  let some graph := state.graph | throw (IO.userError "lost the mapped graph")
  let active := graph.nodes.filter (·.active)
  check (active.map (·.policy) == #[anyPolicy,oid 3,oid 1]) "pruning left unused siblings in the policy graph"
  for node in active do
    if node.depth > 0 then
      check (node.parents.size == 1 && graph.nodes[node.parents[0]!]!.depth + 1 == node.depth)
        "mapped policy must descend from the previous depth"
  for any in [false,true] do
    let inter := lookup (if any then "intermediate_mapped_any" else "intermediate_mapped")
    for leafName in ["leaf","leaf_oid1","leaf_oid2"] do
      test #[lookup leafName,inter,root] {explicit with policies := #[oid 3]} true "one-to-many mapping"
    test #[lookup "leaf_oid3",inter,root] {explicit with policies := #[oid 3]} any "mapped Any fallback"
    test #[lookup "leaf_oid1",inter,root] {explicit with policies := #[oid 1]} (!any) "exact parents precede Any"
    for leafName in ["leaf_oid4","leaf_oid5"] do
      for selected in [#[4],#[5],#[4,5]] do
        test #[lookup leafName,inter,root] {explicit with policies := selected.map oid} true "many-to-many mapping"
  IO.println "Pinned Go policy graph certificate vectors passed"

def main (arguments : List String) : IO Unit := do
  policyEntryBounds
  parserCases
  certificateParserCases
  syntheticCases
  if let some fixture := arguments.head? then sourceCases ((System.FilePath.mk fixture).parent.getD ".")
  IO.println "Receiving policy DER framing, counters, mappings and graph transitions passed"
