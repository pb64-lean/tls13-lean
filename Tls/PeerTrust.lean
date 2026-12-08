module

public import Tls.PeerTrust.Signature
public import Tls.PeerTrust.Names
public import Tls.PeerTrust.Policy

set_option backward.do.legacy true
public section
/- Receiving verification behavior adapted from Go 1.24.8 crypto/x509.
Copyright The Go Authors; BSD-3-Clause. See GO-LICENSE. -/
namespace Tls.PeerTrust
open TLS13.X509

private def pad (value width : Nat) : String :=
  let text := toString value
  String.ofList (List.replicate (width-text.length) '0') ++ text

/-- UTC RFC3339 seconds used in Go verification errors. Comparison retains
nanoseconds; only the human-facing timestamp omits fractional seconds. -/
def formatTime (nanos : Int) : String := Id.run do
  let seconds := nanos / 1000000000
  let days := seconds / 86400
  let rest := (seconds % 86400).toNat
  let z := days + 719468
  let era := z / 146097
  let dayOfEra := z - era*146097
  let yearOfEra := (dayOfEra - dayOfEra/1460 + dayOfEra/36524 - dayOfEra/146096)/365
  let year := yearOfEra + era*400
  let dayOfYear := dayOfEra - (365*yearOfEra + yearOfEra/4 - yearOfEra/100)
  let mp := (5*dayOfYear + 2)/153
  let day := dayOfYear - (153*mp+2)/5 + 1
  let month := mp + if mp < 10 then 3 else -9
  let year := year + if month ≤ 2 then 1 else 0
  let yearText := if year < 0 then "-" ++ pad year.natAbs 4 else pad year.toNat 4
  return s!"{yearText}-{pad month.toNat 2}-{pad day.toNat 2}T{pad (rest/3600) 2}:{pad (rest/60%60) 2}:{pad (rest%60) 2}Z"


private def formatStamp (stamp : Timestamp) : String :=
  let base := formatTime ((stamp.unixSeconds+stamp.offsetSeconds)*1000000000)
  if stamp.offsetSeconds == 0 then base else
    let offset := stamp.offsetSeconds.natAbs
    (base.dropEnd 1).toString ++ (if stamp.offsetSeconds < 0 then "-" else "+") ++
      pad (offset/3600) 2 ++ ":" ++ pad (offset/60%60) 2

def checkValidity (certificate : Certificate) (nowNanos : Int) : Except String Unit := do
  if certificate.tbsCertificate.extensions.unhandled.any (·.critical) then
    throw "x509: unhandled critical extension"
  let validity := certificate.tbsCertificate.validity
  if nowNanos < validity.notBefore.unixSeconds*1000000000 then
    throw ("x509: certificate has expired or is not yet valid: current time " ++
      formatTime nowNanos ++ " is before " ++ formatStamp validity.notBefore)
  if nowNanos > validity.notAfter.unixSeconds*1000000000 then
    throw ("x509: certificate has expired or is not yet valid: current time " ++
      formatTime nowNanos ++ " is after " ++ formatStamp validity.notAfter)

/-- Empty and absent EKU are unrestricted in normal verification. Explicit Any
or clientAuth works on every path member. Skip-verification application policy
is intentionally separate and may require an explicit leaf EKU. -/
def permitsClientAuth (certificate : Certificate) : Bool :=
  match certificate.tbsCertificate.extensions.extendedKeyUsage with
  | none => true
  | some usage => usage.value.isEmpty || usage.value.contains OID.anyExtendedKeyUsage ||
      usage.value.contains OID.clientAuth

private def usageNonzero (usage : KeyUsage) : Bool :=
  usage.digitalSignature || usage.contentCommitment || usage.keyEncipherment || usage.dataEncipherment ||
    usage.keyAgreement || usage.keyCertSign || usage.cRLSign || usage.encipherOnly || usage.decipherOnly

/-- CheckSignatureFrom's CA authority precedes signature verification. Leaf
KeyUsage is never subjected to the TLS-specific digitalSignature rule. -/
def checkIssuer (child issuer : Certificate) (allowWeakRSA : Bool := false) : Except String Unit := do
  let constraints := issuer.tbsCertificate.extensions.basicConstraints
  if (issuer.tbsCertificate.version == .v3 && constraints.isNone) ||
      constraints.any (fun c => !c.value.ca) then
    throw "x509: invalid signature: parent certificate cannot sign this kind of certificate"
  if issuer.tbsCertificate.extensions.keyUsage.any
      (fun usage => usageNonzero usage.value && !usage.value.keyCertSign) then
    throw "x509: invalid signature: parent certificate cannot sign this kind of certificate"
  Signature.verify child issuer allowWeakRSA

private def checkCandidate (candidate : Certificate) (isRoot : Bool)
    (path : Array Certificate) (nowNanos : Int) : Except String Unit := do
  checkValidity candidate nowNanos
  let some child := path.back? | throw "x509: internal error: empty chain when appending CA cert"
  unless child.tbsCertificate.issuer.encoded == candidate.tbsCertificate.subject.encoded do
    throw "x509: issuer name does not match subject from issuing certificate"
  Names.check candidate path
  if !isRoot && !candidate.tbsCertificate.extensions.basicConstraints.any (·.value.ca) then
    throw "x509: certificate is not authorized to sign other certificates"
  match candidate.tbsCertificate.extensions.basicConstraints with
  | some constraints =>
    match constraints.value.pathLenConstraint with
    | some limit => if path.size - 1 > limit then
        throw "x509: too many intermediates for path length constraint"
    | none => pure ()
  | none => pure ()

private def extension? (certificate : Certificate) (oid : OID) : Option RawExtension :=
  (certificate.tbsCertificate.extensions.peerRaw ++ certificate.tbsCertificate.extensions.unhandled).find?
    (fun extension => extension.oid == oid)

private def keyID (certificate : Certificate) (authority : Bool) : ByteArray :=
  let oid := if authority then OID.authorityKeyIdentifier else OID.subjectKeyIdentifier
  match extension? certificate oid with
  | none => .empty
  | some extension =>
    match ({bytes := extension.valueDER} : DER.Reader).readTLV with
    | .error _ => .empty
    | .ok (value, _) =>
      if !authority then value.contents else
      match value.reader.readTLV with
      | .ok (field, _) => if field.tag == {tagClass := .contextSpecific, constructed := false, number := 0}
          then field.contents else .empty
      | .error _ => .empty

private def potentialParents (child : Certificate) (pool : Array Certificate) : Array Certificate := Id.run do
  let mut same := #[]
  let mut one := #[]
  let mut different := #[]
  let mut seen : Array ByteArray := #[]
  let authority := keyID child true
  for candidate in pool do
    if seen.contains candidate.encoded then continue
    seen := seen.push candidate.encoded
    if candidate.tbsCertificate.subject.encoded != child.tbsCertificate.issuer.encoded then continue
    let subject := keyID candidate false
    if subject == authority then same := same.push candidate
    else if subject.isEmpty || authority.isEmpty then one := one.push candidate
    else different := different.push candidate
  return same ++ one ++ different

private def sanValue (certificate : Certificate) : Option ByteArray :=
  match certificate.tbsCertificate.extensions.subjectAltName with
  | none => none
  | some san => if san.value.rawValue.isEmpty then some san.encoded else some san.value.rawValue

/-- Cross-signature loop identity is subject DER, public-key DER and SAN value,
not full certificate identity. -/
def alreadyInChain (candidate : Certificate) (path : Array Certificate) : Bool := Id.run do
  for certificate in path do
    if candidate.tbsCertificate.subject.encoded == certificate.tbsCertificate.subject.encoded &&
        candidate.tbsCertificate.subjectPublicKeyInfo.encoded == certificate.tbsCertificate.subjectPublicKeyInfo.encoded then
      match sanValue candidate, sanValue certificate with
      | none, none => return true
      | some left, some right => if left == right then return true
      | _, _ => return false
  return false

private def authorityName (certificate : Certificate) : ByteArray := Id.run do
  let mut commonName := ByteArray.empty
  let mut organization : Option ByteArray := none
  for rdn in certificate.tbsCertificate.subject.rdns do
    for attr in rdn.attributes do
      if attr.oid == OID.commonName then commonName := attr.peerTextBytes
      if attr.oid == {arcs := #[2,5,4,10]} && organization.isNone then
        organization := some attr.peerTextBytes
  if !commonName.isEmpty then return commonName
  if let some value := organization then return value
  return s!"serial:{certificate.tbsCertificate.serialNumber}".toUTF8

private def unknownAuthority (hint : Option (Certificate × String)) : String :=
  "x509: certificate signed by unknown authority" ++ match hint with
    | none => ""
    | some (candidate, reason) =>
      s!" (possibly because of {PeerNames.quote reason} while trying to verify candidate authority certificate {PeerNames.quoteBytes (authorityName candidate)})"

structure SearchResult where
  chains : Array (Array Certificate) := #[]
  remaining : Nat
  error : Option String := none
  deriving Inhabited

mutual
private def buildChains (current : Certificate) (path intermediates roots : Array Certificate)
    (nowNanos : Int) (remaining : Nat) (allowWeakRSA : Bool) : SearchResult :=
  let candidates := (potentialParents current roots).map (fun c => (true,c)) ++
    (potentialParents current intermediates).map (fun c => (false,c))
  tryCandidates current path intermediates roots nowNanos remaining candidates.toList #[] none none allowWeakRSA
termination_by (remaining, 1, 0)

private def tryCandidates (current : Certificate) (path intermediates roots : Array Certificate)
    (nowNanos : Int) (remaining : Nat) (candidates : List (Bool × Certificate))
    (chains : Array (Array Certificate)) (hint : Option (Certificate × String))
    (lastError : Option String) (allowWeakRSA : Bool) : SearchResult :=
  match candidates with
  | [] => {chains, remaining, error := if chains.isEmpty then some (lastError.getD (unknownAuthority hint)) else none}
  | (isRoot,candidate) :: rest =>
    if ((candidate.tbsCertificate.subjectPublicKeyInfo.key matches .unsupported) &&
        candidate.tbsCertificate.subjectPublicKeyInfo.algorithm.oid != {arcs := #[1,2,840,10040,4,1]}) || alreadyInChain candidate path then
      tryCandidates current path intermediates roots nowNanos remaining rest chains hint lastError allowWeakRSA
    else match remaining with
    | 0 => tryCandidates current path intermediates roots nowNanos 0 rest chains hint
        (some "x509: signature check attempts limit reached while verifying certificate chain") allowWeakRSA
    | n+1 =>
      match checkIssuer current candidate allowWeakRSA with
      | .error reason =>
        tryCandidates current path intermediates roots nowNanos n rest chains
          (hint.or (some (candidate,reason))) lastError allowWeakRSA
      | .ok () =>
        match checkCandidate candidate isRoot path nowNanos with
        | .error reason =>
          tryCandidates current path intermediates roots nowNanos n rest chains
            (hint.or (some (candidate,reason))) (some reason) allowWeakRSA
        | .ok () =>
          if isRoot then
            tryCandidates current path intermediates roots nowNanos n rest (chains.push (path.push candidate)) hint none allowWeakRSA
          else
            let branch := buildChains candidate (path.push candidate) intermediates roots nowNanos n allowWeakRSA
            tryCandidates current path intermediates roots nowNanos (min branch.remaining n) rest
              (chains ++ branch.chains) hint branch.error allowWeakRSA
termination_by (remaining, 0, candidates.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp only [List.length_cons]; omega)
end

/-- The exact candidate corpus is exposed so audit statements can connect the
public API to bounded production search, rather than an unused path model. -/
def candidates (leaf : Certificate) (intermediates roots : Array Certificate)
    (nowNanos : Int) (allowWeakRSA : Bool := false) : Except String (Array (Array Certificate)) := do
  if leaf.encoded.isEmpty || intermediates.any (·.encoded.isEmpty) then
    throw "x509: missing ASN.1 contents; use ParseCertificate"
  checkValidity leaf nowNanos
  if roots.any (fun root => root.encoded == leaf.encoded) then return #[#[leaf]]
  let result := buildChains leaf #[leaf] intermediates roots nowNanos 100 allowWeakRSA
  match result.error with
  | some reason => throw reason
  | none => return result.chains

/-- The pinned default policy graph is applied to all candidate paths. -/
def policiesValid (chain : Array Certificate) : Except String Bool := Policy.valid chain

/-- Apply every candidate policy check before selecting clientAuth. -/
def filterPolicies (paths : Array (Array Certificate)) : Except String (Array (Array Certificate)) := do
  let mut result := #[]
  for path in paths do
    if ← policiesValid path then result := result.push path
  return result

/-- Fixed clientAuth application verifier used by certificate STS. All paths
are built before policy/EKU filtering; a rejected early path cannot hide a
later acceptable path. The result is the first acceptable leaf-to-root path. -/
def verify (leaf : Certificate) (intermediates roots : Array Certificate)
    (nowNanos : Int) (allowWeakRSA : Bool := false) : Except String (Array Certificate) := do
  let paths ← candidates leaf intermediates roots nowNanos allowWeakRSA
  let policyValid ← filterPolicies paths
  if policyValid.isEmpty then
    throw "x509: no valid chains built: all candidate chains have invalid policies"
  else
    match policyValid.find? (fun path => path.all permitsClientAuth) with
    | some accepted => return accepted
    | none =>
      if paths.size == policyValid.size then throw "x509: certificate specifies an incompatible key usage"
      else throw s!"x509: no valid chains built: {policyValid.size} chains with incompatible key usage, {paths.size-policyValid.size} chains with invalid policies"

private theorem bind_ok_ex {ε α β : Type} {x : Except ε α}
    {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Acceptance checks exact nanosecond bounds and every unhandled critical
extension on the executable certificate, without a separate time model. -/
theorem checkValidity_bounds {certificate : Certificate} {nowNanos : Int}
    (accepted : checkValidity certificate nowNanos = .ok ()) :
    certificate.tbsCertificate.extensions.unhandled.any (·.critical) = false ∧
      certificate.tbsCertificate.validity.notBefore.unixSeconds*1000000000 ≤ nowNanos ∧
      nowNanos ≤ certificate.tbsCertificate.validity.notAfter.unixSeconds*1000000000 := by
  by_cases critical : certificate.tbsCertificate.extensions.unhandled.any (·.critical) = true
  · simp [checkValidity, critical] at accepted
    cases accepted
  · by_cases before : nowNanos < certificate.tbsCertificate.validity.notBefore.unixSeconds*1000000000
    · simp [checkValidity, critical, before] at accepted
      cases accepted
    · by_cases after : nowNanos > certificate.tbsCertificate.validity.notAfter.unixSeconds*1000000000
      · simp [checkValidity, critical, before, after] at accepted
      · exact ⟨Bool.eq_false_iff.mpr critical, by omega, by omega⟩

/-- The actual parent link cannot be accepted without verifying its child's
signature over the retained TBSCertificate through the receiving verifier. -/
theorem checkIssuer_signature {child issuer : Certificate} {allowWeakRSA : Bool}
    (accepted : checkIssuer child issuer allowWeakRSA = .ok ()) : Signature.verify child issuer allowWeakRSA = .ok () := by
  by_cases authority : ((issuer.tbsCertificate.version == .v3 &&
      issuer.tbsCertificate.extensions.basicConstraints.isNone) ||
      issuer.tbsCertificate.extensions.basicConstraints.any (fun c => !c.value.ca)) = true
  · simp [checkIssuer, authority] at accepted
    cases accepted
  · by_cases usage : issuer.tbsCertificate.extensions.keyUsage.any
      (fun usage => usageNonzero usage.value && !usage.value.keyCertSign) = true
    · simp [checkIssuer, authority, usage] at accepted
      cases accepted
    · simpa [checkIssuer, authority, usage] using accepted

/-- Empty EKU is unrestricted only in normal chain verification. -/
theorem permitsClientAuth_empty {certificate : Certificate} {usage : ParsedExtension (Array OID)}
    (present : certificate.tbsCertificate.extensions.extendedKeyUsage = some usage)
    (empty : usage.value = #[]) : permitsClientAuth certificate = true := by
  simp [permitsClientAuth, present, empty]

/-- Successful production verification yields a candidate actually obtained
from bounded path search and a selected path authorizing clientAuth at every
member. Policy validation is performed before this final selection. -/
theorem verify_clientAuth {leaf : Certificate} {intermediates roots : Array Certificate}
    {nowNanos : Int} {allowWeakRSA : Bool} {path : Array Certificate}
    (accepted : verify leaf intermediates roots nowNanos allowWeakRSA = .ok path) :
    ∃ paths, candidates leaf intermediates roots nowNanos allowWeakRSA = .ok paths ∧
      path.all permitsClientAuth = true := by
  unfold verify at accepted
  obtain ⟨paths, generated, accepted⟩ := bind_ok_ex accepted
  obtain ⟨filtered, _, accepted⟩ := bind_ok_ex accepted
  by_cases empty : filtered.isEmpty = true
  · simp [empty] at accepted
  · simp only [empty] at accepted
    cases found : filtered.find? (fun path => path.all permitsClientAuth) with
    | none =>
      simp only [found] at accepted
      by_cases sizes : (paths.size == filtered.size) = true
      · simp [sizes] at accepted
      · simp [sizes] at accepted
    | some selected =>
      simp only [found, pure, Except.pure] at accepted
      have equal : selected = path := Except.ok.inj accepted
      subst selected
      exact ⟨paths, generated, Array.find?_some (p := fun (entry : Array Certificate) => entry.all permitsClientAuth) found⟩

private def policyStep (path : Array Certificate) (result : Array (Array Certificate)) :
    Except String (ForInStep (Array (Array Certificate))) := do
  if ← policiesValid path then return .yield (result.push path)
  else return .yield result

private theorem filterPolicies_loop (paths : Array (Array Certificate)) :
    filterPolicies paths = forIn paths #[] policyStep := by
  simp only [filterPolicies, bind_pure]
  congr 1

private theorem policyLoop_exact (paths : List (Array Certificate))
    (initial result : Array (Array Certificate))
    (accepted : forIn paths initial policyStep = .ok result) :
    result.toList = initial.toList ++ paths.filter (fun path => (policiesValid path).toOption == some true) := by
  induction paths generalizing initial with
  | nil =>
    simp only [List.forIn_nil,pure,Except.pure] at accepted
    cases accepted
    simp
  | cons first rest ih =>
    cases checked : policiesValid first with
    | error failure => simp [List.forIn_cons,policyStep,checked,bind,Except.bind] at accepted
    | ok allowed =>
      cases allowed with
      | false =>
        have next : forIn rest initial policyStep = .ok result := by
          simpa [List.forIn_cons,policyStep,checked,bind,Except.bind,pure,Except.pure] using accepted
        simpa [List.filter_cons,checked,Except.toOption] using ih initial next
      | true =>
        have next : forIn rest (initial.push first) policyStep = .ok result := by
          simpa [List.forIn_cons,policyStep,checked,bind,Except.bind,pure,Except.pure] using accepted
        simpa [List.filter_cons,checked,Except.toOption,List.append_assoc] using ih (initial.push first) next

/-- The production filter preserves candidate order, including duplicates. -/
theorem filterPolicies_exact {paths filtered : Array (Array Certificate)}
    (accepted : filterPolicies paths = .ok filtered) :
    filtered = paths.filter (fun path => (policiesValid path).toOption == some true) := by
  rw [filterPolicies_loop, ← Array.forIn_toList] at accepted
  apply Array.toList_inj.mp
  simpa using policyLoop_exact paths.toList #[] filtered accepted

/-- Every retained path comes from the actual candidate array and passed policy validation. -/
theorem filterPolicies_members {paths filtered : Array (Array Certificate)}
    (accepted : filterPolicies paths = .ok filtered) (path : Array Certificate) :
    path ∈ filtered ↔ path ∈ paths ∧ policiesValid path = .ok true := by
  rw [filterPolicies_exact accepted]
  cases checked : policiesValid path with
  | error failure => simp [Array.mem_filter,checked,Except.toOption]
  | ok allowed => cases allowed <;> simp [Array.mem_filter,checked,Except.toOption]

private theorem policyLoop_checked (paths : List (Array Certificate))
    (initial result : Array (Array Certificate))
    (accepted : forIn paths initial policyStep = .ok result) :
    ∀ path ∈ paths, ∃ allowed, policiesValid path = .ok allowed := by
  induction paths generalizing initial with
  | nil => simp
  | cons first rest ih =>
    cases checked : policiesValid first with
    | error failure => simp [List.forIn_cons,policyStep,checked,bind,Except.bind] at accepted
    | ok allowed =>
      have next : forIn rest (if allowed then initial.push first else initial) policyStep = .ok result := by
        cases allowed <;> simpa [List.forIn_cons,policyStep,checked,bind,Except.bind,pure,Except.pure] using accepted
      intro path member
      rcases List.mem_cons.mp member with same | tail
      · subst path
        exact ⟨allowed,checked⟩
      · exact ih _ next path tail

/-- Success completes policy evaluation on every candidate, even after an earlier
path could satisfy clientAuth. No later policy error is hidden by selection. -/
theorem filterPolicies_checked {paths filtered : Array (Array Certificate)}
    (accepted : filterPolicies paths = .ok filtered) :
    ∀ path ∈ paths, ∃ allowed, policiesValid path = .ok allowed := by
  rw [filterPolicies_loop, ← Array.forIn_toList] at accepted
  simpa using policyLoop_checked paths.toList #[] filtered accepted

/-- The selected path is the first actual candidate passing policy and clientAuth.
All candidate policies were evaluated before the final EKU selection. This does
not substitute a model-path invariant for the separate bounded search proof. -/
theorem verify_selected {leaf : Certificate} {intermediates roots : Array Certificate}
    {nowNanos : Int} {allowWeakRSA : Bool} {path : Array Certificate}
    (accepted : verify leaf intermediates roots nowNanos allowWeakRSA = .ok path) :
    ∃ paths, candidates leaf intermediates roots nowNanos allowWeakRSA = .ok paths ∧
      path ∈ paths ∧ policiesValid path = .ok true ∧ path.all permitsClientAuth = true ∧
      paths.find? (fun candidate => (policiesValid candidate).toOption == some true &&
        candidate.all permitsClientAuth) = some path ∧
      (∀ candidate ∈ paths, ∃ allowed, policiesValid candidate = .ok allowed) := by
  unfold verify at accepted
  obtain ⟨paths, generated, accepted⟩ := bind_ok_ex accepted
  obtain ⟨filtered, checked, accepted⟩ := bind_ok_ex accepted
  by_cases empty : filtered.isEmpty = true
  · simp [empty] at accepted
  · simp only [empty] at accepted
    cases found : filtered.find? (fun candidate => candidate.all permitsClientAuth) with
    | none =>
      simp only [found] at accepted
      by_cases sizes : (paths.size == filtered.size) = true
      · simp [sizes] at accepted
      · simp [sizes] at accepted
    | some selected =>
      simp only [found,pure,Except.pure] at accepted
      have equal : selected = path := Except.ok.inj accepted
      subst selected
      obtain ⟨member,valid⟩ := (filterPolicies_members checked path).mp (Array.mem_of_find?_eq_some found)
      have first := found
      rw [filterPolicies_exact checked,Array.find?_filter] at first
      exact ⟨paths,generated,member,valid,
        Array.find?_some (p := fun (candidate : Array Certificate) => candidate.all permitsClientAuth) found,
        first,filterPolicies_checked checked⟩


end Tls.PeerTrust
