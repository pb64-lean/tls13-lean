module

public import TLS13.X509.Chain
import all TLS13.X509.Chain
import all TLS13.X509.PeerNames
import Std.Tactic

set_option backward.do.legacy true

public section

namespace TLS13.X509.Chain

/-- Inclusive certificate lifetime and support for every critical extension. -/
def CertificateValid (now : Int) (certificate : Certificate) : Prop :=
  certificate.tbsCertificate.validity.notBefore.unixSeconds ≤ now ∧
  now ≤ certificate.tbsCertificate.validity.notAfter.unixSeconds ∧
  ∀ extension ∈ certificate.tbsCertificate.extensions.unhandled,
    extension.critical = false

/-- Number of non-self-issued intermediate CAs below the next issuer. -/
noncomputable def intermediateCACount (path : Array Certificate) : Nat :=
  intermediateCAsBelow path

/-- Signature authority and path-length constraints of one selected issuer. -/
def IssuerValid (path : Array Certificate) (issuer child : Certificate) : Prop :=
  Signature.verifyX509 child.signatureAlgorithm
    issuer.tbsCertificate.subjectPublicKeyInfo
    child.tbsCertificate.encoded child.signature = true ∧
  ∃ constraints,
    issuer.tbsCertificate.extensions.basicConstraints = some constraints ∧
    constraints.value.ca = true ∧
    (∀ usage, issuer.tbsCertificate.extensions.keyUsage = some usage →
      usage.value.keyCertSign = true) ∧
    (∀ limit, constraints.value.pathLenConstraint = some limit →
      intermediateCACount path ≤ limit)

/-- Each certificate's role and its name restrictions on the prefix below it. -/
def CandidateValid (now : Int) (purpose : Purpose) (preceding : Array Certificate)
    (current : Certificate) : Prop :=
  CertificateValid now current ∧ permitsPurpose current purpose = true ∧
    NameConstraints.check current preceding = .ok ()

/-- Both distinguished names on a link prepare successfully to the same key. -/
def NormalizedLink (issuer child : Certificate) : Prop :=
  ∃ key, issuer.tbsCertificate.subject.comparisonKey = some key ∧
    child.tbsCertificate.issuer.comparisonKey = some key

/-- A selected leaf-to-anchor path, with checks at every certificate and link. -/
inductive PathFrom (now : Int) (presented : Array Certificate)
    (trustStore : TrustStore) (purpose : Purpose) :
    Array Certificate → Certificate → Certificate → Array Certificate → Prop
  | anchor {preceding current anchor} :
      CandidateValid now purpose preceding current →
      (∀ previous ∈ preceding, previous.encoded ≠ current.encoded) →
      anchor ∈ trustStore.anchors → anchor.encoded = current.encoded →
      PeerPolicies.valid ((preceding.push current).map policyInput) = true →
      PathFrom now presented trustStore purpose preceding current anchor
        (preceding.push current)
  | issuer {preceding current issuer anchor selected} :
      CandidateValid now purpose preceding current →
      (∀ previous ∈ preceding, previous.encoded ≠ current.encoded) →
      (issuer ∈ presented ∨ issuer ∈ trustStore.anchors) →
      NormalizedLink issuer current →
      IssuerValid (preceding.push current) issuer current →
      PathFrom now presented trustStore purpose (preceding.push current) issuer anchor selected →
      PathFrom now presented trustStore purpose preceding current anchor selected

/-- Validation evidence for the exact selected path and endpoint policy. -/
structure ValidationEvidence (now : Int) (leaf : Certificate)
    (presented : Array Certificate) (trustStore : TrustStore)
    (maximumDepth : Nat) (purpose : Purpose) (requireExplicitLeafPurpose : Bool)
    (verified : VerifiedChain) : Prop where
  leaf_eq : verified.leaf = leaf
  path : PathFrom now presented trustStore purpose #[] leaf verified.anchor verified.path
  depth : verified.path.size ≤ maximumDepth
  leaf_version : leaf.tbsCertificate.version = .v3
  presented_version : ∀ certificate ∈ presented, certificate.tbsCertificate.version = .v3
  leaf_keyUsage : leafKeyUsagePermitsDigitalSignature leaf = true
  leaf_purpose : permitsPurpose leaf purpose requireExplicitLeafPurpose = true
  path_purpose : ∀ certificate ∈ verified.path, permitsPurpose certificate purpose = true

private theorem except_bind_success {ε α β : Type} {action : Except ε α}
    {next : α → Except ε β} {returned : β}
    (success : (action >>= next) = .ok returned) :
    ∃ value, action = .ok value ∧ next value = .ok returned := by
  cases action with
  | error error => cases success
  | ok value => exact ⟨value, rfl, success⟩

private theorem forIn_checks {α ε : Type} (items : List α)
    (check : α → Except ε Unit) {initial final : Unit}
    (success : ForIn.forIn items initial
      (fun item _ => do check item; pure (ForInStep.yield ())) = .ok final) :
    ∀ item ∈ items, check item = .ok () := by
  induction items with
  | nil => simp
  | cons head tail ih =>
    simp only [List.forIn_cons] at success
    simp only [bind_assoc] at success
    obtain ⟨value, checked, success⟩ := except_bind_success success
    cases value
    simp only [pure_bind] at success
    intro item membership
    rcases List.mem_cons.mp membership with equal | member
    · simpa [equal] using checked
    · cases initial
      exact ih success item member

private theorem array_checks {α ε : Type} (items : Array α)
    (check : α → Except ε Unit) {initial final : Unit}
    (success : ForIn.forIn items initial
      (fun item _ => do check item; pure (ForInStep.yield ())) = .ok final) :
    ∀ item ∈ items, check item = .ok () := by
  rw [← Array.forIn_toList] at success
  simpa using forIn_checks items.toList check success

private theorem checkCertificate_valid {now : Int} {certificate : Certificate}
    (success : checkCertificate now certificate = .ok ()) :
    CertificateValid now certificate := by
  unfold checkCertificate at success
  dsimp only at success
  split at success
  · cases success
  rename_i before
  simp only [pure_bind] at success
  split at success
  · cases success
  rename_i after
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨value, loop, _⟩ := except_bind_success success
  let check := fun extension : RawExtension =>
    if extension.critical then
      Except.error (Failure.unhandledCriticalExtension
        certificate.tbsCertificate.serialNumber extension.oid)
    else Except.ok ()
  have loop' : ForIn.forIn certificate.tbsCertificate.extensions.unhandled ()
      (fun extension _ => do check extension; pure (ForInStep.yield ())) =
      Except.ok value := by
    apply Eq.trans ?_ loop
    congr 1
    funext extension ignored
    cases critical : extension.critical <;> simp [check, critical] <;> rfl
  have checked := array_checks _ check loop'
  intro extension member
  have current := checked extension member
  dsimp only [check] at current
  split at current
  · cases current
  · simpa using ‹¬extension.critical = true›

private theorem checkCandidate_valid {now : Int} {purpose : Purpose}
    {path : Array Certificate} {current : Certificate}
    (success : checkCandidate now purpose path current = .ok ()) :
    CandidateValid now purpose path current := by
  unfold checkCandidate at success
  obtain ⟨checked, valid, success⟩ := except_bind_success success
  cases checked
  dsimp only at success
  split at success
  · refine ⟨checkCertificate_valid valid, ‹_›, ?_⟩
    cases names : NameConstraints.check current path with
    | error => simp [names, Except.mapError] at success
    | ok result =>
      cases result
      rfl
  · cases success

theorem checkIssuer_valid {path : Array Certificate} {issuer child : Certificate}
    (success : checkIssuer path issuer child = .ok ()) :
    IssuerValid path issuer child := by
  have signature := checkIssuer_verifies success
  unfold checkIssuer at success
  simp only [signature, ↓reduceIte, pure_bind] at success
  cases basic : issuer.tbsCertificate.extensions.basicConstraints with
  | none => simp [basic] at success
  | some constraints =>
    simp only [basic] at success
    split at success
    · rename_i ca
      refine ⟨signature, constraints, basic, ca, ?_, ?_⟩
      · intro keyUsage equal
        simp only [equal] at success
        split at success
        · assumption
        · cases success
      · intro limit equal
        cases usage : issuer.tbsCertificate.extensions.keyUsage with
        | none =>
          simp only [usage, equal] at success
          split at success
          · cases success
          · unfold intermediateCACount
            omega
        | some keyUsage =>
          simp only [usage] at success
          split at success
          · simp only [equal] at success
            split at success
            · cases success
            · unfold intermediateCACount
              omega
          · cases success
    · cases success

private theorem appendIssuerCandidates_eq_fold (result candidates path : Array Certificate)
    (child : Certificate) :
    appendIssuerCandidates result candidates path child = (rankedIssuers child candidates).foldl
      (fun result candidate =>
        if !containsCertificate path candidate && !containsCertificate result candidate then
          result.push candidate
        else result) result := by
  unfold appendIssuerCandidates
  simp only [pure_bind, bind_pure, ← apply_ite (fun value =>
    (pure (ForInStep.yield value) : Id (ForInStep (Array Certificate))))]
  change (ForIn.forIn (rankedIssuers child candidates) result (fun candidate result =>
    pure (ForInStep.yield (if
        !containsCertificate path candidate && !containsCertificate result candidate then
      result.push candidate else result))) : Id (Array Certificate)) = _
  rw [Array.forIn_pure_yield_eq_foldl]
  rfl

private theorem appendIssuerCandidates_all (property : Certificate → Prop)
    (result candidates path : Array Certificate) (child : Certificate)
    (initial : ∀ certificate ∈ result, property certificate)
    (eligible : ∀ candidate ∈ candidates, NormalizedLink candidate child → property candidate) :
    ∀ certificate ∈ appendIssuerCandidates result candidates path child,
      property certificate := by
  rw [appendIssuerCandidates_eq_fold]
  apply Array.foldl_induction (motive := fun _ result =>
    ∀ certificate ∈ result, property certificate) initial
  intro index accumulated invariant
  split
  · intro certificate member
    rcases Array.mem_push.mp member with previous | added
    · exact invariant certificate previous
    · subst certificate
      let issuer := (rankedIssuers child candidates)[index]
      have member : issuer ∈ rankedIssuers child candidates := Array.getElem_mem ..
      simp only [rankedIssuers, Array.mem_mergeSort, Array.mem_filter, Name.matchesKey,
        Bool.and_eq_true, Option.isSome_iff_exists] at member
      obtain ⟨inPool, ⟨key, prepared⟩, equal⟩ := member
      exact eligible issuer inPool ⟨key, (eq_of_beq equal).trans prepared, prepared⟩
  · exact invariant

private theorem issuerCandidates_eligible {presented : Array Certificate}
    {trustStore : TrustStore} {path : Array Certificate} {child issuer : Certificate}
    (member : issuer ∈ issuerCandidates presented trustStore path child) :
    (issuer ∈ presented ∨ issuer ∈ trustStore.anchors) ∧ NormalizedLink issuer child := by
  apply appendIssuerCandidates_all
    (fun issuer => (issuer ∈ presented ∨ issuer ∈ trustStore.anchors) ∧ NormalizedLink issuer child)
    _ _ _ _ ?_ ?_ issuer member
  · apply appendIssuerCandidates_all
      (fun issuer => (issuer ∈ presented ∨ issuer ∈ trustStore.anchors) ∧ NormalizedLink issuer child)
      _ _ _ _ ?_ ?_
    · simp
    · intro candidate member names
      exact ⟨Or.inl member, names⟩
  · intro candidate member names
    exact ⟨Or.inr member, names⟩

private theorem containsCertificate_false {path : Array Certificate}
    {current : Certificate} (absent : ¬containsCertificate path current = true) :
    ∀ previous ∈ path, previous.encoded ≠ current.encoded := by
  intro previous member equal
  apply absent
  unfold containsCertificate
  obtain ⟨index, bound, value⟩ := Array.mem_iff_getElem.mp member
  apply Array.any_eq_true.mpr
  refine ⟨index, bound, ?_⟩
  simp only [sameCertificate, value, equal]
  exact beq_self_eq_true current.encoded.data

private theorem buildPath_valid (now : Int) (maximumDepth maximumIssuerAttempts : Nat)
    (purpose : Purpose) (leaf current : Certificate) (presented : Array Certificate)
    (trustStore : TrustStore) (path : Array Certificate) (attemptsRemaining : Nat) :
    ∀ verified, (buildPath now maximumDepth maximumIssuerAttempts purpose leaf current
      presented trustStore path attemptsRemaining).result = .ok verified →
      verified.leaf = leaf ∧ verified.path.size ≤ maximumDepth ∧
        PathFrom now presented trustStore purpose path current verified.anchor verified.path := by
  apply buildPath.induct now maximumDepth maximumIssuerAttempts purpose leaf presented trustStore
    (motive1 := fun current path attemptsRemaining =>
      ∀ verified, (buildPath now maximumDepth maximumIssuerAttempts purpose leaf current
        presented trustStore path attemptsRemaining).result = .ok verified →
        verified.leaf = leaf ∧ verified.path.size ≤ maximumDepth ∧
          PathFrom now presented trustStore purpose path current verified.anchor verified.path)
    (motive2 := fun current path candidates firstFailure attemptsRemaining =>
      ∀ verified, (tryIssuers now maximumDepth maximumIssuerAttempts purpose leaf current
        presented trustStore path candidates firstFailure attemptsRemaining).result =
          .ok verified →
        verified.leaf = leaf ∧ verified.path.size ≤ maximumDepth ∧
          ∃ issuer ∈ candidates, IssuerValid path issuer current ∧
            PathFrom now presented trustStore purpose path issuer verified.anchor verified.path)
    (current := current) (path := path) (attemptsRemaining := attemptsRemaining)
  · intro current path attempts depth verified success
    rw [buildPath] at success
    simp only [dite_eq_left depth, searchFailed] at success
    cases success
  · intro current path attempts depth repeated verified success
    rw [buildPath] at success
    simp only [dite_eq_right depth, ite_eq_left repeated, searchFailed] at success
    cases success
  · intro current path attempts depth repeated failure checked verified success
    rw [buildPath] at success
    simp only [dite_eq_right depth, ite_eq_right repeated, checked, searchFailed] at success
    cases success
  · intro current path attempts depth repeated checked anchor found verified success
    rw [buildPath] at success
    simp only [dite_eq_right depth, ite_eq_right repeated, checked, found, completePath] at success
    split at success
    case isFalse => cases success
    rename_i policies
    cases success
    refine ⟨rfl, ?_, .anchor (checkCandidate_valid checked)
      (containsCertificate_false repeated) (Array.mem_of_find?_eq_some found) ?_ policies⟩
    · simp only [Array.size_push]
      omega
    · have encoded : sameCertificate anchor current = true :=
        Array.find?_some (p := fun certificate => sameCertificate certificate current)
          (a := anchor) (xs := trustStore.anchors) found
      exact ByteArray.ext (eq_of_beq
        (show (anchor.encoded.data == current.encoded.data) = true from encoded))
  · intro current path attempts depth repeated checked anchor
    dsimp only
    intro empty loop verified success
    rw [buildPath] at success
    simp only [dite_eq_right depth, ite_eq_right repeated, checked, anchor, ite_eq_left empty,
      ite_eq_left loop, searchFailed] at success
    cases success
  · intro current path attempts depth repeated checked anchor
    dsimp only
    intro empty loop verified success
    rw [buildPath] at success
    simp only [dite_eq_right depth, ite_eq_right repeated, checked, anchor, ite_eq_left empty,
      ite_eq_right loop, searchFailed] at success
    cases success
  · intro current path attempts depth repeated checked anchor
    dsimp only
    intro empty ih verified success
    rw [buildPath] at success
    simp only [dite_eq_right depth, ite_eq_right repeated, checked, anchor, ite_eq_right empty] at success
    obtain ⟨leafEq, bound, issuer, member, valid, selected⟩ := ih verified success
    obtain ⟨eligible, names⟩ := issuerCandidates_eligible (by simpa using member)
    exact ⟨leafEq, bound, .issuer (checkCandidate_valid checked)
      (containsCertificate_false repeated) eligible names valid selected⟩
  · intro current path failure attempts verified success
    rw [tryIssuers] at success
    cases success
  · intro current path failure attempts issuer rest exhausted verified success
    rw [tryIssuers] at success
    simp only [ite_eq_left exhausted, searchFailed] at success
    cases success
  · intro current path firstFailure attempts issuer rest exhausted failure checked ih
      verified success
    rw [tryIssuers] at success
    simp only [ite_eq_right exhausted, checked] at success
    obtain ⟨leafEq, bound, selected, member, valid, selectedPath⟩ := ih verified success
    exact ⟨leafEq, bound, selected, List.mem_cons_of_mem _ member, valid, selectedPath⟩
  · intro current path firstFailure attempts issuer rest exhausted checked
    dsimp only
    intro selected branch ih verified success
    rw [tryIssuers] at success
    simp only [ite_eq_right exhausted, checked, branch] at success
    have equal : selected = verified := Except.ok.inj success
    subst verified
    obtain ⟨leafEq, bound, selectedPath⟩ := ih selected branch
    exact ⟨leafEq, bound, issuer, by simp, checkIssuer_valid checked, selectedPath⟩
  · intro current path firstFailure attempts issuer rest exhausted checked
    dsimp only
    intro failure branch limit ih verified success
    rw [tryIssuers] at success
    simp only [ite_eq_right exhausted, checked, branch, ite_eq_left limit] at success
    cases success
  · intro current path firstFailure attempts issuer rest exhausted checked
    dsimp only
    intro failure branch limit ihBranch ihRest verified success
    rw [tryIssuers] at success
    simp only [ite_eq_right exhausted, checked, branch, ite_eq_right limit] at success
    obtain ⟨leafEq, bound, selected, member, valid, selectedPath⟩ := ihRest verified success
    exact ⟨leafEq, bound, selected, List.mem_cons_of_mem _ member, valid, selectedPath⟩

private def PrefixValid (purpose : Purpose) (path : Array Certificate) : Prop :=
  ∀ (index : Nat) (_ : index < path.size), permitsPurpose path[index] purpose = true ∧
    NameConstraints.check path[index] (path.extract 0 index) = .ok ()

private theorem PrefixValid.push {now : Int} {purpose : Purpose} {path : Array Certificate}
    {current : Certificate} (prior : PrefixValid purpose path)
    (checked : CandidateValid now purpose path current) :
    PrefixValid purpose (path.push current) := by
  intro index bound
  by_cases earlier : index < path.size
  · rw [Array.getElem_push_lt earlier, Array.extract_push_of_le (Nat.le_of_lt earlier)]
    exact prior index earlier
  · have last : index = path.size := by
      simp only [Array.size_push] at bound
      omega
    subst index
    rw [Array.getElem_push_eq, Array.extract_push_of_le (Nat.le_refl _), Array.extract_size]
    exact checked.2

private theorem PathFrom.constraints {now : Int} {presented : Array Certificate}
    {trustStore : TrustStore} {purpose : Purpose} {preceding : Array Certificate}
    {current anchor : Certificate} {selected : Array Certificate}
    (path : PathFrom now presented trustStore purpose preceding current anchor selected)
    (prior : PrefixValid purpose preceding) :
    PeerPolicies.valid (selected.map policyInput) = true ∧ PrefixValid purpose selected := by
  induction path with
  | anchor checked _ _ _ policies => exact ⟨policies, prior.push checked⟩
  | issuer checked _ _ _ _ _ ih => exact ih (prior.push checked)

theorem validate_authenticated_path {now : Int} {leaf : Certificate}
    {presented : Array Certificate} {trustStore : TrustStore}
    {maximumDepth maximumIssuerAttempts : Nat} {purpose : Purpose}
    {requireExplicitLeafPurpose : Bool} {verified : VerifiedChain}
    (success : validate now leaf presented trustStore maximumDepth maximumIssuerAttempts
      purpose requireExplicitLeafPurpose = .ok verified) :
    ValidationEvidence now leaf presented trustStore maximumDepth purpose
      requireExplicitLeafPurpose verified := by
  unfold validate at success
  simp only [pure_bind] at success
  split at success
  case isFalse => cases success
  rename_i versions
  simp only [Array.all_eq_true', decide_eq_true_eq] at versions
  obtain ⟨checked, leafUsage, success⟩ := except_bind_success success
  cases checked
  split at success
  · rename_i leafPurpose
    obtain ⟨leafEq, bound, path⟩ := buildPath_valid now maximumDepth maximumIssuerAttempts
      purpose leaf leaf presented trustStore #[] maximumIssuerAttempts verified success
    refine ⟨leafEq, path, bound, versions.1, versions.2, ?_, leafPurpose, ?_⟩
    · unfold checkLeafKeyUsage at leafUsage
      split at leafUsage
      · assumption
      · cases leafUsage
    · intro certificate member
      obtain ⟨index, bound, value⟩ := Array.mem_iff_getElem.mp member
      rw [← value]
      exact ((path.constraints (by simp [PrefixValid])).2 index bound).1
  · cases success

theorem PathFrom.anchor_mem {now : Int} {presented : Array Certificate}
    {trustStore : TrustStore} {purpose : Purpose} {preceding : Array Certificate}
    {current anchor : Certificate} {selected : Array Certificate}
    (path : PathFrom now presented trustStore purpose preceding current anchor selected) :
    anchor ∈ trustStore.anchors := by
  induction path with
  | anchor _ _ member _ _ => exact member
  | issuer _ _ _ _ _ _ ih => exact ih

theorem PathFrom.last_anchor {now : Int} {presented : Array Certificate}
    {trustStore : TrustStore} {purpose : Purpose} {preceding : Array Certificate}
    {current anchor : Certificate} {selected : Array Certificate}
    (path : PathFrom now presented trustStore purpose preceding current anchor selected) :
    selected.back?.map Certificate.encoded = some anchor.encoded := by
  induction path with
  | anchor valid distinct member same _ => simp [same]
  | issuer _ _ _ _ _ _ ih => exact ih

theorem PathFrom.extends {now : Int} {presented : Array Certificate}
    {trustStore : TrustStore} {purpose : Purpose} {preceding : Array Certificate}
    {current anchor : Certificate} {selected : Array Certificate}
    (path : PathFrom now presented trustStore purpose preceding current anchor selected) :
    ∃ following, selected.toList = preceding.toList ++ current :: following := by
  induction path with
  | anchor => exact ⟨[], by simp⟩
  | @issuer preceding current issuer anchor selected _ _ _ _ _ _ ih =>
    obtain ⟨following, equal⟩ := ih
    exact ⟨issuer :: following, by simpa [List.append_assoc] using equal⟩

private theorem PathFrom.normalized_links {now : Int} {presented : Array Certificate}
    {trustStore : TrustStore} {purpose : Purpose} {preceding : Array Certificate}
    {current anchor : Certificate} {selected : Array Certificate}
    (path : PathFrom now presented trustStore purpose preceding current anchor selected) :
    ∀ (index : Nat) (_ : preceding.size ≤ index) (_ : index + 1 < selected.size),
      NormalizedLink selected[index + 1] selected[index] := by
  induction path with
  | anchor =>
    intro index lower upper
    simp only [Array.size_push] at upper
    omega
  | @issuer preceding current issuer anchor selected _ _ _ names _ rest ih =>
    intro index lower upper
    rcases Nat.eq_or_lt_of_le lower with first | later
    · subst index
      obtain ⟨following, equal⟩ := rest.extends
      have pair : selected[preceding.size] = current ∧ selected[preceding.size + 1] = issuer := by
        simp only [Array.getElem_eq_iff, ← Array.getElem?_toList]
        simp [equal]
      rw [pair.1, pair.2]
      exact names
    · exact ih index (by rw [Array.size_push]; omega) upper

theorem PathFrom.all_valid {now : Int} {presented : Array Certificate}
    {trustStore : TrustStore} {purpose : Purpose} {preceding : Array Certificate}
    {current anchor : Certificate} {selected : Array Certificate}
    (path : PathFrom now presented trustStore purpose preceding current anchor selected)
    (prior : ∀ certificate ∈ preceding, CertificateValid now certificate) :
    ∀ certificate ∈ selected, CertificateValid now certificate := by
  induction path with
  | anchor valid distinct member same _ =>
    intro certificate member
    rcases Array.mem_push.mp member with previous | last
    · exact prior certificate previous
    · simpa [last] using valid.1
  | issuer valid distinct source names authority rest ih =>
    apply ih
    intro certificate member
    rcases Array.mem_push.mp member with previous | last
    · exact prior certificate previous
    · simpa [last] using valid.1

theorem ValidationEvidence.path_endpoints {now : Int} {leaf : Certificate}
    {presented : Array Certificate} {trustStore : TrustStore} {maximumDepth : Nat}
    {purpose : Purpose} {requireExplicitLeafPurpose : Bool} {verified : VerifiedChain}
    (evidence : ValidationEvidence now leaf presented trustStore maximumDepth purpose
      requireExplicitLeafPurpose verified) :
    verified.leaf = leaf ∧ verified.path[0]? = some leaf ∧
      verified.anchor ∈ trustStore.anchors ∧
      verified.path.back?.map Certificate.encoded = some verified.anchor.encoded := by
  obtain ⟨following, equal⟩ := evidence.path.extends
  refine ⟨evidence.leaf_eq, ?_, evidence.path.anchor_mem, evidence.path.last_anchor⟩
  have : verified.path.toList[0]? = some leaf := by simp [equal]
  simpa using this

/-- Each child's issuer name and the next certificate's subject name both
prepare successfully to the same key. -/
theorem ValidationEvidence.normalized_links {now : Int} {leaf : Certificate}
    {presented : Array Certificate} {trustStore : TrustStore} {maximumDepth : Nat}
    {purpose : Purpose} {requireExplicitLeafPurpose : Bool} {verified : VerifiedChain}
    (evidence : ValidationEvidence now leaf presented trustStore maximumDepth purpose
      requireExplicitLeafPurpose verified) :
    ∀ (index : Nat) (_ : index + 1 < verified.path.size),
      ∃ key, verified.path[index + 1].tbsCertificate.subject.comparisonKey = some key ∧
        verified.path[index].tbsCertificate.issuer.comparisonKey = some key :=
  fun index bound => evidence.path.normalized_links index (Nat.zero_le _) bound

theorem ValidationEvidence.all_valid {now : Int} {leaf : Certificate}
    {presented : Array Certificate} {trustStore : TrustStore} {maximumDepth : Nat}
    {purpose : Purpose} {requireExplicitLeafPurpose : Bool} {verified : VerifiedChain}
    (evidence : ValidationEvidence now leaf presented trustStore maximumDepth purpose
      requireExplicitLeafPurpose verified) :
    ∀ certificate ∈ verified.path, CertificateValid now certificate :=
  evidence.path.all_valid (by simp)

/-- Every member of the selected path is authorized for the requested purpose,
its name constraints have passed against the exact preceding certificates,
and the whole path satisfies the RFC 9618 policy graph. -/
theorem ValidationEvidence.constraints {now : Int} {leaf : Certificate}
    {presented : Array Certificate} {trustStore : TrustStore} {maximumDepth : Nat}
    {purpose : Purpose} {requireExplicitLeafPurpose : Bool} {verified : VerifiedChain}
    (evidence : ValidationEvidence now leaf presented trustStore maximumDepth purpose
      requireExplicitLeafPurpose verified) :
    PeerPolicies.valid (verified.path.map policyInput) = true ∧
      ∀ (index : Nat) (bound : index < verified.path.size),
        permitsPurpose verified.path[index] purpose = true ∧
        NameConstraints.check verified.path[index] (verified.path.extract 0 index) = .ok () :=
  evidence.path.constraints (by simp [PrefixValid])

end TLS13.X509.Chain
