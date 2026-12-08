module

public import TLS13.X509.Chain
import all TLS13.X509.Chain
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

/-- A selected leaf-to-anchor path, with checks at every certificate and link. -/
inductive PathFrom (now : Int) (presented : Array Certificate)
    (trustStore : TrustStore) :
    Array Certificate → Certificate → Certificate → Array Certificate → Prop
  | anchor {preceding current anchor} :
      CertificateValid now current →
      (∀ previous ∈ preceding, previous.encoded ≠ current.encoded) →
      anchor ∈ trustStore.anchors → anchor.encoded = current.encoded →
      PathFrom now presented trustStore preceding current anchor
        (preceding.push current)
  | issuer {preceding current issuer anchor selected} :
      CertificateValid now current →
      (∀ previous ∈ preceding, previous.encoded ≠ current.encoded) →
      (issuer ∈ presented ∨ issuer ∈ trustStore.anchors) →
      issuer.tbsCertificate.subject.encoded = current.tbsCertificate.issuer.encoded →
      IssuerValid (preceding.push current) issuer current →
      PathFrom now presented trustStore (preceding.push current) issuer anchor selected →
      PathFrom now presented trustStore preceding current anchor selected

/-- Validation evidence for the exact selected path and endpoint policy. -/
structure ValidationEvidence (now : Int) (leaf : Certificate)
    (presented : Array Certificate) (trustStore : TrustStore)
    (maximumDepth : Nat) (purpose : Purpose) (requireExplicitLeafPurpose : Bool)
    (verified : VerifiedChain) : Prop where
  leaf_eq : verified.leaf = leaf
  path : PathFrom now presented trustStore #[] leaf verified.anchor verified.path
  depth : verified.path.size ≤ maximumDepth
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
    appendIssuerCandidates result candidates path child = candidates.foldl
      (fun result candidate =>
        if candidate.tbsCertificate.subject.encoded == child.tbsCertificate.issuer.encoded &&
            !containsCertificate path candidate && !containsCertificate result candidate then
          result.push candidate
        else result) result := by
  unfold appendIssuerCandidates
  simp only [pure_bind, bind_pure, ← apply_ite (fun value =>
    (pure (ForInStep.yield value) : Id (ForInStep (Array Certificate))))]
  change (ForIn.forIn candidates result (fun candidate result =>
    pure (ForInStep.yield (if
      candidate.tbsCertificate.subject.encoded == child.tbsCertificate.issuer.encoded &&
        !containsCertificate path candidate && !containsCertificate result candidate then
      result.push candidate else result))) : Id (Array Certificate)) = _
  rw [Array.forIn_pure_yield_eq_foldl]
  rfl

private theorem appendIssuerCandidates_all (property : Certificate → Prop)
    (result candidates path : Array Certificate) (child : Certificate)
    (initial : ∀ certificate ∈ result, property certificate)
    (eligible : ∀ candidate ∈ candidates,
      candidate.tbsCertificate.subject.encoded = child.tbsCertificate.issuer.encoded →
      property candidate) :
    ∀ certificate ∈ appendIssuerCandidates result candidates path child,
      property certificate := by
  rw [appendIssuerCandidates_eq_fold]
  apply Array.foldl_induction (motive := fun _ result =>
    ∀ certificate ∈ result, property certificate) initial
  intro index accumulated invariant
  split
  · rename_i accepted
    intro certificate member
    rcases Array.mem_push.mp member with previous | added
    · exact invariant certificate previous
    · subst certificate
      exact eligible candidates[index] (Array.getElem_mem ..)
        (by
          have names := (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp accepted).1).1
          change (_ == _) = true at names
          have equal := eq_of_beq (show
            (candidates[index].tbsCertificate.subject.encoded.data ==
              child.tbsCertificate.issuer.encoded.data) = true from names)
          exact ByteArray.ext equal)
  · exact invariant

private theorem issuerCandidates_eligible {presented : Array Certificate}
    {trustStore : TrustStore} {path : Array Certificate} {child issuer : Certificate}
    (member : issuer ∈ issuerCandidates presented trustStore path child) :
    (issuer ∈ presented ∨ issuer ∈ trustStore.anchors) ∧
      issuer.tbsCertificate.subject.encoded = child.tbsCertificate.issuer.encoded := by
  apply appendIssuerCandidates_all
    (fun issuer => (issuer ∈ presented ∨ issuer ∈ trustStore.anchors) ∧
      issuer.tbsCertificate.subject.encoded = child.tbsCertificate.issuer.encoded)
    _ _ _ _ ?_ ?_ issuer member
  · apply appendIssuerCandidates_all
      (fun issuer => (issuer ∈ presented ∨ issuer ∈ trustStore.anchors) ∧
        issuer.tbsCertificate.subject.encoded = child.tbsCertificate.issuer.encoded)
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
    (leaf current : Certificate) (presented : Array Certificate) (trustStore : TrustStore)
    (path : Array Certificate) (attemptsRemaining : Nat) :
    ∀ verified, (buildPath now maximumDepth maximumIssuerAttempts leaf current
      presented trustStore path attemptsRemaining).result = .ok verified →
      verified.leaf = leaf ∧ verified.path.size ≤ maximumDepth ∧
        PathFrom now presented trustStore path current verified.anchor verified.path := by
  apply buildPath.induct now maximumDepth maximumIssuerAttempts leaf presented trustStore
    (motive1 := fun current path attemptsRemaining =>
      ∀ verified, (buildPath now maximumDepth maximumIssuerAttempts leaf current
        presented trustStore path attemptsRemaining).result = .ok verified →
        verified.leaf = leaf ∧ verified.path.size ≤ maximumDepth ∧
          PathFrom now presented trustStore path current verified.anchor verified.path)
    (motive2 := fun current path candidates firstFailure attemptsRemaining =>
      ∀ verified, (tryIssuers now maximumDepth maximumIssuerAttempts leaf current
        presented trustStore path candidates firstFailure attemptsRemaining).result =
          .ok verified →
        verified.leaf = leaf ∧ verified.path.size ≤ maximumDepth ∧
          ∃ issuer ∈ candidates, IssuerValid path issuer current ∧
            PathFrom now presented trustStore path issuer verified.anchor verified.path)
    (current := current) (path := path) (attemptsRemaining := attemptsRemaining)
  · intro current path attempts depth verified success
    rw [buildPath] at success
    simp only [dif_pos depth, searchFailed] at success
    cases success
  · intro current path attempts depth repeated verified success
    rw [buildPath] at success
    simp only [dif_neg depth, if_pos repeated, searchFailed] at success
    cases success
  · intro current path attempts depth repeated failure checked verified success
    rw [buildPath] at success
    simp only [dif_neg depth, if_neg repeated, checked, searchFailed] at success
    cases success
  · intro current path attempts depth repeated checked anchor found verified success
    rw [buildPath] at success
    simp only [dif_neg depth, if_neg repeated, checked, found] at success
    cases success
    refine ⟨rfl, ?_, .anchor (checkCertificate_valid checked)
      (containsCertificate_false repeated) (Array.mem_of_find?_eq_some found) ?_⟩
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
    simp only [dif_neg depth, if_neg repeated, checked, anchor, if_pos empty,
      if_pos loop, searchFailed] at success
    cases success
  · intro current path attempts depth repeated checked anchor
    dsimp only
    intro empty loop verified success
    rw [buildPath] at success
    simp only [dif_neg depth, if_neg repeated, checked, anchor, if_pos empty,
      if_neg loop, searchFailed] at success
    cases success
  · intro current path attempts depth repeated checked anchor
    dsimp only
    intro empty ih verified success
    rw [buildPath] at success
    simp only [dif_neg depth, if_neg repeated, checked, anchor, if_neg empty] at success
    obtain ⟨leafEq, bound, issuer, member, valid, selected⟩ := ih verified success
    obtain ⟨eligible, names⟩ := issuerCandidates_eligible (by simpa using member)
    exact ⟨leafEq, bound, .issuer (checkCertificate_valid checked)
      (containsCertificate_false repeated) eligible names valid selected⟩
  · intro current path failure attempts verified success
    rw [tryIssuers] at success
    cases success
  · intro current path failure attempts issuer rest exhausted verified success
    rw [tryIssuers] at success
    simp only [if_pos exhausted, searchFailed] at success
    cases success
  · intro current path firstFailure attempts issuer rest exhausted failure checked ih
      verified success
    rw [tryIssuers] at success
    simp only [if_neg exhausted, checked] at success
    obtain ⟨leafEq, bound, selected, member, valid, selectedPath⟩ := ih verified success
    exact ⟨leafEq, bound, selected, List.mem_cons_of_mem _ member, valid, selectedPath⟩
  · intro current path firstFailure attempts issuer rest exhausted checked
    dsimp only
    intro selected branch ih verified success
    rw [tryIssuers] at success
    simp only [if_neg exhausted, checked, branch] at success
    have equal : selected = verified := Except.ok.inj success
    subst verified
    obtain ⟨leafEq, bound, selectedPath⟩ := ih selected branch
    exact ⟨leafEq, bound, issuer, by simp, checkIssuer_valid checked, selectedPath⟩
  · intro current path firstFailure attempts issuer rest exhausted checked
    dsimp only
    intro failure branch limit ih verified success
    rw [tryIssuers] at success
    simp only [if_neg exhausted, checked, branch, if_pos limit] at success
    cases success
  · intro current path firstFailure attempts issuer rest exhausted checked
    dsimp only
    intro failure branch limit ihBranch ihRest verified success
    rw [tryIssuers] at success
    simp only [if_neg exhausted, checked, branch, if_neg limit] at success
    obtain ⟨leafEq, bound, selected, member, valid, selectedPath⟩ := ihRest verified success
    exact ⟨leafEq, bound, selected, List.mem_cons_of_mem _ member, valid, selectedPath⟩

theorem validate_authenticated_path {now : Int} {leaf : Certificate}
    {presented : Array Certificate} {trustStore : TrustStore}
    {maximumDepth maximumIssuerAttempts : Nat} {purpose : Purpose}
    {requireExplicitLeafPurpose : Bool} {verified : VerifiedChain}
    (success : validate now leaf presented trustStore maximumDepth maximumIssuerAttempts
      purpose requireExplicitLeafPurpose = .ok verified) :
    ValidationEvidence now leaf presented trustStore maximumDepth purpose
      requireExplicitLeafPurpose verified := by
  unfold validate at success
  obtain ⟨checked, leafUsage, success⟩ := except_bind_success success
  cases checked
  obtain ⟨selected, searched, success⟩ := except_bind_success success
  split at success
  · rename_i leafPurpose
    simp only [pure_bind] at success
    obtain ⟨checked, pathPurpose, success⟩ := except_bind_success success
    cases checked
    have equal : selected = verified := Except.ok.inj success
    subst verified
    obtain ⟨leafEq, bound, path⟩ := buildPath_valid now maximumDepth maximumIssuerAttempts
      leaf leaf presented trustStore #[] maximumIssuerAttempts selected searched
    refine ⟨leafEq, path, bound, ?_, leafPurpose, ?_⟩
    · unfold checkLeafKeyUsage at leafUsage
      split at leafUsage
      · assumption
      · cases leafUsage
    · let check := fun certificate : Certificate =>
        if permitsPurpose certificate purpose then Except.ok ()
        else Except.error (Failure.purposeNotPermitted certificate.tbsCertificate.serialNumber purpose)
      have loop : ForIn.forIn selected.path ()
          (fun certificate _ => do check certificate; pure (ForInStep.yield ())) =
          Except.ok () := by
        apply Eq.trans ?_ pathPurpose
        congr 1
        funext certificate ignored
        cases permits : permitsPurpose certificate purpose <;> simp [check, permits] <;> rfl
      intro certificate member
      have checked := array_checks selected.path check loop certificate member
      dsimp only [check] at checked
      split at checked
      · assumption
      · cases checked
  · cases success

theorem PathFrom.anchor_mem {now : Int} {presented : Array Certificate}
    {trustStore : TrustStore} {preceding : Array Certificate}
    {current anchor : Certificate} {selected : Array Certificate}
    (path : PathFrom now presented trustStore preceding current anchor selected) :
    anchor ∈ trustStore.anchors := by
  induction path with
  | anchor _ _ member _ => exact member
  | issuer _ _ _ _ _ _ ih => exact ih

theorem PathFrom.last_anchor {now : Int} {presented : Array Certificate}
    {trustStore : TrustStore} {preceding : Array Certificate}
    {current anchor : Certificate} {selected : Array Certificate}
    (path : PathFrom now presented trustStore preceding current anchor selected) :
    selected.back?.map Certificate.encoded = some anchor.encoded := by
  induction path with
  | anchor valid distinct member same => simp [same]
  | issuer _ _ _ _ _ _ ih => exact ih

theorem PathFrom.extends {now : Int} {presented : Array Certificate}
    {trustStore : TrustStore} {preceding : Array Certificate}
    {current anchor : Certificate} {selected : Array Certificate}
    (path : PathFrom now presented trustStore preceding current anchor selected) :
    ∃ following, selected.toList = preceding.toList ++ current :: following := by
  induction path with
  | anchor => exact ⟨[], by simp⟩
  | @issuer preceding current issuer anchor selected _ _ _ _ _ _ ih =>
    obtain ⟨following, equal⟩ := ih
    exact ⟨issuer :: following, by simpa [List.append_assoc] using equal⟩

theorem PathFrom.all_valid {now : Int} {presented : Array Certificate}
    {trustStore : TrustStore} {preceding : Array Certificate}
    {current anchor : Certificate} {selected : Array Certificate}
    (path : PathFrom now presented trustStore preceding current anchor selected)
    (prior : ∀ certificate ∈ preceding, CertificateValid now certificate) :
    ∀ certificate ∈ selected, CertificateValid now certificate := by
  induction path with
  | anchor valid distinct member same =>
    intro certificate member
    rcases Array.mem_push.mp member with previous | last
    · exact prior certificate previous
    · simpa [last] using valid
  | issuer valid distinct source names authority rest ih =>
    apply ih
    intro certificate member
    rcases Array.mem_push.mp member with previous | last
    · exact prior certificate previous
    · simpa [last] using valid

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

theorem ValidationEvidence.all_valid {now : Int} {leaf : Certificate}
    {presented : Array Certificate} {trustStore : TrustStore} {maximumDepth : Nat}
    {purpose : Purpose} {requireExplicitLeafPurpose : Bool} {verified : VerifiedChain}
    (evidence : ValidationEvidence now leaf presented trustStore maximumDepth purpose
      requireExplicitLeafPurpose verified) :
    ∀ certificate ∈ verified.path, CertificateValid now certificate :=
  evidence.path.all_valid (by simp)

end TLS13.X509.Chain
