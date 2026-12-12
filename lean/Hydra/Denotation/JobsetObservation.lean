module

public import Hydra.Denotation.FiniteSupport
public import Mathlib.Data.Set.Function

/-!
# Observing a jobset invocation

A caller can observe each accepted output before an aggregate verdict is
justified. Aggregate judgments use evidence attributed to one accepted request
scope. The caller fixes the success and failure policies for that scope.
Discovery of arbitrary names and physical retirement have separate observations.
-/

namespace Hydra.JobsetObservation

/-- An observation a judgment policy may use within one accepted scope. -/
public inductive Premise (Selection : Type*) where
  /-- Successful discovery accounting for the policy's selected work. -/
  | accounted
  /-- A definite failure to complete that discovery. -/
  | discoveryFailed
  /-- The selected work meets the requested observation, such as realization
  or publication at a particular destination. -/
  | satisfied (selection : Selection)
  /-- This selection cannot meet the accepted request under its policy. -/
  | impossible (selection : Selection)
  deriving DecidableEq

/-- A conclusive answer to the aggregate policy. -/
public inductive Verdict where
  | succeeded
  | failed
  deriving DecidableEq

/-- The projection of the available verdicts. Inconsistency exposes two
incompatible conclusive answers at the supplied evidence cut. -/
public inductive Status where
  | pending
  | succeeded
  | failed
  | inconsistent
  deriving DecidableEq

/-- Cite each accepted premise within its full request scope. The scope can
include the invocation, effective input, and chosen acceptance policy. -/
public abbrev Observations (Scope Selection Citation : Type*) := Set (Scope × (Premise Selection × Citation))

/-- Families of finite sufficient premises for each verdict. The accepted
request can choose different supports, including alternatives. -/
public abbrev Policy (Selection : Type*) := FiniteSupports (Premise Selection) Verdict

variable {Scope Selection Citation : Type*}

/-- The original premise and citation pairs visible in this scope. -/
public def reportsAt (scope : Scope) (observed : Observations Scope Selection Citation) :
    Set (Premise Selection × Citation) :=
  {report | (scope, report) ∈ observed}

/-- Determine which premises have a citation in the given scope. The full
scoped observations remain available to consumers of individual results. -/
public def premises (scope : Scope) (observed : Observations Scope Selection Citation) : Set (Premise Selection) :=
  Prod.fst '' reportsAt scope observed

/-- A projected premise still has a citation in the exact requested scope. -/
public theorem mem_premises_iff (scope : Scope) (observed : Observations Scope Selection Citation)
    (premise : Premise Selection) :
    premise ∈ premises scope observed ↔ ∃ citation, (scope, premise, citation) ∈ observed := by
  simp only [premises, Set.mem_image]
  constructor
  · rintro ⟨⟨_, citation⟩, accepted, rfl⟩
    exact ⟨citation, accepted⟩
  · rintro ⟨citation, accepted⟩
    exact ⟨(premise, citation), accepted, rfl⟩

/-- Interpret a policy using the cited premises of one exact request. -/
public def judgments (policy : Policy Selection) (scope : Scope) : Demand (Scope × (Premise Selection × Citation)) Verdict :=
  fun observed => Demand.ofSupports policy (premises scope observed)

/-- Selecting the scope retains the original citations and commutes with
combining observations, even if either batch alone yields no verdict. -/
public theorem reportsAt_union (scope : Scope) (left right : Observations Scope Selection Citation) :
    reportsAt scope (left ∪ right) = reportsAt scope left ∪ reportsAt scope right := by
  ext report
  simp only [reportsAt, Set.mem_union, Set.mem_ofPred_eq]

/-- Two batches contribute exactly their combined premises in one scope. -/
public theorem premises_union (scope : Scope) (left right : Observations Scope Selection Citation) :
    premises scope (left ∪ right) = premises scope left ∪ premises scope right := by
  simp only [premises, reportsAt_union, Set.image_union]

/-- Interpreting an observed batch before the next batch is the residual
demand supplied with that first batch's premises. -/
public theorem judgments_union (policy : Policy Selection) (scope : Scope)
    (left right : Observations Scope Selection Citation) :
    judgments policy scope (left ∪ right) =
      Demand.residual (Demand.ofSupports policy) (premises scope left) (premises scope right) := by
  simp only [judgments, premises_union, Demand.residual_apply]

/-- Receiving more accepted observations preserves each justified verdict. -/
public theorem judgments_mono (policy : Policy Selection) (scope : Scope) :
    Monotone (judgments (Citation := Citation) policy scope) := by
  intro before after includes
  apply Demand.ofSupports_mono
  unfold premises
  exact Set.image_mono (fun _ report => includes report)

/-- Present the current aggregate answer. A compatible observation gives at
most one conclusive verdict. Pending means neither verdict has support yet. -/
public noncomputable def status (justified : Set Verdict) : Status := by
  classical
  exact if Verdict.succeeded ∈ justified then
    if Verdict.failed ∈ justified then .inconsistent else .succeeded
  else if Verdict.failed ∈ justified then .failed else .pending

/-- An unresolved verdict supplies neither a success nor a definite failure. -/
public theorem status_pending_iff (justified : Set Verdict) :
    status justified = .pending ↔ Verdict.succeeded ∉ justified ∧ Verdict.failed ∉ justified := by
  classical
  by_cases success : Verdict.succeeded ∈ justified <;>
    by_cases failure : Verdict.failed ∈ justified <;> simp [status, success, failure]

/-- A fixed finite selection passes after discovery is accounted for and
every selection is satisfied. A definite discovery failure or a single
definitively impossible required selection witnesses failure. -/
public def allRequired [DecidableEq Selection] (required : Finset Selection) : Policy Selection
  | .succeeded => {insert .accounted (required.image Premise.satisfied)}
  | .failed => {support | support = {.discoveryFailed} ∨ ∃ selection ∈ required, support = {.impossible selection}}

/-- Successful accounting and a witnessed result for every required item are
jointly necessary and sufficient for an all-required success. -/
public theorem allRequired_succeeded_iff [DecidableEq Selection] (required : Finset Selection)
    (facts : Set (Premise Selection)) :
    Verdict.succeeded ∈ Demand.ofSupports (allRequired required) facts ↔
      Premise.accounted ∈ facts ∧ ∀ selection ∈ required, Premise.satisfied selection ∈ facts := by
  rw [Demand.mem_ofSupports]
  change (∃ support ∈ ({insert Premise.accounted (required.image Premise.satisfied)} : Set _),
    (↑support : Set _) ⊆ facts) ↔ _
  constructor
  · rintro ⟨support, rfl, accepted⟩
    exact ⟨accepted (Finset.mem_insert_self _ _), fun _ member =>
      accepted (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ member))⟩
  · rintro ⟨accounted, all⟩
    refine ⟨_, rfl, ?_⟩
    intro premise belongs
    rcases Finset.mem_insert.mp belongs with rfl | belongs
    · exact accounted
    · obtain ⟨selection, member, rfl⟩ := Finset.mem_image.mp belongs
      exact all selection member

/-- An all-required failure needs a definite discovery failure or an
explicit impossibility at a required selection. -/
public theorem allRequired_failed_iff [DecidableEq Selection] (required : Finset Selection)
    (facts : Set (Premise Selection)) :
    Verdict.failed ∈ Demand.ofSupports (allRequired required) facts ↔
      Premise.discoveryFailed ∈ facts ∨ ∃ selection ∈ required, Premise.impossible selection ∈ facts := by
  rw [Demand.mem_ofSupports]
  change (∃ support : Finset (Premise Selection), (support = {Premise.discoveryFailed} ∨
    ∃ selection ∈ required, support = {Premise.impossible selection}) ∧ (↑support : Set _) ⊆ facts) ↔ _
  constructor
  · rintro ⟨_, rfl | ⟨selection, requiredItem, rfl⟩, accepted⟩
    · exact Or.inl (accepted (Finset.mem_singleton.mpr rfl))
    · exact Or.inr ⟨selection, requiredItem, accepted (Finset.mem_singleton.mpr rfl)⟩
  · rintro (failed | ⟨selection, requiredItem, impossible⟩)
    · exact ⟨_, Or.inl rfl, fun _ member => Finset.mem_singleton.mp member ▸ failed⟩
    · exact ⟨_, Or.inr ⟨selection, requiredItem, rfl⟩,
        fun _ member => Finset.mem_singleton.mp member ▸ impossible⟩

/-- For all-required policy a verdict about the union of requirements is
conjunction of each constituent success, using the same accountable scope. -/
public theorem allRequired_success_union [DecidableEq Selection] (left right : Finset Selection)
    (facts : Set (Premise Selection)) :
    Verdict.succeeded ∈ Demand.ofSupports (allRequired (left ∪ right)) facts ↔
      Verdict.succeeded ∈ Demand.ofSupports (allRequired left) facts ∧
      Verdict.succeeded ∈ Demand.ofSupports (allRequired right) facts := by
  simp only [allRequired_succeeded_iff]
  exact ⟨fun ⟨accounted, both⟩ => ⟨⟨accounted, fun item member => both item (Finset.mem_union_left _ member)⟩,
      accounted, fun item member => both item (Finset.mem_union_right _ member)⟩,
    fun ⟨⟨accounted, first⟩, _, second⟩ =>
      ⟨accounted, fun item member => (Finset.mem_union.mp member).elim (first item) (second item)⟩⟩

/-- Incompatible judgments for this policy require incompatible premises
about discovery or about the same required selection. -/
public theorem allRequired_conflict_iff [DecidableEq Selection] (required : Finset Selection)
    (facts : Set (Premise Selection)) :
    status (Demand.ofSupports (allRequired required) facts) = .inconsistent ↔
      (Premise.accounted ∈ facts ∧ ∀ selection ∈ required, Premise.satisfied selection ∈ facts) ∧
      (Premise.discoveryFailed ∈ facts ∨ ∃ selection ∈ required, Premise.impossible selection ∈ facts) := by
  classical
  simp only [← allRequired_succeeded_iff, ← allRequired_failed_iff]
  by_cases success : Verdict.succeeded ∈ Demand.ofSupports (allRequired required) facts <;>
    by_cases failure : Verdict.failed ∈ Demand.ofSupports (allRequired required) facts <;>
      simp [status, success, failure]

/-- While discovery accounting and definite failures are absent, accepted
successes remain visible and the all-required aggregate is pending. -/
public theorem allRequired_pending_of_open [DecidableEq Selection] (required : Finset Selection)
    (facts : Set (Premise Selection)) (unaccounted : Premise.accounted ∉ facts)
    (discoveryUnrefuted : Premise.discoveryFailed ∉ facts)
    (unrefuted : ∀ selection ∈ required, Premise.impossible selection ∉ facts) :
    status (Demand.ofSupports (allRequired required) facts) = .pending := by
  rw [status_pending_iff, allRequired_succeeded_iff, allRequired_failed_iff]
  exact ⟨fun success => unaccounted success.1, fun failure =>
    failure.elim discoveryUnrefuted fun ⟨selection, requiredItem, impossible⟩ =>
      unrefuted selection requiredItem impossible⟩

/-- Two incomplete observations can together justify success. Keeping only
each batch's pending status loses the accepted positive and its citation. -/
public theorem pending_batches_can_complete :
    let selected : Finset Unit := {()}
    let early : Observations Unit Unit Bool := {((), Premise.satisfied (), true)}
    let closed : Observations Unit Unit Bool := {((), Premise.accounted, false)}
    (Premise.satisfied (), true) ∈ reportsAt () early ∧
      status (judgments (allRequired selected) () early) = .pending ∧
      status (judgments (allRequired selected) () closed) = .pending ∧
      Verdict.succeeded ∈ judgments (allRequired selected) () (early ∪ closed) := by
  simp [reportsAt, judgments, status_pending_iff, allRequired_succeeded_iff, allRequired_failed_iff,
    mem_premises_iff]

/-- Pooling observations across scopes would certify work that its own
request still has no evidence for. The foreign output can have the same name. -/
public theorem removing_scope_changes_judgment :
    let selected : Finset Unit := {()}
    let observed : Observations Bool Unit Unit :=
      {(false, Premise.accounted, ()), (true, Premise.satisfied (), ())}
    status (judgments (allRequired selected) false observed) = .pending ∧
      Verdict.succeeded ∈ Demand.ofSupports (allRequired selected)
        {premise | ∃ scope, premise ∈ premises scope observed} := by
  simp [judgments, status_pending_iff, allRequired_succeeded_iff, allRequired_failed_iff,
    mem_premises_iff]

end Hydra.JobsetObservation
