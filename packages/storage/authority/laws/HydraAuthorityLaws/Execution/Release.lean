module

public import HydraSemantics.FiniteSupport
public import Mathlib.Data.Set.Function

/-! # Observing a jobset invocation and fixed release contexts
Aggregate judgments use evidence attributed to one accepted request scope, and
fixed release contexts select one answer per required member before supplying
alternatives. -/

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
    Set (Premise Selection × Citation) := {report | (scope, report) ∈ observed}

/-- Determine which premises have a citation in the given scope. The full
scoped observations remain available to consumers of individual results. -/
public def premises (scope : Scope) (observed : Observations Scope Selection Citation) : Set (Premise Selection) :=
  Prod.fst '' reportsAt scope observed

/-- Interpret a policy using the cited premises of one exact request. -/
public def judgments (policy : Policy Selection) (scope : Scope) : Demand (Scope × (Premise Selection × Citation)) Verdict :=
  fun observed => Demand.ofSupports policy (premises scope observed)

/-- Present the current aggregate answer. A compatible observation gives at
most one conclusive verdict. Pending means neither verdict has support yet. -/
public noncomputable def status (justified : Set Verdict) : Status := by
  classical exact if Verdict.succeeded ∈ justified then
    if Verdict.failed ∈ justified then .inconsistent else .succeeded
  else if Verdict.failed ∈ justified then .failed else .pending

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
  change (∃ support ∈ ({insert Premise.accounted (required.image Premise.satisfied)} : Set _), (↑support : Set _) ⊆ facts) ↔ _
  simp [Set.subset_def]
/-- An all-required failure needs a definite discovery failure or an
explicit impossibility at a required selection. -/
private theorem allRequired_failed_iff [DecidableEq Selection] (required : Finset Selection)
    (facts : Set (Premise Selection)) :
    Verdict.failed ∈ Demand.ofSupports (allRequired required) facts ↔
      Premise.discoveryFailed ∈ facts ∨ ∃ selection ∈ required, Premise.impossible selection ∈ facts := by
  rw [Demand.mem_ofSupports]
  change (∃ support : Finset (Premise Selection), (support = {Premise.discoveryFailed} ∨
    ∃ selection ∈ required, support = {Premise.impossible selection}) ∧ (↑support : Set _) ⊆ facts) ↔ _
  exact ⟨fun ⟨_, h, a⟩ => h.elim (fun e => .inl (by simpa [e] using a)) fun ⟨s, m, e⟩ => .inr ⟨s, m, by simpa [e] using a⟩,
    fun h => h.elim (fun d => ⟨_, .inl rfl, by simpa⟩) fun ⟨s, m, i⟩ => ⟨_, .inr ⟨s, m, rfl⟩, by simpa⟩⟩
/-- For all-required policy a verdict about the union of requirements is
conjunction of each constituent success, using the same accountable scope. -/
public theorem allRequired_success_union [DecidableEq Selection] (left right : Finset Selection)
    (facts : Set (Premise Selection)) :
    Verdict.succeeded ∈ Demand.ofSupports (allRequired (left ∪ right)) facts ↔
      Verdict.succeeded ∈ Demand.ofSupports (allRequired left) facts ∧
      Verdict.succeeded ∈ Demand.ofSupports (allRequired right) facts := by
  simp only [allRequired_succeeded_iff, Finset.mem_union]
  exact ⟨fun ⟨a, h⟩ => ⟨⟨a, fun _ m => h _ (.inl m)⟩, a, fun _ m => h _ (.inr m)⟩,
    fun ⟨⟨a, l⟩, _, r⟩ => ⟨a, fun _ m => m.elim (l _) (r _)⟩⟩
/-- Incompatible judgments for this policy require incompatible premises
about discovery or about the same required selection. -/
public theorem allRequired_conflict_iff [DecidableEq Selection] (required : Finset Selection)
    (facts : Set (Premise Selection)) :
    status (Demand.ofSupports (allRequired required) facts) = .inconsistent ↔
      (Premise.accounted ∈ facts ∧ ∀ selection ∈ required, Premise.satisfied selection ∈ facts) ∧
      (Premise.discoveryFailed ∈ facts ∨ ∃ selection ∈ required, Premise.impossible selection ∈ facts) := by
  classical simp only [← allRequired_succeeded_iff, ← allRequired_failed_iff]
  by_cases s : Verdict.succeeded ∈ Demand.ofSupports (allRequired required) facts <;>
    by_cases f : Verdict.failed ∈ Demand.ofSupports (allRequired required) facts <;> simp [status, s, f]

end Hydra.JobsetObservation

namespace Hydra.Release

open JobsetObservation

variable {Name : Type*} {Answer : Name → Type*}

/-- Evidence interpreted within one context. A definite negative can
contradict positive evidence. An empty result set alone is inconclusive. -/
public structure View (Answer : Name → Type*) where
  /-- The inventory of requirements has been accounted for. -/
  accounted : Finset Name → Prop
  /-- Discovery definitely failed under this policy. -/
  failed : Prop
  /-- The policy rules out a result for these members. -/
  impossible : Set Name
  /-- All accepted alternatives per member in this context. -/
  results : (n : Name) → Set (Answer n)

/-- Forget the answers only when projecting the CI verdict. -/
public def View.premises (v : View Answer) (required : Finset Name) : Set (Premise Name) :=
  {p | match p with
    | .accounted => v.accounted required
    | .discoveryFailed => v.failed
    | .satisfied n => (v.results n).Nonempty
    | .impossible n => n ∈ v.impossible}

/-- A discovery failure or one definite negative about a required member. -/
public def View.blocked (v : View Answer) (required : Finset Name) : Prop :=
  v.failed ∨ ∃ n ∈ required, n ∈ v.impossible

/-- Exact answers for the whole inventory, free of contradictory evidence. -/
public def View.eligible (v : View Answer) (required : Finset Name) : Set ((n : required) → Answer n.val) :=
  {chosen | v.accounted required ∧ ¬ v.blocked required ∧ ∀ n, chosen n ∈ v.results n.val}

/-- Pool only observations interpreted in the same context. -/
public def View.merge (a b : View Answer) : View Answer :=
  ⟨fun required => a.accounted required ∨ b.accounted required, a.failed ∨ b.failed, a.impossible ∪ b.impossible,
    fun n => a.results n ∪ b.results n⟩

/-- A previously eligible selection survives more evidence exactly when
the second batch supplies no definite negative for this inventory. -/
public theorem View.eligible_merge_iff (a b : View Answer) (required : Finset Name)
    {chosen : (n : required) → Answer n.val} (prior : chosen ∈ a.eligible required) :
    chosen ∈ (a.merge b).eligible required ↔ ¬ b.blocked required := by
  have blockedMerge : (a.merge b).blocked required ↔ a.blocked required ∨ b.blocked required := by
    simp only [blocked, merge, Set.mem_union]; grind
  exact ⟨fun h no => h.2.1 (blockedMerge.mpr (.inr no)),
    fun no => ⟨.inl prior.1, fun h => (blockedMerge.mp h).elim prior.2.1 no, fun n => .inl (prior.2.2 n)⟩⟩

/-- Check all claims, including the actual answers, against one reference
context. A partial batch need not exhaust the reference's evidence. -/
public def View.SupportedBy (v reference : View Answer) : Prop :=
  (∀ required, v.accounted required → reference.accounted required) ∧
    (v.failed → reference.failed) ∧ v.impossible ⊆ reference.impossible ∧ ∀ n, v.results n ⊆ reference.results n

/-- A shared reference is essential. Different references for the two
batches do not justify interpreting the merged answers together. -/
public theorem View.merge_supportedBy_iff (a b reference : View Answer) :
    (a.merge b).SupportedBy reference ↔ a.SupportedBy reference ∧ b.SupportedBy reference := by
  simp only [SupportedBy, merge, Set.union_subset_iff]; grind
/-- Sound positive claims alone cannot exclude a contradiction in the
reference. Checking its negatives suffices for the same concrete release. -/
public theorem View.SupportedBy.eligible_iff {v reference : View Answer}
    (supports : v.SupportedBy reference) (required : Finset Name)
    {chosen : (n : required) → Answer n.val} (prior : chosen ∈ v.eligible required) :
    chosen ∈ reference.eligible required ↔ ¬ reference.blocked required :=
  ⟨fun h => h.2.1, fun no => ⟨supports.1 _ prior.1, no, fun n => supports.2.2.2 _ (prior.2.2 n)⟩⟩

variable [DecidableEq Name]

/-- Display all four outcomes, exposing conflicting support. -/
public noncomputable def View.display (v : View Answer) (required : Finset Name) : Status :=
  status (Demand.ofSupports (allRequired required) (v.premises required))

/-- The aggregate displays success exactly when actual results can be
selected for every constituent without a conflicting failure. -/
public theorem View.display_succeeded_iff (v : View Answer) (required : Finset Name) :
    v.display required = .succeeded ↔ (v.eligible required).Nonempty := by
  classical simp only [display, status, allRequired_succeeded_iff, allRequired_failed_iff]
  split
  · next yes =>
    have members : ∀ n : required, (v.results n.val).Nonempty := fun n => yes.2 n.val n.property
    split
    · next no => exact ⟨by simp, fun ⟨_, h⟩ => (h.2.1 no).elim⟩
    · next good => exact ⟨fun _ => ⟨fun n => (members n).choose, yes.1, good, fun n => (members n).choose_spec⟩, fun _ => rfl⟩
  · next missing =>
    refine ⟨by split <;> simp, fun ⟨chosen, ok, _, used⟩ => (missing ⟨ok, fun n hn => ⟨chosen ⟨n, hn⟩, used ⟨n, hn⟩⟩⟩).elim⟩

variable {Context Rank : Type*} [Preorder Rank]

/-- A current query retains all selections at the greatest eligible
rank. There need not be any such rank in a preorder. -/
public def current (views : Context → View Answer) (rank : Context → Rank)
    (required : Finset Name) (context : Context) : Set ((n : required) → Answer n.val) :=
  {chosen | chosen ∈ (views context).eligible required ∧
    ∀ other, ((views other).eligible required).Nonempty → rank other ≤ rank context}

end Hydra.Release
