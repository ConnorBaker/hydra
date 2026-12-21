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

/-- A projected premise still has a citation in the exact requested scope. -/
public theorem mem_premises_iff (scope : Scope) (observed : Observations Scope Selection Citation)
    (premise : Premise Selection) :
    premise ∈ premises scope observed ↔ ∃ citation, (scope, premise, citation) ∈ observed := by
  simp [premises, reportsAt]

/-- Interpret a policy using the cited premises of one exact request. -/
public def judgments (policy : Policy Selection) (scope : Scope) : Demand (Scope × (Premise Selection × Citation)) Verdict :=
  fun observed => Demand.ofSupports policy (premises scope observed)

/-- Selecting the scope retains the original citations and commutes with
combining observations, even if either batch alone yields no verdict. -/
public theorem reportsAt_union (scope : Scope) (left right : Observations Scope Selection Citation) :
    reportsAt scope (left ∪ right) = reportsAt scope left ∪ reportsAt scope right := by ext; simp [reportsAt]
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
    Monotone (judgments (Citation := Citation) policy scope) :=
  fun _ _ includes => Demand.ofSupports_mono _ (Set.image_mono fun _ r => includes r)

/-- Present the current aggregate answer. A compatible observation gives at
most one conclusive verdict. Pending means neither verdict has support yet. -/
public noncomputable def status (justified : Set Verdict) : Status := by
  classical exact if Verdict.succeeded ∈ justified then
    if Verdict.failed ∈ justified then .inconsistent else .succeeded
  else if Verdict.failed ∈ justified then .failed else .pending

/-- An unresolved verdict supplies neither a success nor a definite failure. -/
public theorem status_pending_iff (justified : Set Verdict) :
    status justified = .pending ↔ Verdict.succeeded ∉ justified ∧ Verdict.failed ∉ justified := by
  classical by_cases s : Verdict.succeeded ∈ justified <;> by_cases f : Verdict.failed ∈ justified <;> simp [status, s, f]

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
public theorem allRequired_failed_iff [DecidableEq Selection] (required : Finset Selection)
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
/-- While discovery accounting and definite failures are absent, accepted
successes remain visible and the all-required aggregate is pending. -/
public theorem allRequired_pending_of_open [DecidableEq Selection] (required : Finset Selection)
    (facts : Set (Premise Selection)) (unaccounted : Premise.accounted ∉ facts)
    (discoveryUnrefuted : Premise.discoveryFailed ∉ facts)
    (unrefuted : ∀ selection ∈ required, Premise.impossible selection ∉ facts) :
    status (Demand.ofSupports (allRequired required) facts) = .pending := by
  rw [status_pending_iff, allRequired_succeeded_iff, allRequired_failed_iff]
  exact ⟨fun s => unaccounted s.1, fun f => f.elim discoveryUnrefuted fun ⟨s, m, i⟩ => unrefuted s m i⟩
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
  simp [reportsAt, judgments, status_pending_iff, allRequired_succeeded_iff, allRequired_failed_iff, mem_premises_iff]
/-- Pooling observations across scopes would certify work that its own
request still has no evidence for. The foreign output can have the same name. -/
public theorem removing_scope_changes_judgment :
    let selected : Finset Unit := {()}
    let observed : Observations Bool Unit Unit := {(false, Premise.accounted, ()), (true, Premise.satisfied (), ())}
    status (judgments (allRequired selected) false observed) = .pending ∧
      Verdict.succeeded ∈ Demand.ofSupports (allRequired selected)
        {premise | ∃ scope, premise ∈ premises scope observed} := by
  simp [judgments, status_pending_iff, allRequired_succeeded_iff, allRequired_failed_iff, mem_premises_iff]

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

/-- Every projected premise still comes from one of the batches. -/
public theorem View.premises_merge (a b : View Answer) (required : Finset Name) :
    (a.merge b).premises required = a.premises required ∪ b.premises required := by
  ext p; cases p <;> simp [premises, merge, Set.union_nonempty]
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
/-- Missing inventory evidence and no definite failure leave the verdict open. -/
public theorem View.pending_of_open (v : View Answer) (required : Finset Name)
    (openInventory : ¬ v.accounted required) (possible : ¬ v.blocked required) :
    v.display required = .pending := by
  rw [display, status_pending_iff, allRequired_succeeded_iff, allRequired_failed_iff]
  exact ⟨fun h => openInventory h.1, possible⟩
/-- One early result cannot justify dropping the second requirement.
A later fatal diagnostic can determine failure while the result remains. -/
public theorem omitted_member :
    let v : View (fun _ : Bool => Unit) := ⟨fun _ => True, False, ∅, fun n => {_u | n = false}⟩
    let required : Finset Bool := {false, true}
    v.display {false} = .succeeded ∧ v.display required = .pending ∧
      { v with accounted := fun r => r = required }.display {false} = .pending ∧
      { v with failed := True }.display required = .failed ∧ { v with failed := True }.display {false} = .inconsistent := by
  classical simp [View.display, status, allRequired_succeeded_iff, allRequired_failed_iff, View.premises, Set.Nonempty]; decide
/-- Each cut admits a different member. Pooling across these cuts would
produce a release for which neither cut supplies the selected results. -/
public theorem incompatible_cuts :
    let atCut := fun cut : Bool => (⟨fun _ => True, False, ∅, fun n => {_u | n = cut}⟩ : View (fun _ : Bool => Unit))
    let required : Finset Bool := {false, true}
    (∀ cut, (atCut cut).display required = .pending) ∧ ((atCut false).merge (atCut true)).display required = .succeeded := by
  classical simp [View.display, status, allRequired_succeeded_iff, allRequired_failed_iff,
    View.premises, View.merge, Set.Nonempty, Bool.forall_bool]

variable {Context Rank : Type*} [Preorder Rank]

/-- A current query retains all selections at the greatest eligible
rank. There need not be any such rank in a preorder. -/
public def current (views : Context → View Answer) (rank : Context → Rank)
    (required : Finset Name) (context : Context) : Set ((n : required) → Answer n.val) :=
  {chosen | chosen ∈ (views context).eligible required ∧
    ∀ other, ((views other).eligible required).Nonempty → rank other ≤ rank context}

/-- The greatest rank is compared only against successful contexts.
Distinct ties remain current, without combining their selections. -/
public theorem current_nonempty_iff (views : Context → View Answer) (rank : Context → Rank)
    (required : Finset Name) (context : Context) :
    (current views rank required context).Nonempty ↔
      (views context).display required = .succeeded ∧
      ∀ other, (views other).display required = .succeeded → rank other ≤ rank context := by
  simp only [View.display_succeeded_iff]
  exact ⟨fun ⟨c, m, g⟩ => ⟨⟨c, m⟩, g⟩, fun ⟨⟨c, m⟩, g⟩ => ⟨c, m, g⟩⟩

end Hydra.Release
