module

public import HydraAuthorityLaws.JobsetObservation
import all HydraAuthorityLaws.JobsetObservation

/-! A fixed release context determines the source, policy and destination
observation. An eligible release retains one answer per required member.
Policies with cross-member constraints must fix their shared witness in
that context before supplying alternatives for individual members. -/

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
public def View.eligible (v : View Answer) (required : Finset Name) :
    Set ((n : required) → Answer n.val) :=
  {chosen | v.accounted required ∧ ¬ v.blocked required ∧ ∀ n, chosen n ∈ v.results n.val}

/-- Pool only observations interpreted in the same context. -/
public def View.merge (a b : View Answer) : View Answer :=
  ⟨fun required => a.accounted required ∨ b.accounted required, a.failed ∨ b.failed, a.impossible ∪ b.impossible,
    fun n => a.results n ∪ b.results n⟩

/-- Every projected premise still comes from one of the batches. -/
public theorem View.premises_merge (a b : View Answer) (required : Finset Name) :
    (a.merge b).premises required = a.premises required ∪ b.premises required := by
  ext p
  cases p <;> simp [premises, merge, Set.union_nonempty]

/-- A previously eligible selection survives more evidence exactly when
the second batch supplies no definite negative for this inventory. -/
public theorem View.eligible_merge_iff (a b : View Answer) (required : Finset Name)
    {chosen : (n : required) → Answer n.val} (prior : chosen ∈ a.eligible required) :
    chosen ∈ (a.merge b).eligible required ↔ ¬ b.blocked required := by
  have blockedMerge : (a.merge b).blocked required ↔ a.blocked required ∨ b.blocked required := by
    simp only [blocked, merge, Set.mem_union]
    grind
  exact ⟨fun h no => h.2.1 (blockedMerge.mpr (.inr no)),
    fun no => ⟨.inl prior.1, fun h => (blockedMerge.mp h).elim prior.2.1 no,
      fun n => .inl (prior.2.2 n)⟩⟩

/-- Check all claims, including the actual answers, against one reference
context. A partial batch need not exhaust the reference's evidence. -/
public def View.SupportedBy (v reference : View Answer) : Prop :=
  (∀ required, v.accounted required → reference.accounted required) ∧
    (v.failed → reference.failed) ∧ v.impossible ⊆ reference.impossible ∧
    ∀ n, v.results n ⊆ reference.results n

/-- A shared reference is essential. Different references for the two
batches do not justify interpreting the merged answers together. -/
public theorem View.merge_supportedBy_iff (a b reference : View Answer) :
    (a.merge b).SupportedBy reference ↔
      a.SupportedBy reference ∧ b.SupportedBy reference := by
  simp only [SupportedBy, merge, Set.union_subset_iff]
  grind

/-- Sound positive claims alone cannot exclude a contradiction in the
reference. Checking its negatives suffices for the same concrete release. -/
public theorem View.SupportedBy.eligible_iff {v reference : View Answer}
    (supports : v.SupportedBy reference) (required : Finset Name)
    {chosen : (n : required) → Answer n.val} (prior : chosen ∈ v.eligible required) :
    chosen ∈ reference.eligible required ↔ ¬ reference.blocked required :=
  ⟨fun h => h.2.1, fun no =>
    ⟨supports.1 _ prior.1, no, fun n => supports.2.2.2 _ (prior.2.2 n)⟩⟩

variable [DecidableEq Name]

/-- Display all four outcomes, exposing conflicting support. -/
public noncomputable def View.display (v : View Answer) (required : Finset Name) : Status :=
  status (Demand.ofSupports (allRequired required) (v.premises required))

/-- The aggregate displays success exactly when actual results can be
selected for every constituent without a conflicting failure. -/
public theorem View.display_succeeded_iff (v : View Answer) (required : Finset Name) :
    v.display required = .succeeded ↔ (v.eligible required).Nonempty := by
  classical
  simp only [display, status, allRequired_succeeded_iff, allRequired_failed_iff]
  split
  · next yes =>
    have members : ∀ n : required, (v.results n.val).Nonempty := fun n => yes.2 n.val n.property
    split
    · next no => exact ⟨by simp, fun ⟨_, h⟩ => (h.2.1 no).elim⟩
    · next good =>
      exact ⟨fun _ => ⟨fun n => (members n).choose, yes.1, good,
        fun n => (members n).choose_spec⟩, fun _ => rfl⟩
  · next missing =>
    refine ⟨?_, fun ⟨chosen, ok, _, used⟩ => ?_⟩
    · split <;> simp
    · exact (missing ⟨ok, fun n hn => ⟨chosen ⟨n, hn⟩, used ⟨n, hn⟩⟩⟩).elim

/-- Missing inventory evidence and no definite failure leave the verdict open. -/
public theorem View.pending_of_open (v : View Answer) (required : Finset Name)
    (openInventory : ¬ v.accounted required) (possible : ¬ v.blocked required) :
    v.display required = .pending := by
  rw [display, status_pending_iff, allRequired_succeeded_iff, allRequired_failed_iff]
  exact ⟨fun h => openInventory h.1, possible⟩

/-- One early result cannot justify dropping the second requirement.
A later fatal diagnostic can determine failure while the result remains. -/
public theorem omitted_member :
    let v : View (fun _ : Bool => Unit) :=
      ⟨fun _ => True, False, ∅, fun n => {_u | n = false}⟩
    let required : Finset Bool := {false, true}
    v.display {false} = .succeeded ∧ v.display required = .pending ∧
      { v with accounted := fun r => r = required }.display {false} = .pending ∧
      { v with failed := True }.display required = .failed ∧
      { v with failed := True }.display {false} = .inconsistent := by
  classical
  simp [View.display, status, allRequired_succeeded_iff, allRequired_failed_iff, View.premises,
    Set.Nonempty]
  decide

/-- Each cut admits a different member. Pooling across these cuts would
produce a release for which neither cut supplies the selected results. -/
public theorem incompatible_cuts :
    let atCut := fun cut : Bool =>
      (⟨fun _ => True, False, ∅, fun n => {_u | n = cut}⟩ : View (fun _ : Bool => Unit))
    let required : Finset Bool := {false, true}
    (∀ cut, (atCut cut).display required = .pending) ∧
      ((atCut false).merge (atCut true)).display required = .succeeded := by
  classical
  simp [View.display, status, allRequired_succeeded_iff, allRequired_failed_iff, View.premises,
    View.merge, Set.Nonempty, Bool.forall_bool]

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
  exact ⟨fun ⟨chosen, member, greatest⟩ => ⟨⟨chosen, member⟩, greatest⟩,
    fun ⟨⟨chosen, member⟩, greatest⟩ => ⟨chosen, member, greatest⟩⟩

end Hydra.Release
