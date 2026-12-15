module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Check a finite proposal against one snapshot of prerequisite facts and one
additive work budget. Give each task a key at the destination and accounting
scope where it is charged once. The check leaves the objective, estimation
policy, execution order, and current worker capacity to the caller. -/

namespace Hydra.Scheduler.BudgetSelection

variable {Task : Type*}

/-- Each proposed task has a known prerequisite set, and the proposal contains
every member of that set. A missing row leaves the prerequisites unknown. -/
public def Closed (prerequisites : Task → Option (Finset Task)) (plan : Finset Task) : Prop :=
  ∀ task ∈ plan, match prerequisites task with
    | none => False
    | some needs => needs ⊆ plan

/-- Extended naturals represent finite estimates and unknown estimates. An
unknown estimate gives an unknown total, which cannot meet a finite budget. -/
public def estimatedWork (estimate : Task → WithTop ℕ) (plan : Finset Task) : WithTop ℕ :=
  ∑ task ∈ plan, estimate task

/-- A plan accounts for the required tasks and their prerequisites within the
given estimated-work budget. -/
public def Fits (prerequisites : Task → Option (Finset Task)) (estimate : Task → WithTop ℕ)
    (budget : ℕ) (required plan : Finset Task) : Prop :=
  required ⊆ plan ∧ Closed prerequisites plan ∧ estimatedWork estimate plan ≤ ↑budget

private instance [DecidableEq Task] (prerequisites : Task → Option (Finset Task))
    (plan : Finset Task) : Decidable (Closed prerequisites plan) := by
  unfold Closed
  exact @Finset.decidableDforallFinset _ plan _ fun task _ => by
    cases prerequisites task <;> infer_instance

private instance [DecidableEq Task] (prerequisites : Task → Option (Finset Task))
    (estimate : Task → WithTop ℕ) (budget : ℕ) (required plan : Finset Task) :
    Decidable (Fits prerequisites estimate budget required plan) := by
  unfold Fits
  infer_instance

/-- Check the finite set returned by a planner using the supplied snapshot. -/
public def check [DecidableEq Task] (prerequisites : Task → Option (Finset Task))
    (estimate : Task → WithTop ℕ) (budget : ℕ) (required plan : Finset Task) : Bool :=
  decide (Fits prerequisites estimate budget required plan)

@[simp]
public theorem check_eq_true_iff [DecidableEq Task] (prerequisites : Task → Option (Finset Task))
    (estimate : Task → WithTop ℕ) (budget : ℕ) (required plan : Finset Task) :
    check prerequisites estimate budget required plan = true ↔
      Fits prerequisites estimate budget required plan :=
  decide_eq_true_iff

/-- A closed plan contains every prerequisite reached by following any finite
chain of known prerequisite edges from one of its tasks. -/
public theorem Closed.mem_of_prerequisite_chain {prerequisites : Task → Option (Finset Task)}
    {plan : Finset Task} (closed : Closed prerequisites plan) {task prerequisite : Task}
    (included : task ∈ plan) (chain : Relation.ReflTransGen
      (fun dependent dependency => ∃ needs, prerequisites dependent = some needs ∧ dependency ∈ needs)
      task prerequisite) : prerequisite ∈ plan := by
  induction chain with
  | refl => exact included
  | tail _ edge inPlan =>
    obtain ⟨needs, row, inNeeds⟩ := edge
    have subset := closed _ inPlan
    rw [row] at subset
    exact subset inNeeds

/-- The union of closed plans is closed under the same prerequisite facts. -/
public theorem Closed.union [DecidableEq Task] {prerequisites : Task → Option (Finset Task)}
    {left right : Finset Task} (leftClosed : Closed prerequisites left)
    (rightClosed : Closed prerequisites right) : Closed prerequisites (left ∪ right) := by
  intro task inUnion
  rcases Finset.mem_union.mp inUnion with inLeft | inRight
  · have covered := leftClosed task inLeft
    cases row : prerequisites task <;> rw [row] at covered
    · exact covered
    · exact covered.trans Finset.subset_union_left
  · have covered := rightClosed task inRight
    cases row : prerequisites task <;> rw [row] at covered
    · exact covered
    · exact covered.trans Finset.subset_union_right

/-- A shared physical prerequisite contributes once to the combined plan.
Separate totals count the intersection twice. -/
public theorem estimatedWork_union_add_inter [DecidableEq Task] (estimate : Task → WithTop ℕ)
    (left right : Finset Task) :
    estimatedWork estimate (left ∪ right) + estimatedWork estimate (left ∩ right) =
      estimatedWork estimate left + estimatedWork estimate right :=
  Finset.sum_union_inter

/-- Every task in a plan meeting a finite budget has a finite estimate. -/
public theorem Fits.finite_estimate {prerequisites : Task → Option (Finset Task)}
    {estimate : Task → WithTop ℕ} {budget : ℕ} {required plan : Finset Task}
    (fits : Fits prerequisites estimate budget required plan) {task : Task} (included : task ∈ plan) :
    estimate task ≠ ⊤ := by
  have bounded := fits.2.2
  have finite : estimatedWork estimate plan ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top bounded
  exact WithTop.sum_ne_top.mp finite task included

/-- Given one plan that fits, the tasks reached from the requirements form
the least closed plan containing them. It minimizes estimated work, though
adding a zero-cost task may tie. This does not choose an execution order. -/
public theorem Fits.least_closure {prerequisites : Task → Option (Finset Task)}
    {estimate : Task → WithTop ℕ} {budget : ℕ} {required plan : Finset Task}
    (fits : Fits prerequisites estimate budget required plan) :
    let reached := fun task => ∃ root ∈ required, Relation.ReflTransGen
      (fun dependent dependency => ∃ needs, prerequisites dependent = some needs ∧
        dependency ∈ needs) root task
    ∃ core : Finset Task, (∀ task, task ∈ core ↔ reached task) ∧
      Fits prerequisites estimate budget required core ∧
      ∀ other, required ⊆ other → Closed prerequisites other →
        core ⊆ other ∧ estimatedWork estimate core ≤ estimatedWork estimate other := by
  classical
  intro reached
  let core := plan.filter reached
  have included (other : Finset Task) (contains : required ⊆ other)
      (closed : Closed prerequisites other) {task} (path : reached task) : task ∈ other := by
    obtain ⟨root, member, chain⟩ := path
    exact closed.mem_of_prerequisite_chain (contains member) chain
  have exactCore (task) : task ∈ core ↔ reached task :=
    ⟨fun h => (Finset.mem_filter.mp h).2,
      fun path => Finset.mem_filter.mpr ⟨included plan fits.1 fits.2.1 path, path⟩⟩
  have least (other : Finset Task) (contains : required ⊆ other)
      (closed : Closed prerequisites other) :
      core ⊆ other ∧ estimatedWork estimate core ≤ estimatedWork estimate other := by
    have sub : core ⊆ other := fun task h => included other contains closed ((exactCore task).mp h)
    exact ⟨sub, Finset.sum_le_sum_of_subset sub⟩
  refine ⟨core, exactCore, ⟨?_, ?_, (least plan fits.1 fits.2.1).2.trans fits.2.2⟩, least⟩
  · exact fun task h => (exactCore task).mpr ⟨task, h, .refl⟩
  intro task member
  have known := fits.2.1 task (Finset.mem_filter.mp member).1
  obtain ⟨root, requiredRoot, chain⟩ := (exactCore task).mp member
  cases row : prerequisites task with
  | none =>
    rw [row] at known
    exact known
  | some needs =>
    exact fun dependency h => (exactCore dependency).mpr
      ⟨root, requiredRoot, chain.tail ⟨needs, row, h⟩⟩

/-- Two required tasks share a one-unit prerequisite. Their joint plan costs
three units, although each separate plan costs two. Omitting the prerequisite
passes a scalar budget comparison and fails the full check. -/
public theorem shared_prerequisite_example :
    let prerequisites (task : Fin 3) : Option (Finset (Fin 3)) :=
      some (if task = 2 then ∅ else {2})
    let estimate (_ : Fin 3) : WithTop ℕ := 1
    check prerequisites estimate 3 {0, 1} {0, 1, 2} = true ∧
      estimatedWork estimate ({0, 2} : Finset (Fin 3)) +
        estimatedWork estimate {1, 2} = 4 ∧
      estimatedWork estimate {0, 1} ≤ 3 ∧
      check prerequisites estimate 3 {0, 1} {0, 1} = false := by
  decide

end Hydra.Scheduler.BudgetSelection
