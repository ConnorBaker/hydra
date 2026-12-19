module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Data.Finset.BooleanAlgebra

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

end Hydra.Scheduler.BudgetSelection
