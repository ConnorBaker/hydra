module

public import HydraPlacement.BudgetSelection
public import Mathlib.Logic.Relation
import all HydraPlacement.BudgetSelection
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Closure and additivity laws for prerequisite-constrained budget selection. -/

namespace Hydra.Scheduler.BudgetSelection

variable {Task : Type*}

@[simp]
public theorem check_eq_true_iff [DecidableEq Task] (prerequisites : Task → Option (Finset Task))
    (estimate : Task → WithTop ℕ) (budget : ℕ) (required plan : Finset Task) :
    check prerequisites estimate budget required plan = true ↔
      Fits prerequisites estimate budget required plan :=
  decide_eq_true_iff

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

end Hydra.Scheduler.BudgetSelection
