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

end Hydra.Scheduler.BudgetSelection
