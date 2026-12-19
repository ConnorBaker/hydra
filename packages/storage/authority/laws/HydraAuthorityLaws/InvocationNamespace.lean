module

public import HydraAuthority.InvocationNamespace
public import Mathlib.Order.Fin.Basic
import all HydraAuthority.InvocationNamespace

/-! Monotonicity laws for allocator invocation intervals. -/

namespace Hydra.Evaluation.InvocationNamespace

variable {Allocator : Type*}

/-- Numeric comparisons used for one allocator's pagination preserve the
order of its local ordinals. -/
public theorem disjointIntervals_strictMono {limit : Nat} (start width : Allocator → Nat)
    (fits : ∀ owner, start owner + width owner ≤ limit)
    (separate : (Set.univ : Set Allocator).PairwiseDisjoint fun owner => Set.Ico (start owner) (start owner + width owner))
    (owner : Allocator) : StrictMono fun offset : Fin (width owner) =>
      disjointIntervals start width fits separate ⟨owner, offset⟩ :=
  fun _ _ less => Nat.add_lt_add_left less (start owner)

end Hydra.Evaluation.InvocationNamespace
