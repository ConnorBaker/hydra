module

public import HydraCompletionApi.Capacity
public import Mathlib.Algebra.Group.Support
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Data.Set.Lattice.Disjoint
import all HydraCompletionApi.Capacity
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Int

/-! Algebraic capacity composition laws and counterexamples. -/

namespace Hydra.Capacity

variable {Allocation Resource Quantity : Type*}

/-- Capacity bounds the total charge of the full allocation set on each resource. -/
public theorem withinCapacity_iff [AddCommMonoid Quantity] [LE Quantity]
    (limit : Resource → Quantity) (charge : Allocation → Resource → Quantity)
    (holds : Finset Allocation) :
    withinCapacity limit charge holds ↔
      ∀ r, (∑ h ∈ holds, charge h r) ≤ limit r :=
  Iff.rfl

/-- A signed headroom check is exactly the capacity test for the held set
after inserting one fresh allocation. -/
public theorem withinCapacity_insert_iff_headroom [DecidableEq Allocation]
    (limit : Resource → ℕ) (charge : Allocation → Resource → ℕ)
    (held : Finset Allocation) (allocation : Allocation) (fresh : allocation ∉ held) :
    withinCapacity limit charge (insert allocation held) ↔
      ∀ resource, (charge allocation resource : ℤ) ≤
        (limit resource : ℤ) - load charge held resource := by
  simp only [withinCapacity, load, Finset.sum_insert fresh]
  exact forall_congr' fun resource => by rw [le_sub_iff_add_le]; norm_cast

end Hydra.Capacity
