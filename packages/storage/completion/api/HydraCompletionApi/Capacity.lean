module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-! A capacity observation counts the allocations selected by a policy at that
observation. The policy supplies each allocation's charge in each resource.
Reservations and executing attempts can have different counting policies. -/

namespace Hydra.Capacity

variable {Allocation Resource Quantity : Type*}

/-- The total charge against each resource from the counted allocations. -/
@[expose] public def load [AddCommMonoid Quantity] (charge : Allocation → Resource → Quantity)
    (active : Finset Allocation) (resource : Resource) : Quantity :=
  ∑ allocation ∈ active, charge allocation resource

/-- Each resource's load is within its supplied limit. -/
@[expose] public def withinCapacity [AddCommMonoid Quantity] [LE Quantity] (limit : Resource → Quantity)
    (charge : Allocation → Resource → Quantity) (active : Finset Allocation) : Prop :=
  ∀ resource, load charge active resource ≤ limit resource

/-- Check the supplied snapshot by enumerating the resources of the scope.
Coordinating concurrent admissions against a current snapshot is a separate operation. -/
public def checkWithinCapacity [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity]
    [DecidableLE Quantity] (limit : Resource → Quantity) (charge : Allocation → Resource → Quantity)
    (active : Finset Allocation) : Bool :=
  @decide (withinCapacity limit charge active) (by
    unfold withinCapacity
    exact Fintype.decidableForallFintype)

@[simp]
public theorem checkWithinCapacity_eq_true_iff [Fintype Resource] [AddCommMonoid Quantity]
    [LE Quantity] [DecidableLE Quantity] (limit : Resource → Quantity)
    (charge : Allocation → Resource → Quantity) (active : Finset Allocation) :
    checkWithinCapacity limit charge active = true ↔ withinCapacity limit charge active := by
  unfold checkWithinCapacity withinCapacity
  exact decide_eq_true_iff

/-- Combining distinct allocations adds their loads on each resource. -/
public theorem load_union [AddCommMonoid Quantity] [DecidableEq Allocation]
    (charge : Allocation → Resource → Quantity) {left right : Finset Allocation}
    (distinct : Disjoint left right) (resource : Resource) :
    load charge (left ∪ right) resource = load charge left resource + load charge right resource :=
  Finset.sum_union distinct

/-- Each of two distinct one-unit allocations fits on its own. Together they
exceed the capacity of their shared resource. -/
public theorem shared_last_slot_counterexample :
    let limit (_ : Unit) : ℕ := 1
    let charge (_ : Bool) (_ : Unit) : ℕ := 1
    withinCapacity limit charge {false} ∧ withinCapacity limit charge {true} ∧
      ¬ withinCapacity limit charge ({false} ∪ {true}) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro resource
    simp [load]
  · intro resource
    simp [load]
  · intro joint
    have bound := joint ()
    simp [load] at bound

end Hydra.Capacity
