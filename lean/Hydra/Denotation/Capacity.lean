module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Support
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Lattice.Disjoint

/-! A capacity observation counts the allocations selected by a policy at that
observation. The policy supplies each allocation's charge in each resource.
Reservations and executing attempts can have different counting policies. -/

namespace Hydra.Capacity

variable {Allocation Resource Quantity : Type*}

/-- The total charge against each resource from the counted allocations. -/
public def load [AddCommMonoid Quantity] (charge : Allocation → Resource → Quantity)
    (active : Finset Allocation) (resource : Resource) : Quantity :=
  ∑ allocation ∈ active, charge allocation resource

/-- Each resource's load is within its supplied limit. -/
public def withinCapacity [AddCommMonoid Quantity] [LE Quantity] (limit : Resource → Quantity)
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

/-- With disjoint charged resource scopes, separate capacity checks are
equivalent to the joint check against the same limits. -/
public theorem withinCapacity_union_iff_of_disjoint_support [AddCommMonoid Quantity]
    [Preorder Quantity] [CanonicallyOrderedAdd Quantity] [DecidableEq Allocation]
    (limit : Resource → Quantity) (charge : Allocation → Resource → Quantity)
    {left right : Finset Allocation} (distinct : Disjoint left right)
    (independent : Disjoint (Function.support (load charge left))
      (Function.support (load charge right))) :
    withinCapacity limit charge (left ∪ right) ↔
      withinCapacity limit charge left ∧ withinCapacity limit charge right := by
  constructor
  · intro joint
    refine ⟨?_, ?_⟩
    · intro resource
      have bound := joint resource
      rw [load_union charge distinct] at bound
      exact le_self_add.trans bound
    · intro resource
      have bound := joint resource
      rw [load_union charge distinct] at bound
      exact le_add_self.trans bound
  · rintro ⟨fitsLeft, fitsRight⟩ resource
    rw [load_union charge distinct]
    by_cases unloaded : load charge left resource = 0
    · simpa only [unloaded, zero_add] using fitsRight resource
    · have unused := independent.notMem_of_mem_left (Function.mem_support.mpr unloaded)
      have zero : load charge right resource = 0 := by
        simpa only [Function.mem_support, not_not] using unused
      simpa only [zero, add_zero] using fitsLeft resource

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
