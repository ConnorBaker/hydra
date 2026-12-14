module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Support
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Int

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

/-- Capacity bounds the total charge of the full allocation set on each resource. -/
public theorem withinCapacity_iff [AddCommMonoid Quantity] [LE Quantity]
    (limit : Resource → Quantity) (charge : Allocation → Resource → Quantity)
    (holds : Finset Allocation) :
    withinCapacity limit charge holds ↔
      ∀ r, (∑ h ∈ holds, charge h r) ≤ limit r :=
  Iff.rfl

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

/-- Adding the loads of overlapping allocation sets counts their common load twice. -/
public theorem load_union_add_load_inter [AddCommMonoid Quantity] [DecidableEq Allocation]
    (charge : Allocation → Resource → Quantity) (left right : Finset Allocation)
    (resource : Resource) :
    load charge (left ∪ right) resource + load charge (left ∩ right) resource =
      load charge left resource + load charge right resource :=
  Finset.sum_union_inter

/-- A signed headroom check is exactly the capacity test for the held set
after inserting one fresh allocation. -/
public theorem withinCapacity_insert_iff_headroom [DecidableEq Allocation]
    (limit : Resource → ℕ) (charge : Allocation → Resource → ℕ)
    (held : Finset Allocation) (allocation : Allocation) (fresh : allocation ∉ held) :
    withinCapacity limit charge (insert allocation held) ↔
      ∀ resource, (charge allocation resource : ℤ) ≤
        (limit resource : ℤ) - load charge held resource := by
  simp only [withinCapacity, load, Finset.sum_insert fresh]
  apply forall_congr'
  intro resource
  rw [le_sub_iff_add_le]
  norm_cast

/-- Independent added loads can be checked against the same held baseline.
The baseline is counted once, and the new allocation identities are fresh. -/
public theorem withinCapacity_union_iff_of_disjoint_support_over_baseline
    [AddCommMonoid Quantity] [Preorder Quantity] [CanonicallyOrderedAdd Quantity]
    [DecidableEq Allocation] (limit : Resource → Quantity)
    (charge : Allocation → Resource → Quantity) (held left right : Finset Allocation)
    (heldLeft : Disjoint held left) (heldRight : Disjoint held right)
    (separate : Disjoint left right)
    (independent : Disjoint (Function.support (load charge left))
      (Function.support (load charge right))) :
    withinCapacity limit charge (held ∪ left ∪ right) ↔
      withinCapacity limit charge (held ∪ left) ∧ withinCapacity limit charge (held ∪ right) := by
  have rightSeparate : Disjoint (held ∪ left) right :=
    Finset.disjoint_union_left.mpr ⟨heldRight, separate⟩
  constructor
  · intro joint
    refine ⟨?_, ?_⟩
    · intro resource
      have bound := joint resource
      rw [load_union charge rightSeparate] at bound
      exact le_self_add.trans bound
    · intro resource
      have bound := joint resource
      rw [load_union charge rightSeparate, load_union charge heldLeft, add_right_comm,
        ← load_union charge heldRight] at bound
      exact le_self_add.trans bound
  · rintro ⟨fitsLeft, fitsRight⟩ resource
    rw [load_union charge rightSeparate]
    by_cases leftZero : load charge left resource = 0
    · rw [load_union charge heldLeft, leftZero, add_zero, ← load_union charge heldRight]
      exact fitsRight resource
    · have outside := independent.notMem_of_mem_left (Function.mem_support.mpr leftZero)
      have rightZero : load charge right resource = 0 := by
        simpa only [Function.mem_support, not_not] using outside
      rw [rightZero, add_zero]
      exact fitsLeft resource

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
  simpa only [Finset.empty_union] using
    withinCapacity_union_iff_of_disjoint_support_over_baseline limit charge ∅ left right
      (by simp) (by simp) distinct independent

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

/-- Two allocations have the same individual peaks in both arrangements.
The staggered arrangement fits and the simultaneous arrangement overloads a slot. -/
public theorem same_peak_different_fit :
    let charge (aligned work slot : Bool) : ℕ :=
      if (if aligned then false else work) = slot then 1 else 0
    let limit (_ : Bool) : ℕ := 1
    (∀ aligned work, (∃ slot, charge aligned work slot = 1) ∧
      (∀ slot, charge aligned work slot ≤ 1)) ∧
      withinCapacity limit (charge false) {false, true} ∧
      ¬ withinCapacity limit (charge true) {false, true} := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro aligned work
    refine ⟨⟨if aligned then false else work, by simp⟩, ?_⟩
    intro slot
    cases aligned <;> cases work <;> cases slot <;> decide
  · intro slot
    cases slot <;> decide
  · intro fits
    have bound := fits false
    simp [load] at bound

/-- Placements on different machines can share a quota counted in an
additional resource dimension. Both fit individually and overload it together. -/
public theorem disjoint_machines_share_quota :
    let machineCharge (work machine : Bool) : ℕ := if work = machine then 1 else 0
    let machineAndQuotaCharge (work : Bool) (resource : Fin 3) : ℕ :=
      if resource.val = 2 ∨ resource.val = (if work then 1 else 0) then 1 else 0
    withinCapacity (fun _ => 1) machineCharge {false, true} ∧
      withinCapacity (fun _ => 1) machineAndQuotaCharge {false} ∧
      withinCapacity (fun _ => 1) machineAndQuotaCharge {true} ∧
      ¬ withinCapacity (fun _ => 1) machineAndQuotaCharge {false, true} := by
  intro machineCharge machineAndQuotaCharge
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (checkWithinCapacity_eq_true_iff _ machineCharge _).mp (by decide)
  · exact (checkWithinCapacity_eq_true_iff _ machineAndQuotaCharge _).mp (by decide)
  · exact (checkWithinCapacity_eq_true_iff _ machineAndQuotaCharge _).mp (by decide)
  · intro fits
    have bound := fits (2 : Fin 3)
    simp [load, machineAndQuotaCharge] at bound

end Hydra.Capacity
