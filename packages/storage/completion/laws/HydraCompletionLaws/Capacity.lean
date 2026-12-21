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
  have rightSeparate : Disjoint (held ∪ left) right := Finset.disjoint_union_left.mpr ⟨heldRight, separate⟩
  refine ⟨fun joint => ⟨fun r => ?_, fun r => ?_⟩, fun ⟨fitsLeft, fitsRight⟩ r => ?_⟩
  · exact le_self_add.trans ((load_union charge rightSeparate r).symm ▸ joint r)
  · have bound := joint r
    rw [load_union charge rightSeparate, load_union charge heldLeft, add_right_comm, ← load_union charge heldRight] at bound
    exact le_self_add.trans bound
  · rw [load_union charge rightSeparate]
    by_cases leftZero : load charge left r = 0
    · rw [load_union charge heldLeft, leftZero, add_zero, ← load_union charge heldRight]; exact fitsRight r
    · have rightZero : load charge right r = 0 := by
        simpa only [Function.mem_support, not_not] using independent.notMem_of_mem_left (Function.mem_support.mpr leftZero)
      rw [rightZero, add_zero]; exact fitsLeft r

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
  refine ⟨fun aligned work => ⟨⟨if aligned then false else work, by simp⟩,
      fun slot => by cases aligned <;> cases work <;> cases slot <;> decide⟩,
    fun slot => by cases slot <;> decide,
    fun fits => by have bound := fits false; simp [load] at bound⟩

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
  refine ⟨(checkWithinCapacity_eq_true_iff _ machineCharge _).mp (by decide),
    (checkWithinCapacity_eq_true_iff _ machineAndQuotaCharge _).mp (by decide),
    (checkWithinCapacity_eq_true_iff _ machineAndQuotaCharge _).mp (by decide),
    fun fits => by have bound := fits (2 : Fin 3); simp [load, machineAndQuotaCharge] at bound⟩

end Hydra.Capacity
