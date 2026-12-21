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
  exact forall_congr' fun resource => by rw [le_sub_iff_add_le]; norm_cast

/-- Two allocations have the same individual peaks in both arrangements.
The staggered arrangement fits and the simultaneous arrangement overloads a slot. -/
public theorem same_peak_different_fit :
    let charge (aligned work slot : Bool) : ℕ := if (if aligned then false else work) = slot then 1 else 0
    let limit (_ : Bool) : ℕ := 1
    (∀ aligned work, (∃ slot, charge aligned work slot = 1) ∧ (∀ slot, charge aligned work slot ≤ 1)) ∧
      withinCapacity limit (charge false) {false, true} ∧ ¬ withinCapacity limit (charge true) {false, true} := by
  dsimp; exact ⟨fun aligned work => ⟨⟨if aligned then false else work, by simp⟩,
      fun slot => by cases aligned <;> cases work <;> cases slot <;> decide⟩,
    fun slot => by cases slot <;> decide, fun fits => by have bound := fits false; simp [load] at bound⟩

/-- Placements on different machines can share a quota counted in an
additional resource dimension. Both fit individually and overload it together. -/
public theorem disjoint_machines_share_quota :
    let machineCharge (work machine : Bool) : ℕ := if work = machine then 1 else 0
    let machineAndQuotaCharge (work : Bool) (resource : Fin 3) : ℕ :=
      if resource.val = 2 ∨ resource.val = (if work then 1 else 0) then 1 else 0
    withinCapacity (fun _ => 1) machineCharge {false, true} ∧ withinCapacity (fun _ => 1) machineAndQuotaCharge {false} ∧
      withinCapacity (fun _ => 1) machineAndQuotaCharge {true} ∧ ¬ withinCapacity (fun _ => 1) machineAndQuotaCharge {false, true} := by
  intro machineCharge machineAndQuotaCharge
  exact ⟨(checkWithinCapacity_eq_true_iff _ machineCharge _).mp (by decide),
    (checkWithinCapacity_eq_true_iff _ machineAndQuotaCharge _).mp (by decide),
    (checkWithinCapacity_eq_true_iff _ machineAndQuotaCharge _).mp (by decide),
    fun fits => by have bound := fits (2 : Fin 3); simp [load, machineAndQuotaCharge] at bound⟩

end Hydra.Capacity
