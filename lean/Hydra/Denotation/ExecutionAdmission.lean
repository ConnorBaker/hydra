module

public import Mathlib.Data.Finset.Card

/-!
# Execution admission and settlement

Count physically distinct attempts, including multiple executions that present
the same assignment. A held allocation bounds one unit of execution when every
attempt uses a held allocation and distinct attempts use distinct allocations.

A pending launch represents a physical attempt whose permission to start can
still be exercised. Queued candidates enter this set when granted that
permission. Coverage and exclusivity apply to the union of active attempts
and pending launches. Moving a pending launch into execution preserves this
union when its physical identity is preserved.
-/

namespace Hydra.ExecutionAdmission

variable {Attempt Allocation : Type*}

/-- Unit capacity bounds the number of active attempts when the assignment of
attempts to held allocations is injective on the active attempts. -/
public theorem active_card_le (allocation : Attempt → Allocation)
    (active : Finset Attempt) (held : Finset Allocation) (limit : ℕ)
    (covered : Set.MapsTo allocation ↑active ↑held)
    (exclusive : Set.InjOn allocation ↑active) (within : held.card ≤ limit) :
    active.card ≤ limit :=
  (Finset.card_le_card_of_injOn allocation covered exclusive).trans within

/-- Starting one pending physical attempt preserves the outstanding identities
used for capacity accounting. -/
public theorem start_preserves_outstanding [DecidableEq Attempt]
    (active pending : Finset Attempt) (attempt : Attempt) (authorized : attempt ∈ pending) :
    insert attempt active ∪ pending.erase attempt = active ∪ pending := by
  ext candidate
  by_cases same : candidate = attempt
  · simp [same, authorized]
  · simp [same]

/-- Starting an authorized attempt preserves joint coverage and exclusivity.
The new active count is bounded by the held allocation count. -/
public theorem start_preserves_accounting [DecidableEq Attempt]
    (allocation : Attempt → Allocation) (active pending : Finset Attempt)
    (held : Finset Allocation) (attempt : Attempt) (authorized : attempt ∈ pending)
    (covered : Set.MapsTo allocation ↑(active ∪ pending) ↑held)
    (exclusive : Set.InjOn allocation ↑(active ∪ pending)) :
    let next := insert attempt active
    let outstanding := next ∪ pending.erase attempt
    Set.MapsTo allocation ↑outstanding ↑held ∧ Set.InjOn allocation ↑outstanding ∧
      next.card ≤ held.card := by
  have unchanged := start_preserves_outstanding active pending attempt authorized
  dsimp only
  rw [unchanged]
  refine ⟨covered, exclusive, ?_⟩
  calc
    (insert attempt active).card ≤ (insert attempt active ∪ pending.erase attempt).card :=
      Finset.card_le_card Finset.subset_union_left
    _ = (active ∪ pending).card := congrArg Finset.card unchanged
    _ ≤ held.card := Finset.card_le_card_of_injOn allocation covered exclusive

/-- A hold can be removed while maintaining coverage precisely when its
allocation is absent from the images of the active and pending attempts. -/
public theorem erase_preserves_coverage_iff [DecidableEq Allocation]
    (allocation : Attempt → Allocation) (held : Finset Allocation)
    (active pending : Set Attempt) (released : Allocation)
    (covered : Set.MapsTo allocation (active ∪ pending) ↑held) :
    Set.MapsTo allocation (active ∪ pending) ↑(held.erase released) ↔
      ∀ attempt ∈ active ∪ pending, allocation attempt ≠ released := by
  constructor
  · intro retained attempt outstanding
    exact (Finset.mem_erase.mp (retained outstanding)).1
  · intro unused attempt outstanding
    exact Finset.mem_erase.mpr ⟨unused attempt outstanding, covered outstanding⟩

/-- Two physical attempts can both present one held allocation and exceed its
unit capacity. Checking membership alone accepts both attempts. -/
public theorem shared_allocation_counterexample :
    let active : Finset Bool := {false, true}
    let held : Finset Unit := {()}
    let allocation (_ : Bool) : Unit := ()
    Set.MapsTo allocation ↑active ↑held ∧
      ¬ Set.InjOn allocation ↑active ∧ held.card < active.card := by
  intro active held allocation
  refine ⟨?_, ?_, by decide⟩
  · intro attempt _
    simp [held, allocation]
  · intro exclusive
    have collision : false = true :=
      exclusive (x₁ := false) (x₂ := true) (by simp [active]) (by simp [active]) rfl
    cases collision

/-- Active-only exclusivity holds for a single active attempt even when a
pending launch shares its allocation. Exercising that permission overloads
the hold while preserving coverage. -/
public theorem active_only_exclusivity_counterexample :
    let active : Finset Bool := {false}
    let pending : Finset Bool := {true}
    let held : Finset Unit := {()}
    let allocation (_ : Bool) : Unit := ()
    let next := insert true active
    true ∈ pending ∧ Set.MapsTo allocation ↑(active ∪ pending) ↑held ∧
      Set.InjOn allocation ↑active ∧ Set.MapsTo allocation ↑next ↑held ∧
      ¬ Set.InjOn allocation ↑next ∧ held.card < next.card := by
  intro active pending held allocation next
  have both : next = ({false, true} : Finset Bool) := by
    ext attempt
    cases attempt <;> simp [next, active]
  have ⟨covered, collides, overloaded⟩ := shared_allocation_counterexample
  refine ⟨by simp [pending], ?_, ?_, ?_⟩
  · intro attempt _
    simp [held, allocation]
  · simp [active]
  · rw [both]
    exact ⟨covered, collides, overloaded⟩

/-- With no active attempts and one pending launch, releasing its allocation
passes an active-only check. A later start would execute without coverage. -/
public theorem pending_launch_counterexample :
    let active : Finset Unit := ∅
    let pending : Finset Unit := {()}
    let held : Finset Unit := {()}
    Set.MapsTo id (↑(active ∪ pending) : Set Unit) (↑held : Set Unit) ∧
      Set.MapsTo id (↑active : Set Unit) (↑(held.erase ()) : Set Unit) ∧
      ¬ Set.MapsTo id (↑(insert () active) : Set Unit) (↑(held.erase ()) : Set Unit) := by
  intro active pending held
  refine ⟨?_, ?_, ?_⟩
  · intro attempt _
    simp [held]
  · intro attempt executing
    simp [active] at executing
  · intro afterStart
    have uncovered := afterStart (x := ()) (by simp [active])
    simp [held] at uncovered

end Hydra.ExecutionAdmission
