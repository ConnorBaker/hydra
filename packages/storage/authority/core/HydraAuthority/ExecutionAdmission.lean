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

end Hydra.ExecutionAdmission
