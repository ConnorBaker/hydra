module

public import HydraEvaluation.ShardAuthority.Replacement
import all HydraEvaluation.ShardAuthority.Replacement

namespace Hydra.Controller.ShardAuthority.Replacement

open Hydra.Evaluator.Journal (Attempt)

/-- The first assignment uses the same number as a fixed web shard. -/
public theorem initial_attemptNumber {count : Nat} (chunk : Fin count) :
    attemptNumber chunk 0 = chunk.val + 1 := by
  simp [attemptNumber]

/-- Equality of allocated numbers fixes both the chunk and the predecessor
epoch. In particular replacing an old worker with the same profile and
authority uses a different journal key. -/
public theorem attemptNumber_injective {count : Nat} {left right : Fin count} {e₁ e₂ : Nat}
    (equal : attemptNumber left e₁ = attemptNumber right e₂) : left = right ∧ e₁ = e₂ := by
  have linear := Nat.succ.inj equal
  have chunk := congrArg (fun index => index % count) linear
  have epoch := congrArg (fun index => index / count) linear
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt left.isLt, Nat.mod_eq_of_lt right.isLt] at chunk
  simp only [Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt left.isLt), Nat.div_eq_of_lt left.isLt,
    Nat.div_eq_of_lt right.isLt, Nat.zero_add] at epoch
  exact ⟨Fin.ext chunk, epoch⟩

/-- A slot in the numbering has a wire representation exactly when it fits. -/
public theorem attempt_exists_iff {count : Nat} (parent : Attempt) (chunk : Fin count) (expectedEpoch : Nat) :
    (∃ producer, attempt parent chunk expectedEpoch = some producer) ↔
      attemptNumber chunk expectedEpoch < UInt64.size := by
  by_cases fits : attemptNumber chunk expectedEpoch < UInt64.size <;> simp [attempt, fits]

/-- The journal key inherits the parent's invocation. Producers allocated
under different parent invocations therefore have different journal keys. -/
public theorem attempt_invocation {count : Nat} {parent producer : Attempt} {chunk : Fin count} {epoch : Nat}
    (allocated : attempt parent chunk epoch = some producer) : producer.invocation = parent.invocation := by
  by_cases fits : attemptNumber chunk epoch < UInt64.size
  · simp only [attempt, dite_eq_left fits, Option.some.injEq] at allocated
    cases allocated
    rfl
  · simp [attempt, fits] at allocated

private theorem attempt_number {count : Nat} {parent producer : Attempt} {chunk : Fin count} {epoch : Nat}
    (allocated : attempt parent chunk epoch = some producer) : producer.number.toNat = attemptNumber chunk epoch := by
  by_cases fits : attemptNumber chunk epoch < UInt64.size
  · simp only [attempt, dite_eq_left fits, Option.some.injEq] at allocated
    cases allocated
    exact UInt64.toNat_ofNatLT
  · simp [attempt, fits] at allocated

/-- The actual wire attempt preserves the injectivity of the allocation. -/
public theorem attempt_injective {count : Nat} {parent producer : Attempt} {left right : Fin count}
    {e₁ e₂ : Nat} (first : attempt parent left e₁ = some producer)
    (second : attempt parent right e₂ = some producer) : left = right ∧ e₁ = e₂ :=
  attemptNumber_injective ((attempt_number first).symm.trans (attempt_number second))

end Hydra.Controller.ShardAuthority.Replacement
