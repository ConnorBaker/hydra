module

public import HydraEvaluationShards.ShardAuthority.IetsRun

/-! Compile a fixed Iets partition's initial claims and replacements to the
same durable authority commands. Each chunk and assignment epoch has a
distinct journal attempt in the parent's invocation namespace. The caller
establishes the worker's eligibility and execution capacity. A replacement
claim changes publication authority. Quiescence remains a worker observation. -/

namespace Hydra.Controller.ShardAuthority.Replacement

open Hydra.Evaluator.Journal (Attempt)
open Hydra.Evaluator.ShardPlanner (Geometry)

/-- A worker may offer a profile and journal authority. The controller derives
the attempt number from the immutable partition and comparison epoch. -/
public structure Offer where
  /-- The namespace serving the newly assigned journal. -/
  authority : String
  /-- The store containing this producer's derivation reports. -/
  originStore : String
  /-- The exact configured evaluation profile to start. -/
  profile : String

/-- The initial comparison at epoch zero uses the first row of attempt
numbers. Successive comparisons use successive rows of the fixed partition. -/
public def attemptNumber {count : Nat} (chunk : Fin count) (expectedEpoch : Nat) : Nat :=
  (chunk.val + expectedEpoch * count).succ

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

/-- Keep the original invocation and refuse a comparison whose attempt
number exceeds the journal wire range. -/
public def attempt {count : Nat} (parent : Attempt) (chunk : Fin count) (expectedEpoch : Nat) : Option Attempt :=
  let number := attemptNumber chunk expectedEpoch
  if fits : number < UInt64.size then some ⟨parent.invocation, UInt64.ofNatLT number fits⟩ else none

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

private def numbered (geometry : Geometry) (chunkFor : SQLite.Obligation → Option (Fin geometry.count))
    (obligation : SQLite.Obligation) : Option (Fin geometry.count) := do
  let number ← obligation.id.toNat?
  if bound : number < geometry.count then
    let chunk : Fin geometry.count := ⟨number, bound⟩
    if obligation.id == toString number && chunkFor obligation == some chunk then some chunk else none
  else none

/-- Submit an initial claim or replace an assigned producer at one numbered
scope in the retained fixed partition. All cooperating writers allocate
their attempts through this numbering. Each journal authority the deployment
can assign must reserve the invocation for this parent. Exact retries use
the original operation and comparison epoch. They can recover the recorded
assignment after later replacements. A fresh write under a superseded epoch
is refused by the SQLite comparison. -/
public def claim (service : IetsRun.Service StartFailure) (operation scopeId : String)
    (expectedEpoch : Nat) (offer : Offer) : IO SQLite.Result := do
  let config := service.config
  let some scopes := config.initialScopes
    | throw (IO.userError "numbered Iets claims require a retained fixed partition")
  unless scopes.all (fun scope => (numbered config.geometry config.chunkFor scope).isSome) do
    throw (IO.userError "fixed partition scope IDs must be their canonical chunk numbers")
  let some scope := scopes.find? (·.id == scopeId) | throw (IO.userError "unknown fixed partition scope")
  let some chunk := numbered config.geometry config.chunkFor scope | throw (IO.userError "invalid fixed partition scope")
  let some producer := attempt config.parentAttempt chunk expectedEpoch
    | throw (IO.userError "numbered Iets attempt space is exhausted")
  service.claim operation scopeId expectedEpoch ⟨offer.authority, producer, offer.originStore, offer.profile⟩

end Hydra.Controller.ShardAuthority.Replacement
