module

public import HydraEvaluationApi.Journal

namespace Hydra.Controller.ShardAuthority.Replacement

open Hydra.Evaluator.Journal (Attempt)

/-- The initial comparison at epoch zero uses the first row of attempt
numbers. Successive comparisons use successive rows of the fixed partition. -/
public def attemptNumber {count : Nat} (chunk : Fin count) (expectedEpoch : Nat) : Nat :=
  (chunk.val + expectedEpoch * count).succ

/-- Keep the original invocation and refuse a comparison whose attempt
number exceeds the journal wire range. -/
public def attempt {count : Nat} (parent : Attempt) (chunk : Fin count) (expectedEpoch : Nat) : Option Attempt :=
  let number := attemptNumber chunk expectedEpoch
  if fits : number < UInt64.size then some ⟨parent.invocation, UInt64.ofNatLT number fits⟩ else none

end Hydra.Controller.ShardAuthority.Replacement
