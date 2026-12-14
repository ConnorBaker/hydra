module

/-! This deployment shares a ledger between two registries. SQLite assigns
signed row IDs to evaluations, leaving the upper half of the unsigned space
for realizations. Admission, recovery and executor routing use this convention
to choose a registry and descriptor decoder. The request number alone cannot
establish that an enrollment exists. -/

namespace Hydra.Controller.DurableQueue

/-- Evaluation invocations use positive signed 64-bit identifiers. -/
public def lastEvaluation : UInt64 := 9223372036854775807

/-- The realization registry starts immediately above the evaluation range. -/
public def firstRealization : UInt64 := lastEvaluation + 1

/-- Realizations may occupy the rest of the unsigned request space. -/
public def lastRealization : UInt64 := 18446744073709551615

/-- Look up the lower half in the evaluation registry. This includes zero,
which the registry never allocates. -/
public def isEvaluationRequest (request : UInt64) : Bool :=
  request ≤ lastEvaluation

end Hydra.Controller.DurableQueue
