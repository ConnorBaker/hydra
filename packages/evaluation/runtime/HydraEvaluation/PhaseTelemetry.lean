module

public import HydraEvaluation.Usage.Execution
public import HydraMetering.PhaseSampler

/-! Attribute a provider's live readings to an evaluation execution. The
provider owns the attachment to the incarnation and the meter scope. A
finished execution's CPU total and memory peak supply no phase intervals. -/

namespace Hydra.Evaluator.PhaseTelemetry

open Hydra.Usage.PhaseProfile (Clock Scope)
open Hydra.Usage.PhaseSampler (Reading Source)

/-- Bind the journal authority, invocation, attempt number and physical start
before collecting any samples. The meter incarnation identifies this
attachment independently of the evaluator's execution identifier. -/
public def source (execution : Usage.Execution) (incarnation worker workKey : String)
    (scope : Scope) (clock : Clock) (read : IO (Option Reading)) : Source where
  kind := .evaluation
  execution := ⟨execution.authority,
    s!"{execution.attempt.invocation}/{execution.attempt.number}", execution.id⟩
  incarnation
  worker
  workKey
  scope
  clock
  read

end Hydra.Evaluator.PhaseTelemetry
