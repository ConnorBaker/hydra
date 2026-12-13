module

public import HydraEvaluationApi.Journal

namespace Hydra.Evaluator.Usage

/-- Names one physical execution under a journal authority. Replaying an
observation retains this identity. Starting another execution needs a fresh
identity, including when it serves the same logical invocation. -/
public structure Execution where
  /-- The evaluation authority that names the attempt. -/
  authority : String
  /-- The producer attempt whose execution was measured. -/
  attempt : Journal.Attempt
  /-- The distinct physical start within the authority. -/
  id : String
  deriving DecidableEq, Repr

end Hydra.Evaluator.Usage
