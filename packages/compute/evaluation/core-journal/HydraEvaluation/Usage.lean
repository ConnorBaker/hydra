module

public import HydraEvaluation.Usage.Execution

/-! Resource observations belong to physical executions. They are
independent of the reports used for discovery. -/

namespace Hydra.Evaluator.Usage

/-- Usage of the operator-owned scope, including its descendants. A metric
can be unavailable independently of the others. A store daemon or remote IFD
builder outside the scope contributes no measurement here. -/
public structure Observation where
  execution : Execution
  /-- Cumulative user and system CPU time, in microseconds. -/
  cpuMicros : Except String Nat
  /-- Maximum charged memory in bytes, including charged cache and kernel
  memory. This is a peak for this scope. -/
  peakMemoryBytes : Except String Nat
  deriving Repr

end Hydra.Evaluator.Usage
