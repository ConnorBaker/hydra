module

public import HydraEvaluationApi.Backend
public import HydraNix.Iets

/-! Adapt the Iets subprocess report stream to the evaluator backend port. -/

namespace Hydra.Evaluator.Iets

/-- Adapt an Iets invocation to the evaluator backend. The event retains the
original JSONL line for observers and the parsed report for ingestion. -/
public def backend (executable : String) (args : Array String) (processes : Option Processes := none)
    (controlled : Option IetsContext.Launch := none) :
    Backend (Report × String) Job Diagnostic (Except RunError Unit) where
  interpret := fun (report, _) => (report.name, report.result)
  run := fun emit => run executable args (fun report line => emit (report, line)) processes controlled

end Hydra.Evaluator.Iets
