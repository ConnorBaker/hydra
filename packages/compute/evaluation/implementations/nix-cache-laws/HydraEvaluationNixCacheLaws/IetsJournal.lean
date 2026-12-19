module

public import HydraEvaluationNixCache.IetsJournal
import all HydraEvaluationNixCache.IetsJournal

namespace Hydra.Evaluator.IetsJournal

/-- A process error supplies no terminal evidence about whether a launch took place. -/
public theorem observeTerminal_process_error (cause : IO.Error) :
    observeTerminal (.error (.processFailed cause)) = none := by
  simp [observeTerminal]

end Hydra.Evaluator.IetsJournal
