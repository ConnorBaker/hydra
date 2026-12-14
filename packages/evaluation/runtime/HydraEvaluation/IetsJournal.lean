module

public import HydraEvaluation.IetsJournal.Reader
public import HydraEvaluation.Capture
public import HydraNix.Iets

/-! Capture one Iets invocation under the caller's source binding. -/

namespace Hydra.Evaluator.IetsJournal

open Journal

/-- Retain a known preparation refusal or the observed exit after collecting
the report stream. Process I/O and consumer failures leave the attempt open. -/
public def observeTerminal : Except Iets.RunError Unit → Option ByteArray
  | .ok () => some (encodeTerminal .completed)
  | .error (.prelaunchRejected cause) => some (encodeTerminal (.prelaunchRejected cause.toString))
  | .error (.commandFailed code stderr) =>
    if code == 0 then none else some (encodeTerminal (.commandFailed code stderr))
  | .error _ => none

/-- A process error supplies no terminal evidence about whether a launch took place. -/
public theorem observeTerminal_process_error (cause : IO.Error) :
    observeTerminal (.error (.processFailed cause)) = none := by
  simp [observeTerminal]

/-- Capture an invocation under the caller's immutable source binding. The
generic capture operation commits each report and handles uncertain writes. -/
public def capture {Source : Type} (store : Store Source ByteArray ByteArray) (attempt : Attempt)
    (source : Source) (executable : String) (args : Array String) (controlled : Option IetsContext.Launch := none) :
    BaseIO (Except Capture.Error (Capture.Result (Except Iets.RunError Unit))) :=
  Capture.run store attempt source (Iets.backend executable args (controlled := controlled)) encodeReport observeTerminal

end Hydra.Evaluator.IetsJournal
