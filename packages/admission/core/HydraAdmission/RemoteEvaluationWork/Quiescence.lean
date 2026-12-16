module

public import HydraAdmission.RemoteEvaluationWork
import HydraNixReportApi.ExecutionPolicy

namespace Hydra.Controller.RemoteEvaluationWork

open Hydra.Evaluator

/-- Physical evidence policy for ordinary producer outcomes. Both adapters
trust an attributed preparation refusal to precede launch. A caller using
journal cancellation must separately guard its reserved refusal marker.
A managed producer must join its entire execution for either command outcome.
Only an explicitly trusted direct producer can settle on success alone. -/
public def Seal.quiescent (evidence : Seal) (trustDirectSuccess : Bool) : IO Bool := do
  let profile ← IO.ofExcept (Lean.Json.parse evidence.descriptor.profileBinding)
  let managed ← IO.ofExcept (ExecutionPolicy.requiresJoin (profile.getObjVal? "bindingDescriptor").toOption)
  return match evidence.terminal.outcome with
  | .prelaunchRejected _ => true
  | .completed => if managed then evidence.joined.isSome else trustDirectSuccess
  | .commandFailed .. => managed && evidence.joined.isSome

end Hydra.Controller.RemoteEvaluationWork
