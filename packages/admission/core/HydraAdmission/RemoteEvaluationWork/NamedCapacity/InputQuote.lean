module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
public import HydraPlanning.Planning.LocalityFile
import HydraEvaluationApi.InputQuote

/-! Decode an advisory price for the same named work as the dispatch
interpreter. The caller chooses the manifest and verifies the local grant. -/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity

/-- Check the quoted authority and launch binding after removing the
canonical resource envelope. The enclosing forecast checks the interval. -/
public def inputCost : Planning.LocalityFile.InputReader := fun encoded json => do
  let work ← interpret encoded
  let observed : Hydra.Evaluator.InputQuote ← Lean.fromJson? json
  unless work.requiresAuthority && observed.authority == work.authority &&
      observed.profile == work.profile && observed.profileBinding == work.profileBinding do
    throw "evaluation input does not match the named call"
  return ⟨observed.startedMs, observed.finishedMs, observed.transferBytes⟩

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity
