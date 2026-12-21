module

public import HydraNix.Iets
import all HydraNix.Iets
import all HydraNix.IetsContext

/-! Launch laws for Iets evaluator processes and verified raw Iets contexts. -/

namespace Hydra.Evaluator.Iets

/-- A qualified process uses the bound environment without inheriting worker
settings. The executable and prepared options pass through unchanged. -/
public theorem controlled_spawn (launch : IetsContext.Launch) (prepared : Array String) :
    let request := spawnArgs launch.executable prepared (some launch)
    request.cmd = launch.executable ∧ request.args = #["eval-jobs"] ++ prepared ∧
    request.inheritEnv = false ∧ request.env = launch.environment ∧ request.cwd = some ⟨"/"⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Hydra.Evaluator.Iets

namespace Hydra.Evaluator.IetsContext

end Hydra.Evaluator.IetsContext
