module

public import HydraRegistryApi.JobsetRunRegistry
public import HydraRegistry.EvaluationWork

/-! Supply a registered attempt to the evaluation producer. -/

namespace Hydra.Controller.JobsetRunRegistry

/-- Use the original input binding with the evaluator's report journal. -/
public def Run.descriptor {Request Binding : Type} (run : Run Request Binding) :
    EvaluationWork.Descriptor Binding := ⟨run.attempt, run.binding⟩

end Hydra.Controller.JobsetRunRegistry
