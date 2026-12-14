module

public import HydraAuthority.RealizationRegistration
public import HydraEvaluationApi.Journal

namespace Hydra.Controller.RealizationHandoff

/-- The accepted evaluation attempt, job path, output selection and opaque evidence
that identify a realization enrollment across registry implementations. -/
public abbrev SelectedIntent :=
  Hydra.Realization.Registration.Intent Hydra.Evaluator.Journal.Attempt (List String) String ByteArray

end Hydra.Controller.RealizationHandoff
