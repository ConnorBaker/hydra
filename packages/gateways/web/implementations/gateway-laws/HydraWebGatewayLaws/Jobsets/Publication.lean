module

public import HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.Publication

namespace Hydra.Web.Jobsets.Publication

open Hydra.Completion Hydra.Store
open Hydra.Completion.GrantRecovery (Dispatch)

/-- An attached observation cannot support two different winning
assignments or two different artifacts for this output. -/
public theorem Origin.supports_unique {origin : Origin} {key winner winner' output root root'}
    (first : origin.supports key winner output root)
    (second : origin.supports key winner' output root') :
    winner = winner' ∧ root = root' := by
  obtain ⟨_, _, dispatch, artifact, _⟩ := first
  obtain ⟨_, _, dispatch', artifact', _⟩ := second
  exact ⟨dispatch.symm.trans dispatch', artifact.symm.trans artifact'⟩

end Hydra.Web.Jobsets.Publication
