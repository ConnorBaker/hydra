module

public import HydraWeb.Jobsets.Scoped
import all HydraWeb.Jobsets.Scoped

namespace Hydra.Web.Jobsets.Scoped

/-- A selected lane belongs to the roster and agrees with both keys. -/
public theorem resolve_matches {lanes : Array Lane} {project jobset : String} {lane : Lane}
    (resolved : resolve lanes project jobset = some lane) :
    lane ∈ lanes ∧ lane.project = project ∧ lane.jobset = jobset := by
  obtain ⟨keys, i, _, eq, _⟩ := Array.find?_eq_some_iff_getElem.mp resolved
  simp only [Lane.matches, Bool.and_eq_true, beq_iff_eq] at keys
  exact ⟨eq ▸ Array.getElem_mem _, keys⟩

end Hydra.Web.Jobsets.Scoped
