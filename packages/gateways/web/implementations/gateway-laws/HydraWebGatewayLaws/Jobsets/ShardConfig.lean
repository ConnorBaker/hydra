module

public import HydraWeb.Jobsets.ShardConfig
import all HydraWeb.Jobsets.ShardConfig

namespace Hydra.Web.Jobsets.ShardConfig

/-- Relocation preserves the logical journal, selected profile, and the
origin of any artifacts produced by that worker. -/
public theorem Plan.resolve_preserves_producer {live : Plan} {retained current : Worker}
    (resolved : live.resolve retained = some current) :
    current.authority = retained.authority ∧ current.profile = retained.profile ∧
      current.originStore = retained.originStore := by
  have exact := Array.find?_some resolved
  simp only [sameProducer, Bool.and_eq_true_iff, beq_iff_eq] at exact
  exact ⟨exact.1.1, exact.1.2, exact.2⟩

end Hydra.Web.Jobsets.ShardConfig
