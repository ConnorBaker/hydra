module

public import HydraDeliveryNix.NamedDelivery.Publication.Managed
import all HydraDeliveryNix.NamedDelivery.Publication.Managed

namespace Hydra.Controller.NamedDelivery.Publication.Managed

/-- The authorized root includes path, NAR hash and NAR size. -/
public theorem permits_iff {expected order} :
    permits expected order ↔ ∃ claim, order.check = .ok claim ∧ claim.root = expected := by
  unfold permits
  cases order.check <;> simp [Except.toOption, Option.any]

end Hydra.Controller.NamedDelivery.Publication.Managed
