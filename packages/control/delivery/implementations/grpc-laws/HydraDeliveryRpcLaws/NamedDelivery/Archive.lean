module

public import HydraDeliveryRpc.NamedDelivery.Archive
import all HydraDeliveryRpc.NamedDelivery.Archive

/-! Reply echo laws for named-delivery archive lookups. -/

namespace Hydra.Controller.NamedDelivery.Archive

public theorem decodeReply_exact {limit q payload e}
    (accepted : decodeReply limit q payload = some (some e)) :
    payload = encodeReply q (some e) ∧ e.issued.request.selection = q.selection ∧
      e.issued.request.receiver = q.receiver := by
  obtain ⟨_, checked⟩ := Option.filter_eq_some_iff.mp accepted
  simpa [matchesRequest, Option.all] using checked
