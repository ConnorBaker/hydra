module

public import HydraDeliveryRpc.NamedDelivery.Grpc
import all HydraDeliveryRpc.NamedDelivery.Grpc

/-! Reply echo laws for named-delivery gRPC messages. -/

namespace Hydra.Controller.NamedDelivery.Grpc

public theorem decodeReply_exact {maxBytes : Nat} {q : Request} {bytes : ByteArray} {r : Reply}
    (accepted : decodeReply maxBytes q bytes = some r) :
    r.request = q ∧ bytes = encodeReply r ∧ (q.accept r).isOk = true := by
  obtain ⟨mapped, checked⟩ := Option.filter_eq_some_iff.mp accepted
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp mapped
  exact ⟨rfl, by simpa using Bool.and_eq_true_iff.mp checked⟩
