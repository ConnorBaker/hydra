module

public import HydraWorkerRpc.Grpc.Footprint
import all HydraWorkerRpc.Grpc.Footprint

namespace Hydra.Agent.Grpc.Footprint

/-- Acceptance fixes the canonical number and digest of the submitted request.
Digest collision resistance, trusted delivery and freshness remain assumptions. -/
public theorem decodeReply_exact {request bytes : ByteArray} {missing : Nat}
    (accepted : decodeReply request bytes = some missing) :
    bytes = encodeReply request missing := by
  unfold decodeReply at accepted
  split at accepted
  · contradiction
  · split at accepted
    · cases accepted
      assumption
    · contradiction

end Hydra.Agent.Grpc.Footprint
