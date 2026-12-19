module

public import HydraWorkerRpc.NamedAuthority.Grpc
import all HydraWorkerRpc.NamedAuthority.Grpc

namespace Hydra.Agent.NamedAuthority.Grpc

/-- Every accepted reply has the exact encoding for this physical request. -/
public theorem decodeReply_exact {request bytes : ByteArray} {reply : Reply}
    (h : decodeReply request bytes = .ok reply) :
    ∃ route command, decodeRequest request = .ok (route, command) ∧
      command.accepts reply = true ∧ bytes = encodeReply request reply := by
  unfold decodeReply at h
  split at h
  · split at h
    · cases h
      exact ⟨_, _, by assumption, by assumption⟩
    · contradiction
  · contradiction

end Hydra.Agent.NamedAuthority.Grpc
