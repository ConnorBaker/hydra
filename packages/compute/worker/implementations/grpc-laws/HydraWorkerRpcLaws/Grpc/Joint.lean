module

public import HydraWorkerRpc.Grpc.Joint
import all HydraWorkerRpc.Grpc.Joint

namespace Hydra.Agent.Grpc.Joint

open Hydra.Protocol.WorkerControl.Joint (accepts)

/-- A checked answer carries the requested grant and command, including any
expected terminal reference. Unknown fields and duplicate echoes fail. -/
public theorem check_exact {policy q sent bytes reply} (ok : check policy q sent bytes = some reply) :
    bytes = answer sent reply ∧ decode sent = some q ∧
      accepts (fun req r => fits r && policy.valid req r) policy.retained q reply = true := by
  unfold check at ok
  split at ok
  · contradiction
  split at ok
  · cases ok
    assumption
  · contradiction

end Hydra.Agent.Grpc.Joint
