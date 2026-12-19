module

public import HydraQueueRpc.BuildIngress.Receive
import all HydraQueueRpc.BuildIngress.Receive

open Hydra.Controller.BuildIngress
open Hydra.Completion (Key)

namespace Hydra.Controller.BuildIngress.Native.Observe

/-- The status and decoded grant can be used with the separate service
correspondence and history premises of `Native.observe_success`. -/
public theorem acceptExpectation_iff {limit : Nat} {id : Identity} {key : Key} {saved : Build}
    {reply : Grpc.CallResult} {result : CheckedExpectation} :
    acceptExpectation limit id key saved reply = some result ↔
      reply.status.code = .ok ∧ saved.destination = none ∧
      saved.expectedPath = some result.expectedPath ∧
      result.identity = id ∧ result.key = key ∧ result.build = saved ∧
      decodeAnswer limit (expectationQuery id key) reply.message =
        some (.registered key saved (.terminal .succeeded) (some result.grant)) := by
  cases result
  unfold acceptExpectation
  split
  · split
    · split <;> simp_all <;> grind
    · simp_all
  · simp_all

end Hydra.Controller.BuildIngress.Native.Observe
