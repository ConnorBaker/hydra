module

public import HydraWorker.Protocol.WorkerControl.Joint
public import HydraSessions.JointObservation
import all HydraWorker.Protocol.WorkerControl.Joint

namespace Hydra.Protocol.WorkerControl.Joint

open Hydra.Agent.Control (DispatchHandle Failure)
open Hydra.Agent.ExecutionAuthority (Settlement)
open Hydra.Controller.WorkerDispatch (Grant)

variable {R T : Type}

/-- An accepted commitment in the projected exchange uses exactly the
expected selection and the claimant of the submitted dispatch. -/
public theorem accepted_iff [DecidableEq R] {route h} {expected actual : R}
    {valid : Request R → R → Bool} {retained : Request R → R → T → Bool} :
    JointObservation.Delivered (accepts valid retained) ⟨route, h, .commit expected⟩
        (.accepted actual) ↔
      h.dispatch.claimant = route.claimant ∧ expected = actual ∧
        valid ⟨route, h, .commit expected⟩ actual = true := by
  simp [JointObservation.delivered_iff, accepts]

end Hydra.Protocol.WorkerControl.Joint
