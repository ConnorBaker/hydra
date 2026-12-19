module

public import HydraDirectoryApi.ExecutorDirectory
public import HydraAdmission.LiveAdmission
import HydraQueue.DurableQueue.RequestRange
import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
import HydraWorker.LaunchDescriptor.NamedCapacity

/-! Project an executor directory onto the named queue's original calls.
The controller supplies the pin and a policy for its configured routes.
For example, the SQLite evaluator consumer uses one claimant per journal.
A service provisioned on demand can accept a grant before it has a serving
replica. Requiring readiness there could prevent it from starting. -/

public section

namespace Hydra.Controller.ExecutorDirectory

open Hydra.GrantProposal (Call)

/-- Use the queue's key partition and the same descriptor interpreters
as its two execution consumers. Malformed work has no route. -/
def Role.ofCall (call : Call UInt64 UInt64 String) : Option Role := do
  let encoded := call.request.descriptor
  if DurableQueue.isEvaluationRequest call.key.request then
    let work ← (RemoteEvaluationWork.NamedCapacity.interpret encoded).toOption
    return .evaluation call.request.claimant work.authority
  else
    let _ ← (Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret encoded).toOption
    return .realization call.request.claimant

variable {Route : Type}

/-- Retain only approved active routes from this authority. The caller
checks the advertised instance and destination against its own roster. -/
def Snapshot.routes (s : Snapshot Route) (id : Identity)
    (approve : Role → Entry Route → Bool) : LiveAdmission.Routes UInt64 UInt64 String :=
  Observation.routes s.observation id Role.ofCall fun role entry =>
    !entry.draining && approve role entry

/-- Both a static snapshot and a fresh provider read supply the same
observation hook for named admission. -/
def observe (read : IO (Snapshot Route)) (id : Identity)
    (approve : Role → Entry Route → Bool) : IO (LiveAdmission.Routes UInt64 UInt64 String) :=
  return (← read).routes id approve

namespace Admission

/-- A fixed endpoint may serve successive worker instances. Check
instance-specific permission separately at launch. -/
def approves (fixed : Std.HashMap Role Address) (role : Role) (entry : Entry Address) : Bool :=
  decide (fixed[role]? = some entry.route)

end Admission

end Hydra.Controller.ExecutorDirectory
