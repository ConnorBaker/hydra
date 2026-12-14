module

public import HydraDirectoryApi.ExecutorDirectory
public import HydraAdmission.LiveAdmission
import HydraQueue.DurableQueue.RequestRange
import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
import HydraWorker.LaunchDescriptor.NamedCapacity
import all Init.System.IO
import all Init.System.ST

/-! Project an executor directory onto the named queue's original calls.
The controller supplies the pin and a policy for its configured routes.
For example, the SQLite evaluator consumer uses one claimant per journal.
A service provisioned on demand can accept a grant before it has a serving
replica. Requiring readiness there could prevent it from starting. -/

namespace Hydra.Controller.ExecutorDirectory

open Hydra.GrantProposal (Call)

/-- Use the queue's key partition and the same descriptor interpreters
as its two execution consumers. Malformed work has no route. -/
public def Role.ofCall (call : Call UInt64 UInt64 String) : Option Role := do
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
public def Snapshot.routes (s : Snapshot Route) (id : Identity)
    (approve : Role → Entry Route → Bool) : LiveAdmission.Routes UInt64 UInt64 String :=
  Observation.routes s.observation id Role.ofCall fun role entry =>
    !entry.draining && approve role entry

/-- Both a static snapshot and a fresh provider read supply the same
observation hook for named admission. -/
public def observe (read : IO (Snapshot Route)) (id : Identity)
    (approve : Role → Entry Route → Bool) : IO (LiveAdmission.Routes UInt64 UInt64 String) :=
  return (← read).routes id approve

/-- The role and route must refer to the same active entry. -/
public theorem Snapshot.routes_iff (s : Snapshot Route) (id : Identity)
    (approve : Role → Entry Route → Bool) (call : Call UInt64 UInt64 String) :
    s.routes id approve call = true ↔
      s.identity = id ∧ ∃ role entry, Role.ofCall call = some role ∧
        s.lookup role = some entry ∧ entry.draining = false ∧ approve role entry = true := by
  rw [routes, Observation.routes_iff]
  cases h : Role.ofCall call <;> simp [observation]

/-- An unchanged role revision preserves this admission check across a
serialized history, even if other roles on the same machine have changed. -/
public theorem Snapshot.routes_eq {s t : Snapshot Route}
    (history : Relation.ReflTransGen (fun x y : Snapshot Route =>
      ∃ role revision change, x.apply role revision change = some y) s t)
    (id : Identity) (approve : Role → Entry Route → Bool)
    {call : Call UInt64 UInt64 String} {role : Role}
    (resolved : Role.ofCall call = some role) (same : t.revision role = s.revision role) :
    t.routes id approve call = s.routes id approve call :=
  Observation.routes_eq id (fun role (entry : Entry Route) => !entry.draining && approve role entry)
    resolved (Snapshot.advances history role) same

/-- Success at the pre-submission recheck requires a matching observation
and the original authorization. A withdrawal after the observation may
race with that authorization. -/
public theorem guard_some_iff (read : IO (Snapshot Route)) (id : Identity)
    (approve : Role → Entry Route → Bool)
    (authorize : AdmissionLoop.Authorize UInt64 UInt64 String)
    (call : Call UInt64 UInt64 String) (submit : BaseIO (PreparedGrant.Result call))
    (result : PreparedGrant.Result call) (s t : ST.Internal.Void IO.RealWorld) :
    LiveAdmission.Routes.guard (observe read id approve) authorize call submit s = .ok (some result) t ↔
      ∃ snapshot u, read s = .ok snapshot u ∧ snapshot.identity = id ∧
        (∃ role entry, Role.ofCall call = some role ∧ snapshot.lookup role = some entry ∧
          entry.draining = false ∧ approve role entry = true) ∧
        authorize call submit u = .ok (some result) t := by
  rw [LiveAdmission.Routes.guard_some_iff]
  have run : observe read id approve s =
      match read s with
      | .ok snapshot u => .ok (snapshot.routes id approve) u
      | .error e u => .error e u := by
    change EST.bind read (fun snapshot => pure (snapshot.routes id approve)) s = _
    unfold EST.bind
    cases read s <;> rfl
  rw [run]
  cases read s <;> simp [Snapshot.routes_iff, and_assoc]

namespace Admission

/-- A fixed endpoint may serve successive worker instances. Check
instance-specific permission separately at launch. -/
public def approves (fixed : Std.HashMap Role Address) (role : Role) (entry : Entry Address) : Bool :=
  decide (fixed[role]? = some entry.route)

/-- Each successful route check refers to the same destination in the
configured consumer roster and the active directory entry. -/
public theorem approved_iff (snapshot : Snapshot Address) (id : Identity)
    (fixed : Std.HashMap Role Address) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    snapshot.routes id (approves fixed) call = true ↔
      snapshot.identity = id ∧ ∃ role entry, Role.ofCall call = some role ∧
        snapshot.lookup role = some entry ∧ entry.draining = false ∧ fixed[role]? = some entry.route := by
  simp only [Snapshot.routes_iff, approves, decide_eq_true_eq]

end Admission
end Hydra.Controller.ExecutorDirectory
