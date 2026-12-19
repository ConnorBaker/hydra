module

public import HydraQueue.Directory.ExecutorDirectory
public import HydraDirectoryApi.ExecutorDirectory
public import HydraDirectoryLaws.ExecutorDirectory
public import HydraAdmission.LiveAdmission
public import HydraQueue.DurableQueue.RequestRange
public import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
public import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraQueue.Directory.ExecutorDirectory
import HydraFoundationProof.WP
public import HydraAdmissionLaws.LiveAdmission

namespace Hydra.Controller.ExecutorDirectory

open Hydra.GrantProposal (Call)
open Hydra.WP Std.WP

variable {Route : Type}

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
    unfold observe
    cases hr : read s with
    | error e u => exact EIO.bind_of_error _ hr
    | ok snapshot u =>
      rw [EIO.bind_of_ok _ hr]
      apply Triple.ok_of
      set_option experimental.vcgen true in
      vcgen
  rw [run]
  cases read s <;> simp [Snapshot.routes_iff, and_assoc]

namespace Admission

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
