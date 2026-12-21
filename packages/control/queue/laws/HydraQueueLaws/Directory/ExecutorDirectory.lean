module

public import HydraQueue.Directory.ExecutorDirectory
public import HydraDirectoryApi.ExecutorDirectory
public import HydraDirectoryLaws.ExecutorDirectory
public import HydraAdmission.LiveAdmission
public import HydraQueue.DurableQueue.RequestRange
public import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
public import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraQueue.Directory.ExecutorDirectory
public import HydraFoundationProof.WP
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
