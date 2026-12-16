module

public import HydraWorkerRecovery.WorkerInstance
public import HydraCompletionApi.LaunchRecovery

/-! Admission and retirement for one exact managed dispatch. A fresh
receipt must describe the insertion that just committed. The caller
cannot construct one from a subsequent read of the retained row. -/

namespace Hydra.Agent.Recovery

/-- Outcome of the protected comparison of a pending, held dispatch
against the executor gate and its single-use launch permission. -/
public inductive Admission where
  /-- The gate selected this instance at the fresh insertion. -/
  | inserted (instanceId : WorkerInstance)
  /-- A prior operation consumed the permission. -/
  | spent
  /-- No permission could be acquired. -/
  | refused

/-- Compare the committing receipt against the authenticated caller. -/
@[expose] public def Admission.decideClaim (caller : WorkerInstance) : Admission → Claim
  | .inserted actor => if actor = caller then .acquired else .refused
  | .spent => .alreadyClaimed
  | .refused => .refused

/-- Only the original committing caller can receive fresh permission. -/
public theorem Admission.acquired_iff (caller : WorkerInstance) (answer : Admission) :
    answer.decideClaim caller = .acquired ↔ answer = .inserted caller := by
  cases answer <;> simp [decideClaim]

/-- The evidence here must already be authenticated by the executing
boundary. The permission and its occurrence belong to the same dispatch. -/
@[expose] public def maySettle (state : Permission) (claim : Option ExecutionIdentity)
    (quiet : Option Quiescence) : Prop :=
  (state = .retiredUnused ∧ claim = none ∧ quiet = none) ∨
  (state = .retiredClaimed ∧ ∃ q, quiet = some q ∧ claim = some q.identity)

/-- Replacement or retirement alone cannot discharge a consumed permission. -/
public theorem consumed_settlement (state : Permission) (id : ExecutionIdentity) (quiet : Option Quiescence)
    (ok : maySettle state (some id) quiet) :
    state = .retiredClaimed ∧ ∃ q, quiet = some q ∧ q.identity = id := by
  simpa [maySettle, eq_comm (a := id)] using ok

end Hydra.Agent.Recovery
