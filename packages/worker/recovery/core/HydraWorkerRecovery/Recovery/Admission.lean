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


/-- One consumed launch and any closure evidence from its original
executing boundary. Replacing the current worker does not rewrite it. -/
public structure RetainedManagedClaim where
  /-- The instance selected by the original claim comparison. -/
  instanceId : WorkerInstance
  /-- The current retained permission, including any retirement. -/
  permission : Permission
  /-- The immutable execution boundary and occurrence for this claim. -/
  identity : ExecutionIdentity
  /-- A closure observation attributed to the original executing boundary. -/
  quiet : Option Quiescence

/-- Reasserting the current gate is idempotent. A change needs exact
closure for every retained occurrence belonging to another instance. -/
@[expose] public def mayRebind (current : Option WorkerInstance) (target : WorkerInstance)
    (retained : List RetainedManagedClaim) : Prop :=
  current = some target ∨ ∀ claim ∈ retained,
    claim.instanceId = target ∨ maySettle claim.permission (some claim.identity) claim.quiet

/-- A foreign occurrence blocks a change until its own execution identity
has positive retirement evidence. Another occurrence of that same UID
cannot discharge the requirement. -/
public theorem rebind_foreign_closure {current : Option WorkerInstance} {target : WorkerInstance}
    {retained : List RetainedManagedClaim} {claim : RetainedManagedClaim}
    (changing : current ≠ some target) (recorded : claim ∈ retained)
    (foreign : claim.instanceId ≠ target) (allowed : mayRebind current target retained) :
    claim.permission = .retiredClaimed ∧ ∃ q, claim.quiet = some q ∧ q.identity = claim.identity :=
  consumed_settlement _ _ _ (((allowed.resolve_left changing) claim recorded).resolve_left foreign)

/-- Exact closure for each foreign occurrence is sufficient even with an
outstanding charge. Charge release is governed separately. -/
public theorem rebind_of_closure {current : Option WorkerInstance} {target : WorkerInstance}
    {retained : List RetainedManagedClaim}
    (closed : ∀ claim ∈ retained, claim.instanceId ≠ target →
      claim.permission = .retiredClaimed ∧ ∃ q, claim.quiet = some q ∧ q.identity = claim.identity) :
    mayRebind current target retained := by
  right
  intro claim recorded
  by_cases own : claim.instanceId = target
  · exact .inl own
  obtain ⟨retired, q, quiet, exactOccurrence⟩ := closed claim recorded own
  exact .inr (.inr ⟨retired, q, quiet, congrArg some exactOccurrence.symm⟩)

end Hydra.Agent.Recovery
