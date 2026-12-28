module

public import HydraCompletionApi.DispatchHandle
public import HydraCompletionApi.Store

/-!
A completion and the lifetime of its retained publication answer different
questions. The decision records which publication was accepted. A consumer
hold protects one reference during a subsequent use. Only the authority
that can admit a fresh completion and a new hold may fence reclamation.
-/

namespace Hydra.Completion.ManagedRetention

/-- Stable identity of one consumer use. A consumer reserves distinct
operation names for different uses and repeats the same name after loss. -/
public structure HoldId where
  /-- Name of the consumer within the retention authority. -/
  consumer : UInt64
  /-- Name of one use by that consumer. -/
  operation : UInt64
  deriving DecidableEq, Repr

/-- Disposition of an exact reference and dispatch preparation. -/
public inductive Staging where
  /-- This exact binding is durably registered and has an open lifetime. -/
  | staged
  /-- The reference and dispatch bind each other, and their lifetime is closed. -/
  | closed
  /-- No such dispatch exists or one side already has a different binding. -/
  | conflict
  deriving DecidableEq, Repr

/-- Result of acquiring a durable hold on a historical success reference. -/
public inductive Holding where
  /-- This exact use is held. An exact retry can recover a lost reply. -/
  | held
  /-- The named use already ended, including before an uncertain acquisition. -/
  | ended
  /-- The reference is unaccepted or has closed to new consumers. -/
  | unavailable
  deriving DecidableEq, Repr

/-- The immutable dispatch identity held in the completion authority. -/
public structure Owner (OperationId : Type) where
  /-- Generation served by this dispatch. -/
  key : Key
  /-- The durable grant operation within that generation. -/
  operation : OperationId
  deriving DecidableEq, Repr

/-- Eligibility to reclaim one exact retained binding. -/
public inductive Retirement (OperationId : Type) where
  /-- The authority has no matching retained binding. -/
  | unknown
  /-- The exact dispatch may still commit fresh success. -/
  | completionPending
  /-- New uses are now fenced and one or more earlier holds remain active. -/
  | consumersActive
  /-- The reference is closed and every admitted hold has ended. The owner
  identifies the exact dispatch authorized for physical reclamation. -/
  | ready (owner : Owner OperationId)
  deriving DecidableEq, Repr

/-- Atomic transitions of a single completion and reference authority.
The completion store permits a fresh success only for a confirmed open
reference staged for its exact winning grant. Retirement compares that grant
in its closing transition. Closure is permanent. Consumer holds and their
end markers survive restart. Calling an operation that ends a hold requires
positive evidence the named consumer's use has stopped. -/
public structure Authority (OperationId Claimant Descriptor Reference : Type) where
  /-- Guarded history for the same authority that stages references. -/
  completion : RecoverableStore OperationId Claimant Descriptor (Evidenced.Decision Reference)
  /-- Register an immutable preparation under its original exact dispatch. -/
  stage : Agent.ExecutionAuthority.Handle OperationId Claimant Descriptor → Reference → IO Staging
  /-- Record positive live retention evidence for a staged reference. The
  verifying bridge checks the exact backend reference before confirming it.
  False means the reference is unknown or has closed. -/
  confirm : Reference → IO Bool
  /-- Protect an accepted, still open reference with this exact use identity. -/
  acquire : Reference → HoldId → IO Holding
  /-- End the exact use. A later acquisition of the same use is refused.
  False means the reference itself was unknown. -/
  endUse : Reference → HoldId → IO Bool
  /-- Fence new grants of retention when the staged dispatch can no longer
  resolve successfully. Give reclamation authority only after every hold ends. -/
  retire : Reference → IO (Retirement OperationId)

/-- Physical reclamation for a reference whose authority already answered
`ready`. An uncertain effect is retried with the same reference. The backend
preserves release across retries and prevents delayed preparation from
reintroducing that released reference. -/
public structure Releaser (OperationId Reference : Type) where
  /-- End retention for this exact reference. -/
  release : Owner OperationId → Reference → IO Unit

/-- Reclaim through the authority's irreversible fence. A lost release
reply can be retried. Returning `ready` includes a completed backend release.
Any other result leaves the backend untouched. -/
public def reclaim (authority : Authority OperationId Claimant Descriptor Reference)
    (backend : Releaser OperationId Reference) (reference : Reference) :
    IO (Retirement OperationId) := do
  let result ← authority.retire reference
  if let .ready owner := result then backend.release owner reference
  return result

private def retireTogether [DecidableEq Op] (owner : Owner Op) (ref : Ref) :
    List (Authority Op Claimant Descriptor Ref) → IO (Retirement Op)
  | [] => pure (.ready owner)
  | a :: rest => do
    match ← a.retire ref with
    | .ready actual =>
      if actual = owner then retireTogether owner ref rest
      else throw (IO.userError "retention histories disagree on the release owner")
    | blocked => return blocked

/-- Reclaim one binding shared by a fixed, nonempty roster of histories.
Enroll every history able to commit or admit use of this binding and
exclude new aliases through release, including across retries. Every
history must recognize the reference and agree on the expected owner.
A refusal or error can leave earlier histories closed. Retry uncertain
effects with the same roster, owner, reference and release capability. -/
public def reclaimTogether [DecidableEq Op] (first : Authority Op Claimant Descriptor Ref)
    (others : List (Authority Op Claimant Descriptor Ref)) (backend : Releaser Op Ref)
    (owner : Owner Op) (ref : Ref) : IO (Retirement Op) :=
  reclaim {first with retire := fun r => retireTogether owner r (first :: others)} backend ref

end Hydra.Completion.ManagedRetention
