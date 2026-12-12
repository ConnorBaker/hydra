module

public import Hydra.Controller.RemoteEvaluationWork.NamedCapacity
import all Hydra.Controller.RemoteEvaluationWork

namespace Hydra.Controller.NamedEvaluationConsumer

open Hydra.Completion
open Hydra.Controller.RemoteEvaluationWork

/-- Advance one exact evaluator grant. A pending journal permits a Start
retry only under a current dispatch. Settlement can instead concern an
older hold. Reserve the cancellation marker even on routes where prelaunch
has since been disabled, so a lost receipt cannot weaken recovery policy. -/
public def advance (store : ResourceReservation.Store) (endpoint : Endpoint StartFailure)
    (call : GrantCall) (assignment : Authorized.Assignment) (quiescent : Seal → IO Bool)
    (enablePrelaunch : Bool := false) : IO Unit := do
  match ← NamedCapacity.settleSuperseded store endpoint call assignment quiescent enablePrelaunch with
  | .ok .open =>
    match ← NamedCapacity.begin store endpoint call with
    | .ok _ | .error .notDispatched => pure ()
    | .error _ => throw (IO.userError "could not obtain the original evaluator Start observation")
  | .ok (.awaitingQuiescence _) | .ok (.settled ..) => pure ()
  | .error _ => throw (IO.userError "could not observe the exact granted evaluator terminal")

/-- A replacement preserves the provisioned inputs and moves to a higher
attempt in the same invocation, with distinct token and grant operation. -/
@[expose] public def validReplacement (old next : Descriptor) (operation nextOperation : UInt64) : Bool :=
  old.attempt.invocation == next.attempt.invocation && old.attempt.number < next.attempt.number &&
  old.operation != next.operation && operation != nextOperation && old.profile == next.profile &&
  old.profileBinding == next.profileBinding && old.authority == next.authority && next.requiresAuthority

private def granted (assignment : Authorized.Assignment) (result : GrantRecovery.Result) :
    IO Authorized.Assignment := do
  let .recorded (.granted successor) := result
    | throw (IO.userError "replacement operation conflicts with an earlier call or lost the comparison")
  unless successor == assignment + 1 do throw (IO.userError "unexpected replacement assignment")
  return successor

/-- Explicit operator authorization to replace one open headless evaluation.
The caller owns a fresh token and attempt across all writers and retains this
request for retry. The journal and dispatch checks are separate observations.
They do not establish a producer's death. The grant comparison commits only
against the designated pending assignment with capacity for the entire new
demand. It neither starts work nor releases the old charge. Exact replay
recovers the receipt even after further replacement or terminal settlement. -/
public def replace {id : Hydra.Evaluator.JournalAuthority.Id} (store : ResourceReservation.Store)
    (route : Protected StartFailure id)
    (old : GrantCall) (assignment : Authorized.Assignment) (nextAttempt nextOperation : UInt64)
    (nextToken : ByteArray) : IO Authorized.Assignment := do
  let .ok (prior, recorded) ← NamedCapacity.confirm store (.bound route) old
    | throw (IO.userError "missing exact predecessor grant")
  unless recorded == assignment do throw (IO.userError "incorrect predecessor assignment")
  let next ← IO.ofExcept (Descriptor.create ⟨prior.attempt.invocation, nextAttempt⟩ prior.authority
    prior.profile prior.profileBinding.toUTF8 nextToken (requiresAuthority := true))
  unless validReplacement prior next old.operation nextOperation do
    throw (IO.userError "replacement needs a higher attempt, fresh token and distinct grant operation")
  let binding ← IO.ofExcept (ResourceReservation.Binding.decode old.request.descriptor)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode { binding with work := next.encode })
  let request := { old.request with expected := some assignment, descriptor }
  if let some result ← store.authority.lookupGrantReceipt old.key nextOperation request then
    return ← granted assignment result
  -- An identical concurrent call may already have won after our receipt
  -- lookup. Recover it if any later observation invalidates a fresh attempt.
  let refused := fun message => do
    if let some result ← store.authority.lookupGrantReceipt old.key nextOperation request then
      return ← granted assignment result
    throw (IO.userError message)
  let original : GrantRecovery.Dispatch UInt64 UInt64 String :=
    ⟨old.operation, old.request.claimant, assignment, old.request.descriptor⟩
  unless (← store.winnerWhileHeld old.key original) = some original &&
      (← store.authority.dispatch old.key) = some original do
    return ← refused "replacement requires the exact charged current predecessor"
  if exact : prior.authority = id.val then
    let .ok none ← observeSeal (descriptor := prior) (.bound route exact) old assignment
      | return ← refused "replacement requires the original open attributed journal"
    let .unknown ← route.reader.reader.readPage next.attempt 0 1
      | return ← refused "replacement attempt is not unused"
    match ← store.authority.grant old.key nextOperation request with
    | .reservationRefused => throw (IO.userError "insufficient capacity for both evaluator attempts")
    | .grant result => granted assignment result
  else throw (IO.userError "wrong replacement authority")

end Hydra.Controller.NamedEvaluationConsumer
