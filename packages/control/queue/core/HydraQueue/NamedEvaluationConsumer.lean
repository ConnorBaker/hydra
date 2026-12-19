module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity

namespace Hydra.Controller.NamedEvaluationConsumer

open Hydra.Completion
open Hydra.Controller.RemoteEvaluationWork

/-- Advance one exact evaluator grant. A pending journal permits a Start
retry only under a current dispatch. Settlement can instead concern an
older hold. Reserve the cancellation marker even on routes where prelaunch
has since been disabled, so a lost receipt cannot weaken recovery policy. -/
public def advanceWithPolicy (decode : Hydra.Evaluator.ExecutionDecoder) (store : ResourceReservation.Store)
    (endpoint : Endpoint StartFailure)
    (call : GrantCall) (assignment : Authorized.Assignment) (quiescent : Seal → IO Bool)
    (enablePrelaunch : Bool) (policy : Option (FailurePolicy call assignment)) : IO Unit := do
  match ← NamedCapacity.settleSupersededWithPolicy decode store endpoint call assignment quiescent enablePrelaunch policy with
  | .ok .open =>
    match ← NamedCapacity.begin store endpoint call with
    | .ok _ | .error .notDispatched => pure ()
    | .error _ => throw (IO.userError "could not obtain the original evaluator Start observation")
  | .ok (.awaitingQuiescence _) | .ok (.withheldDecision _) | .ok (.settled ..) => pure ()
  | .error _ => throw (IO.userError "could not observe the exact granted evaluator terminal")

/-- Advance work using the original one-shot evaluator interpretation. -/
public def advance (decode : Hydra.Evaluator.ExecutionDecoder) (store : ResourceReservation.Store)
    (endpoint : Endpoint StartFailure) (call : GrantCall) (assignment : Authorized.Assignment) (quiescent : Seal → IO Bool)
    (enablePrelaunch : Bool := false) : IO Unit :=
  advanceWithPolicy decode store endpoint call assignment quiescent enablePrelaunch none

private def granted (assignment : Authorized.Assignment) (result : GrantRecovery.Result) :
    IO Authorized.Assignment := do
  let .recorded (.granted successor) := result
    | throw (IO.userError "replacement operation conflicts with an earlier call or lost the comparison")
  unless successor == assignment + 1 do throw (IO.userError "unexpected replacement assignment")
  return successor

private def prepareReplacement {id : Hydra.Evaluator.JournalAuthority.Id}
    (prior : Descriptor) (recorded assignment : Authorized.Assignment)
    (target : Hydra.Evaluator.JournalAuthority.Id) (successorClaimant : UInt64)
    (old : GrantCall) (nextAttempt nextOperation : UInt64) (nextToken : ByteArray)
    (distinctTargetRequired : Bool) : Except String (Descriptor × String) := do
  unless recorded == assignment do throw "incorrect predecessor assignment"
  if distinctTargetRequired && target.val == id.val then
    throw "explicit replacement requires a distinct journal authority"
  unless successorClaimant == old.request.claimant do
    throw "replacement requires the original claimant"
  let next ← Descriptor.create ⟨prior.attempt.invocation, nextAttempt⟩ target.val
    prior.profile prior.profileBinding.toUTF8 nextToken (requiresAuthority := true)
  unless validReplacement prior next old.operation nextOperation target.val do
    throw "replacement needs a higher attempt, fresh token and distinct grant operation"
  let binding ← ResourceReservation.Binding.decode old.request.descriptor
  let descriptor ← ResourceReservation.Binding.encode { binding with work := next.encode }
  return (next, descriptor)

/-- Explicit operator authorization to replace one headless evaluation.
By default the original journal must report an open attempt. An explicit
distinct protected destination authorizes overlap without any observation
of the old producer, even if the original journal is permanently lost.
The caller owns a fresh token and attempt across all writers and retains this
request for retry. The journal and dispatch checks are separate observations.
They do not establish a producer's death. The grant comparison commits only
against the designated pending assignment with capacity for the entire new
demand. It neither starts work nor releases the old charge. Exact replay
recovers the receipt even after further replacement or terminal settlement. -/
public def replace {id : Hydra.Evaluator.JournalAuthority.Id} (decode : Hydra.Evaluator.ExecutionDecoder)
    (store : ResourceReservation.Store)
    (route : Protected StartFailure id)
    (old : GrantCall) (assignment : Authorized.Assignment) (nextAttempt nextOperation : UInt64)
    (nextToken : ByteArray)
    (destination : Option ((target : Hydra.Evaluator.JournalAuthority.Id) × Protected StartFailure target) := none) :
    IO Authorized.Assignment := do
  let .ok (prior, recorded) ← NamedCapacity.confirm store (.bound route) old
    | throw (IO.userError "missing exact predecessor grant")
  let ⟨target, successor⟩ := destination.getD ⟨id, route⟩
  let (next, descriptor) ← IO.ofExcept (prepareReplacement (id := id) prior recorded assignment target
    successor.claimant old nextAttempt nextOperation nextToken destination.isSome)
  let request := { old.request with expected := some assignment, descriptor }
  if let some result ← store.authority.lookupGrantReceipt old.key nextOperation request then
    return ← granted assignment result
  -- An identical concurrent call may already have won after our receipt
  -- lookup. Recover it if any later observation invalidates a fresh attempt.
  let checked ← (do
    let original : GrantRecovery.Dispatch UInt64 UInt64 String :=
      ⟨old.operation, old.request.claimant, assignment, old.request.descriptor⟩
    unless (← store.winnerWhileHeld old.key original) = some original &&
        (← store.authority.dispatch old.key) = some original do
      throw "replacement requires the exact charged current predecessor"
    if destination.isNone then
      if exact : prior.authority = id.val then
        let .ok none ← observeSeal decode (descriptor := prior) (.bound route exact) old assignment
          | throw "replacement requires the original open attributed journal"
      else
        ExceptT.lift (throw (IO.userError "wrong replacement authority"))
    let .unknown ← successor.reader.reader.readPage next.attempt 0 1
      | throw "replacement attempt is not unused"
    pure () : ExceptT String IO Unit).run
  if let .error message := checked then
    if let some result ← store.authority.lookupGrantReceipt old.key nextOperation request then
      return ← granted assignment result
    throw (IO.userError message)
  match ← store.authority.grant old.key nextOperation request with
  | .reservationRefused => throw (IO.userError "insufficient capacity for both evaluator attempts")
  | .grant result => granted assignment result

end Hydra.Controller.NamedEvaluationConsumer
