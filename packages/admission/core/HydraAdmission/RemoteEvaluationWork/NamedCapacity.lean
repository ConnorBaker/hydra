module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
public import HydraAdmission.RemoteEvaluationWork.FailurePolicy
import all HydraAdmission.RemoteEvaluationWork

/-! A caller of the named-capacity authority can run an evaluator using the
same exact prepared call. Only the evaluator-facing interpreter strips the
resource envelope. -/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity

open Hydra.Completion.ResourceReservation (Store)

/-- Recover the original evaluator work and assignment for an exact grant.
The attributed journal remains readable after physical settlement. -/
public def confirm (store : Store) (endpoint : Endpoint StartFailure) (call : GrantCall) :
    IO (Except (Error StartFailure) (Descriptor × Hydra.Completion.Authorized.Assignment)) :=
  confirmUsing interpret store.authority endpoint call

/-- Start named-capacity work with the original charged dispatch. -/
public def begin (store : Store) (endpoint : Endpoint StartFailure) (call : GrantCall) :
    IO (Except (Error StartFailure) Hydra.Evaluator.Profiles.Admission) :=
  beginUsing interpret store.authority endpoint call

/-- Interpret ordinary producer outcomes without changing the resource envelope.
A reserved prelaunch marker requires the separate protected fence and
receipt checks in `settleSuperseded`. -/
public def settleWith [DecidableEq Recorded] (adapter : TerminalAdapter Recorded Result Join)
    (store : Store) (endpoint : Endpoint StartFailure) (call : GrantCall)
    (quiescent : SealOf Result Join → IO Bool) : IO (Except (Error StartFailure) (SettlementOf Result Join)) :=
  settleUsing adapter interpret store.authority endpoint call quiescent

/-- Settle the charged attempt using the same exact grant descriptor and a
positive whole-attempt quiescence observation. -/
public def settle (decode : Hydra.Evaluator.ExecutionDecoder) (store : Store)
    (endpoint : Endpoint StartFailure) (call : GrantCall)
    (quiescent : Seal → IO Bool) : IO (Except (Error StartFailure) Settlement) :=
  settleWith (executionAdapter decode) store endpoint call quiescent

open Hydra.Evaluator

/-- Opt in to fencing an unused, superseded attempt. The authority must
retain an immutable grant history with strictly advancing assignments.
Every writer must reserve distinct journal attempts across all grants,
including other keys and future replacements. Authority labels must name
disjoint journals with durable admission and receipt retention. Comparing
the observed winner catches a direct collision but cannot enforce those
deployment invariants.

Ordinary seals still require the supplied physical evidence. For an absent
attempt or the reserved marker we need both an atomic fence receipt and
the corresponding durable observation. An ordinary preparation failure
with the same marker may therefore retain a charge indefinitely.
An opt-in policy sees only a confirmed command failure for the receipt.
Abstention keeps the original hold available for recovery. -/
public def settleSupersededWithPolicy (decode : ExecutionDecoder) (store : Store)
    (endpoint : Endpoint StartFailure)
    (call : GrantCall) (assignment : Hydra.Completion.Authorized.Assignment)
    (quiescent : Seal → IO Bool) (enablePrelaunch : Bool)
    (policy : Option (FailurePolicy call assignment)) : IO (Except (Error StartFailure) Settlement) := do
  let ⟨descriptor, checked, recorded⟩ ← match ← checkedUsing interpret store.authority endpoint call with
    | .ok checked => pure checked
    | .error error => return .error error
  unless recorded == assignment do return .error .unconfirmedGrant
  match ← observeSeal decode checked call assignment with
  | .error (.journal .unknownAttempt) => pure ()
  | .error cause => return .error cause
  | .ok none => return .ok .open
  | .ok (some evidence) =>
    unless evidence.terminal.outcome == Prelaunch.outcome do
      if let some classify := policy then
        match outcome : evidence.terminal.outcome with
        | .commandFailed code diagnostic =>
          if exact : evidence.call = call ∧ evidence.assignment = assignment then
            unless ← quiescent evidence do return .ok (.awaitingQuiescence evidence)
            let .definitive ← classify ⟨⟨evidence, code, diagnostic, outcome⟩, exact.1, exact.2⟩
              | return .ok (.withheldDecision evidence)
            return .ok (← settleSeal (executionAdapter decode).proposal store.authority evidence (fun _ => pure true))
          return .error .unconfirmedSeal
        | _ => pure ()
      return .ok (← settleSeal (executionAdapter decode).proposal store.authority evidence quiescent)
    if !enablePrelaunch then return .ok (.awaitingQuiescence evidence)
  unless enablePrelaunch do return .ok .open
  let .bound route _ := checked | return .ok .open
  let some winner ← store.winnerWhileHeld call.key
      ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩
    | return .ok .open
  unless assignment < winner.assignment && winner.operation != call.operation do return .ok .open
  let successor ← match interpret winner.descriptor with
    | .ok decoded => pure decoded
    | .error message => return .error (.invalidDescriptor message)
  if successor.authority = descriptor.authority ∧ successor.attempt = descriptor.attempt then
    return .error .sharedAttempt
  let request : Prelaunch.Request :=
    ⟨descriptor.attempt, descriptor.profile, descriptor.profileBinding.toUTF8, descriptor.operation⟩
  if let .error message := request.validate then return .error (.invalidDescriptor message)
  let receipt ← match ← route.prelaunch request with
    | .error cause => return .error (.prelaunch cause)
    | .ok receipt => pure receipt
  match receipt.value with
  | .occupied => return .ok .open
  | .conflict => return .error .sharedAttempt
  | .created | .replayed => pure ()
  let evidence ← match ← observeSeal decode checked call assignment with
    | .error error => return .error error
    | .ok none => return .error .unconfirmedSeal
    | .ok (some checked) => pure checked
  unless evidence.terminal.reportCount == 0 && evidence.terminal.outcome == Prelaunch.outcome &&
      evidence.joined.isNone do return .error .unconfirmedSeal
  let .stale ← store.authority.resolve call.key call.request.claimant assignment .failed
    | return .error .unconfirmedGrant
  return .ok (.settled evidence .stale (← store.authority.release call.key assignment))

/-- Settle using the original one-shot evaluator interpretation. -/
public def settleSuperseded (decode : ExecutionDecoder) (store : Store) (endpoint : Endpoint StartFailure)
    (call : GrantCall) (assignment : Hydra.Completion.Authorized.Assignment)
    (quiescent : Seal → IO Bool) (enablePrelaunch := true) : IO (Except (Error StartFailure) Settlement) :=
  settleSupersededWithPolicy decode store endpoint call assignment quiescent enablePrelaunch none

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity
