module

public import Hydra.Web.Jobsets.Durable

/-! Adapt durable registration to the caller-facing jobset service. -/

namespace Hydra.Web.Jobsets.DurableService

open Hydra.Jobset

/-- A receipt checked against all fields of the decoded trigger. The registry
must still attest that its unlabelled run belongs to this scope and token. -/
public abbrev Matched (scope : Scope) (token : String) (force : Bool) :=
  { r : DurableReceipt // r.scope = scope ∧ r.triggerId = token ∧ r.force = force }

/-- Check the retained request before sending the receipt to recovery. -/
@[expose] public def check (scope : Scope) (token : String) (force : Bool) (r : DurableReceipt) :
    Option (Matched scope token force) :=
  if h : r.scope = scope ∧ r.triggerId = token ∧ r.force = force then some ⟨r, h⟩ else none

/-- Register the original token and force request before waking recovery.
The reply describes registration, regardless of the wake's Boolean result. -/
public def trigger (service : DurableService) (reconcile : DurableReceipt → BaseIO Bool)
    (project name : String) (force : Bool) (token : Option String) : IO TriggerResult := do
  let some token := token.filter (fun value => !value.trimAscii.isEmpty)
    | return .identityRequired
  match ← service.register (project, name) token force with
  | .unknownJobset => return .unknown
  | .disabled => return .disabled
  | .conflict => return .triggerConflict
  | .exhausted => return .exhausted
  | .accepted receipt replayed =>
    let some matched := check (project, name) token force receipt
      | throw (IO.userError "jobset registration differs from trigger")
    discard <| reconcile matched.val
    return .registered matched.val.attempt.invocation.toNat replayed

/-- The command interface used by the remote gateway. -/
@[expose] public def gateway (service : DurableService) (list : IO (Array Summary))
    (read : String → String → IO (Option Detail)) (reconcile : DurableReceipt → BaseIO Bool) : Service :=
  { list, read, trigger := service.trigger reconcile }

end Hydra.Web.Jobsets.DurableService
