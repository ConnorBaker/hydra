module

public import HydraAdmission.SharedSubscribers
public import HydraAdmissionSQLite.Subscribers
import all HydraAdmissionSQLite.SharedRealization
import all HydraAdmission.SharedRealization

/-! A typed controller for the direct evidenced pool. The deployment owns
the policy, executor and history. Only requests cross the caller boundary. -/

namespace Hydra.Controller.SharedSubscribers

open Completion SharedRealization

/-- Provision the dedicated pool before issuing credentials for its history.
A replacement compares this identity with the previously authorized scope. -/
public def historySQLite (sqlite database : System.FilePath) (name : String) (slots : UInt64) :
    IO String := do
  let pool ← evidencePool sqlite database name slots true
  let some pin := pool.store.lineage | throw (IO.userError "unbound subscriber pool")
  return pin.identity

public structure Service (Credential Receipt Evidence : Type) where
  private mk ::
  private policy : Policy Credential Receipt
  private executor : Executor Evidence
  private scope : Scope
  private group : Group

variable {Credential Receipt Evidence : Type}

/-- Require authenticated admission to create or reopen the closed group.
Its lifetime permission covers cancellation of unissued work only. -/
public def openControllerSQLite (sqlite database : System.FilePath) (name : String) (slots : UInt64)
    (policy : Policy Credential Receipt) (executor : Executor Evidence)
    (scope : Scope) (credential : Credential) :
    IO (Option (Service Credential Receipt Evidence)) := do
  let some _ := authorize policy scope ⟨scope, credential, .register⟩ | return none
  let group ← openGroupSQLite sqlite database name slots scope.call.key scope.call.request.descriptor
    (scope.members.map (·, scope.call)) (some scope.history)
  return some ⟨policy, executor, scope, group⟩

namespace Service

variable (controller : Service Credential Receipt Evidence)

/-- Registration retries against this handle have already passed the immutable
terms check. All other accepted commands apply their own durable change. -/
public def request (q : Request Credential Receipt) : IO Bool :=
  submit controller.policy controller.scope (fun principal change => do
    match change with
    | .register => discard controller.group.observe
    | .withdraw key => controller.group.withdraw key principal
    | .acknowledge key token _ =>
      unless ← controller.group.acknowledge key token do
        throw (IO.userError "receipt outside the registered scope")) q

/-- Reconcile an issued attempt, including after a lost executor or settlement
reply. The observer must independently attest to completion and quiescence. -/
public def reconcile : IO Bool :=
  controller.group.recoverCompleted fun key dispatch => do
    let attempt := Attempt.mk controller.scope.history key dispatch
    return controller.executor.decision attempt (← controller.executor.inspect attempt)

/-- One controller pass. Replacements race for the single issuance update.
A failed start reply leaves the issued operation for inspection. -/
public def advance : IO Unit := do
  let group := controller.group
  if let some pending ← group.prepare then
    if let some lease ← pending.issue then
      controller.executor.start ⟨controller.scope.history, lease.key, lease.dispatch⟩
  discard <| group.cancelUnused
  discard <| controller.reconcile

/-- Read the still-live reasons and receipts independently of the executor. -/
public def subscribers : IO (List (Key × String) × List (Key × String)) :=
  controller.group.observe

/-- Observe the accepted decision for this execution. -/
public def result : IO (Evidenced.Observation ByteArray) :=
  controller.group.history

end Service

end Hydra.Controller.SharedSubscribers
