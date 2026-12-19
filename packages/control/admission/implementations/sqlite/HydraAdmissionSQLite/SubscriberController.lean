module

public import HydraAdmission.SharedSubscribers
public import HydraAdmissionSQLite.Subscribers
import all HydraAdmissionSQLite.Subscribers
import HydraCompletionSQLite.History
import HydraSqlApi.Batch
import all HydraAdmissionSQLite.SharedRealization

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

private def remove (group : Group) (state : Snapshot) (key : Key) (owner : String) : Snapshot :=
  let next := (state.ledger group.roster).withdraw key owner
  {state with withdrawn := next.withdrawn.map idOf}

-- Use the pinned subscriber transaction. The winning grant, launch,
-- charge, terms and journal must all match at the same write.
private def heldEdit (group : Group) (attempt : Attempt) (before after : Snapshot) : Array String :=
  let d := attempt.dispatch
  let held := s!"EXISTS (
    SELECT 1 FROM hydra_reserved_evidenced_requests AS r
    JOIN hydra_reserved_evidenced_grants AS g USING (request_id, generation)
    JOIN hydra_evidenced_worker_launches AS l USING (request_id, generation, assignment)
    WHERE {SQLiteHistory.keyCondition attempt.key "r."} AND r.state = 'pending'
      AND r.winning_operation = g.operation AND g.operation = '{d.operation}'
      AND g.claimant = '{d.claimant}' AND g.expected IS NULL
      AND g.assignment = '{d.assignment}' AND g.descriptor = X'{Hydra.Sql.encodeBlob d.descriptor.toUTF8}'
      AND g.slot_held = 1 AND l.state = 'claimed')"
  #[s!"UPDATE hydra_shared_groups SET snapshot = X'{after.encode}'
       WHERE {group.condition} AND snapshot = X'{before.encode}' AND {held};
       SELECT CASE WHEN changes() = 1 AND snapshot = X'{after.encode}' AND {held}
                   THEN 'applied' ELSE 'miss' END
       FROM hydra_shared_groups WHERE {group.condition};"]

/-- Fresh observation of the durable handoff. Absence covers both unissued
work and ordinary leases. Neither can be prevented by this protocol. -/
public def handoff : IO (Option Handoff) := do
  return (← controller.group.read).handoff?

/-- Opt in at the issue cut. No executable lease escapes this operation.
Until this edit wins, another controller can still issue an ordinary lease. -/
public def offer : IO Bool := do
  let group := controller.group
  let some _ ← group.prepare | return false
  let state ← group.read
  unless Group.mayIssue (state.ledger group.roster) state.receipts state.issued do return false
  let after := {state with issued := true, handoff? := some .offered}
  return (← group.query (heldEdit group controller.scope.attempt state after)) == "applied"

private def compete (attempt : Attempt) (proposal : Handoff) : IO Bool := do
  unless attempt = controller.scope.attempt do return false
  let group := controller.group
  let state ← group.read
  unless state.issued do return false
  let some original := state.handoff? | return false
  let reasons := (state.ledger group.roster).reasons state.receipts
  unless Handoff.choose attempt original (!reasons.isEmpty)
      (controller.policy.preventOffered controller.scope) proposal do return false
  let after := {state with handoff? := some proposal}
  return (← group.query (heldEdit group attempt state after)) == "applied"

/-- Only a producer created with live demand calls the executor. Later
withdrawal cannot disable that permission. A lost reply, even before the
physical start, leaves the attempt for independent reconciliation. -/
public def beginOffered (attempt : Attempt) : IO Bool := do
  unless ← controller.compete attempt .begun do return false
  controller.executor.start attempt
  return true

/-- Supervisor operation. Only close an issued offer before any producer
won. A miss includes concurrent edits. No running process is interrupted. -/
public def prevent (attempt : Attempt) : IO Bool :=
  controller.compete attempt .prevented

/-- Replay a durable never-start decision through resolution and release.
No permission is issued and no executor result is manufactured. -/
public def recoverPrevented : IO Bool := do
  let group := controller.group
  let state ← group.read
  unless state.issued ∧ state.handoff? = some .prevented ∧
      (state.ledger group.roster).reasons state.receipts = [] do return false
  let call := group.roster.execution
  group.pool.recoverCompleted call.key call.request.descriptor fun observed =>
    pure (if observed == group.dispatch then some .cancelled else none)

/-- Withdraw one reason only while this exact issued dispatch is pending
and charged. A successful reply reports the remaining reasons at that cut.
A miss includes stale snapshots and can be retried. No reply attests to
physical activity, cancellation, settlement or slot release. -/
public def withdrawHeld (requested : Scope) (credential : Credential) (key : Key)
    (attempt : Attempt) : IO (Option (List (Key × String))) := do
  let some owner := authorizeHeld controller.policy controller.scope requested credential key attempt
    | return none
  let group := controller.group
  unless group.roster.members = controller.scope.members ∧ group.roster.execution = controller.scope.call ∧
      (group.pool.store.lineage.map (·.identity)) = some attempt.history do return none
  let before ← group.read
  unless before.issued do return none
  let after := remove group before key owner
  let reply ← group.query (heldEdit group attempt before after)
  unless reply = "applied" do return none
  return some ((after.ledger group.roster).reasons after.receipts)

end Service

end Hydra.Controller.SharedSubscribers
