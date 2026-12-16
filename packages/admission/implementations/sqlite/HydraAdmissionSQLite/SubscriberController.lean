module

public import HydraAdmission.SharedSubscribers
public import HydraAdmissionSQLite.Subscribers
import all HydraAdmissionSQLite.Subscribers
import HydraCompletionSQLite.History
import HydraSql.Batch
public import HydraSessions.AuthorityCall.Projection
import all HydraSessions.AuthorityCall
import HydraFoundation.EST
import all Init.System.ST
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

local notation "World" => ST.Internal.Void IO.RealWorld

/-- The exact read and guarded write behind a successful held withdrawal.
The write retains issuance and all receipts. Interpreting the query at
commit requires the pinned database and its transaction semantics. -/
public def HeldEdit (attempt : Attempt) (key : Key) (owner : String)
    (old : List (Key × String)) (s t : World) : Prop :=
  let group := controller.group
  ∃ state u,
    group.roster.members = controller.scope.members ∧
    group.roster.execution = controller.scope.call ∧
    group.pool.store.lineage.map (·.identity) = some attempt.history ∧
    group.read s = .ok state u ∧ state.issued ∧
    old = (state.ledger group.roster).reasons state.receipts ∧
    (remove group state key owner).paid = state.paid ∧
    (remove group state key owner).issued ∧
    group.query (heldEdit group attempt state (remove group state key owner)) u = .ok "applied" t

private theorem removed (group : Group) (state : Snapshot) (key : Key) (owner : String) :
    (remove group state key owner).ledger group.roster =
      (state.ledger group.roster).withdraw key owner := by
  simp only [remove, Snapshot.ledger, List.map_map]
  unfold SharedAdmission.Ledger.withdraw
  split <;> simp [Function.comp_def, idOf]

/-- Authentication against the configuration of this trusted service. -/
public def Authenticated (requested : Scope) (credential : Credential) (key : Key)
    (owner : String) : Prop :=
  requested = controller.scope ∧
    controller.policy.authenticate ⟨requested, credential, .withdraw key⟩ = some owner

/-- The caller owns this subscriber generation for this scope. Its
successful conditional edit removes exactly its reasons. A lost reply
does not give this implication in reverse. -/
public theorem withdrawHeld_success {requested : Scope} {credential : Credential} {key : Key}
    {attempt : Attempt} {remaining : List (Key × String)} {s t : World}
    (ok : controller.withdrawHeld requested credential key attempt s = .ok (some remaining) t) :
    attempt = requested.attempt ∧
    ∃ owner old, controller.Authenticated requested credential key owner ∧
      (∃ member ∈ requested.members, member.key = key ∧ member.owner = owner) ∧
      controller.HeldEdit attempt key owner old s t ∧
      remaining = old.filter fun r => decide (r.1 ≠ key) := by
  unfold withdrawHeld at ok
  cases authorized : authorizeHeld controller.policy controller.scope requested credential key attempt <;>
    rw [authorized] at ok <;> try cases ok
  rename_i owner
  dsimp only at ok
  split at ok <;> try cases ok
  rename_i matchesScope
  obtain ⟨state, u, read, rest⟩ := EST.bind_ok.mp ok
  split at rest <;> try cases rest
  rename_i issued
  obtain ⟨reply, _, applied, rest⟩ := EST.bind_ok.mp rest
  split at rest <;> cases rest
  subst reply
  obtain ⟨bound, same, auth, member⟩ := (authorizeHeld_iff ..).mp authorized
  refine ⟨by rw [same]; exact bound, owner,
    (state.ledger controller.group.roster).reasons state.receipts, ⟨same, auth⟩, by rw [same]; exact member, ?_, ?_⟩
  · exact ⟨state, u, matchesScope.1, matchesScope.2.1, matchesScope.2.2, read, issued,
      rfl, rfl, issued, applied⟩
  · rw [removed]
    exact (held_reasons _ _ authorized (state.ledger controller.group.roster) state.receipts matchesScope.1).2

open Hydra.Protocol

/-- A conditional call records the scope, credential, subscriber and exact
attempt together. A miss carries no assertion about current demand. -/
public structure HeldRequest (Credential : Type) where
  /-- Complete scope retained by the caller. -/
  scope : Scope
  /-- Credential for this withdrawal. -/
  credential : Credential
  /-- Subscriber request and generation. -/
  key : Key
  /-- Exact execution observed by the caller. -/
  attempt : Attempt

/-- A positive answer requires the authenticated matching edit, while
a refusal or a stale comparison may return no observation. -/
public def HeldAnswer (q : HeldRequest Credential) (reply : Option (List (Key × String))) : Prop :=
  match reply with
  | none => True
  | some remaining =>
    let ⟨requested, credential, key, attempt⟩ := q
    attempt = requested.attempt ∧
    ∃ owner old, controller.Authenticated requested credential key owner ∧
      (∃ member ∈ requested.members, member.key = key ∧ member.owner = owner) ∧
      (∃ s t, controller.HeldEdit attempt key owner old s t) ∧
      remaining = old.filter fun r => decide (r.1 ≠ key)

/-- Project the completed conditional exchange to the caller of this
service. Exceptions, including lost acknowledgements, have no such reply. -/
public theorem withdrawHeld_projected (q : HeldRequest Credential)
    (old : AuthorityCall.Value (HeldRequest Credential) (Option (List (Key × String))))
    {reply : Option (List (Key × String))} {s t : World}
    (ok : controller.withdrawHeld q.scope q.credential q.key q.attempt s = .ok reply t) :
    AuthorityCall.Projected controller.HeldAnswer q old [.request q, .response reply] := by
  apply AuthorityCall.projected_iff.mpr
  refine ⟨reply, RequestReply.response_trace ?_⟩
  cases reply with
  | none => trivial
  | some remaining =>
    obtain ⟨bound, owner, reasons, auth, member, edit, result⟩ := controller.withdrawHeld_success ok
    exact ⟨bound, owner, reasons, auth, member, ⟨s, t, edit⟩, result⟩

end Service

end Hydra.Controller.SharedSubscribers
