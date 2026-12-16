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


/-- The logical state of one closed roster at a subscriber edit. -/
public structure Cut where
  /-- Full execution, members and withdrawn generations. -/
  ledger : SharedAdmission.Ledger String String UInt64 UInt64 String
  /-- Independent receipts in journal order. -/
  paid : List (Key × String)
  /-- A lease may have escaped once this bit is set. -/
  issued : Bool

private def cut (group : Group) (state : Snapshot) : Cut :=
  ⟨state.ledger group.roster, state.receipts, state.issued⟩

/-- Successful compare and update of the entire subscriber snapshot.
Interpreting this as one commit needs faithful pinned SQLite transactions. -/
public def Applied (group : Group) (before after : Cut) : Prop :=
  ∃ old new s u t, group.read s = .ok old u ∧
    group.query (group.update old new) u = .ok "applied" t ∧
    before = cut group old ∧ after = cut group new

private theorem edit_success {group : Group} {change : Snapshot → Snapshot × α}
    {reply : α} {s t : World} (ok : group.edit change s = .ok reply t) :
    ∃ old, Applied group (cut group old) (cut group (change old).1) ∧ (change old).2 = reply := by
  obtain ⟨⟨reply, source⟩, _, _, final⟩ := EST.bind_ok.mp ok
  cases final
  obtain ⟨x, y, step⟩ := source
  obtain ⟨old, u, read, write⟩ := EST.bind_ok.mp step
  obtain ⟨answer, _, applied, done⟩ := EST.bind_ok.mp write
  split at done
  · rename_i yes
    cases done
    exact ⟨old, ⟨_, _, _, _, _, read, by rw [applied, eq_of_beq yes], rfl, rfl⟩, rfl⟩
  · split at done <;> cases done

/-- The installed controller refers to the members of its authenticated scope. -/
public def Aligned : Prop :=
  controller.group.roster.members = controller.scope.members

/-- Opening an authenticated controller fixes the exact member order. -/
public theorem opened {sqlite database name slots policy executor scope credential s t}
    (ok : openControllerSQLite sqlite database name slots policy executor scope credential s =
      .ok (some controller) t) : controller.Aligned := by
  unfold openControllerSQLite at ok
  cases h : authorize policy scope ⟨scope, credential, .register⟩ <;> rw [h] at ok <;> try cases ok
  obtain ⟨group, _, bound, done⟩ := EST.bind_ok.mp ok
  cases done
  unfold openGroupSQLite at bound
  let call : Submission := ⟨scope.call.key, 0, ⟨0, none, scope.call.request.descriptor⟩⟩
  cases registered : SharedAdmission.Ledger.register call (scope.members.map (·, scope.call)) <;>
    erw [registered] at bound <;> try cases bound
  rename_i roster
  have members : roster.members = scope.members := by
    unfold SharedAdmission.Ledger.register at registered
    dsimp only at registered
    split at registered <;> cases registered
    simp [Function.comp_def]
  dsimp only at bound
  repeat' obtain ⟨_, _, _, bound⟩ := EST.bind_ok.mp bound
  rename_i pool _ _
  cases pin : pool.store.lineage <;> rw [pin] at bound <;> try cases bound
  dsimp only at bound
  split at bound <;> try cases bound
  obtain ⟨_, _, _, bound⟩ := EST.bind_ok.mp bound
  split at bound <;> cases bound
  exact members

/-- One edit of the installed closed roster. -/
public def Edit (before after : Cut) : Prop := Applied controller.group before after

/-- Remaining unpaid, unwithdrawn occurrences at this cut. -/
public def Cut.reasons (state : Cut) := state.ledger.reasons state.paid

/-- Ordinary authenticated withdrawal also works before issuance. The
accepted edit preserves the issue bit and every independent receipt. -/
public theorem withdraw_success {requested : Scope} {credential : Credential} {key : Key}
    {s t : World} (aligned : controller.Aligned)
    (ok : controller.request ⟨requested, credential, .withdraw key⟩ s = .ok true t) :
    ∃ owner before after, controller.Authenticated requested credential key owner ∧
      (∃ member ∈ requested.members, member.key = key ∧ member.owner = owner) ∧
      controller.Edit before after ∧ after.ledger = before.ledger.withdraw key owner ∧
      after.paid = before.paid ∧ after.issued = before.issued ∧
      after.reasons = before.reasons.filter fun r => decide (r.1 ≠ key) := by
  unfold request at ok
  obtain ⟨owner, authorized, applied⟩ := (submit_success_iff ..).mp ok
  obtain ⟨same, auth, member⟩ := (withdraw_iff ..).mp authorized
  change controller.group.withdraw key owner _ = _ at applied
  unfold Group.withdraw at applied
  obtain ⟨state, edit, _⟩ := edit_success applied
  refine ⟨owner, cut controller.group state, cut controller.group (remove controller.group state key owner),
    ⟨same, auth⟩, by rw [same]; exact member, edit, removed .., rfl, rfl, ?_⟩
  have held : authorizeHeld controller.policy controller.scope requested credential key
      controller.scope.attempt = some owner :=
    (authorizeHeld_iff ..).mpr ⟨rfl, same, auth, member⟩
  simp only [Cut.reasons, cut, removed]
  exact (held_reasons _ _ held (state.ledger controller.group.roster) state.receipts aligned).2

/-- A continuation of subscriber edits at one immutable execution. -/
public structure Cut.Extends (before after : Cut) : Prop where
  /-- Execution terms stay fixed. -/
  same : after.ledger.execution = before.ledger.execution
  /-- No late subscriber joins the group. -/
  fixed : after.ledger.members = before.ledger.members
  /-- No generation reopens demand. -/
  withdrawn : before.ledger.withdrawn ⊆ after.ledger.withdrawn
  /-- Every verified receipt survives. -/
  paid : before.paid ⊆ after.paid
  /-- An issued lease remains issued. -/
  issued : before.issued → after.issued

/-- A successful issuance witnesses one particular accepted update, its
live occurrence and the lease for that group's execution. -/
public def Issued (pending : Group.Pending) (before : Cut)
    (lease : Lease (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)) : Prop :=
  Applied pending.group before {before with issued := true} ∧
    before.issued = false ∧ (∃ reason, reason ∈ before.reasons) ∧
    lease.key = before.ledger.execution.key ∧ lease.dispatch = pending.group.dispatch ∧
    ∃ s u, pending.group.claimed s = .ok true u

/-- The pending handle cannot return a lease on a failed comparison. -/
public theorem issue_success {pending : Group.Pending} {lease} {s t : World}
    (ok : pending.issue s = .ok (some lease) t) :
    ∃ before, Issued pending before lease := by
  unfold Group.Pending.issue at ok
  obtain ⟨claimed, _, observed, rest⟩ := EST.bind_ok.mp ok
  cases claimed <;> try cases rest
  obtain ⟨issued, _, edited, done⟩ := EST.bind_ok.mp rest
  cases issued
  · obtain ⟨_, _, _, impossible⟩ := EST.bind_ok.mp done
    cases impossible
  cases done
  obtain ⟨old, applied, issued⟩ := edit_success edited
  split at issued <;> cases issued
  rename_i check
  rw [ite_eq_left check] at applied
  obtain ⟨fresh, live⟩ := (Group.mayIssue_iff ..).mp check
  exact ⟨cut pending.group old, applied, fresh, live, rfl, rfl, _, _, observed⟩

/-- No serialized issue cut can follow the disappearance of the last reason.
This excludes even a handle prepared before the final subscriber edit. -/
public theorem Issued.not_after_empty {pending : Group.Pending} {lease} {before empty : Cut}
    (issued : Issued pending before lease) (later : empty.Extends before)
    (gone : empty.reasons = []) : False :=
  Group.empty_prevents_issue _ _ _ _ _ later.fixed later.withdrawn later.paid gone
    ((Group.mayIssue_iff ..).mpr ⟨issued.2.1, issued.2.2.1⟩)

/-- A read of this group's journal before the unused-claim check. -/
public def ReadCut (group : Group) (before : Cut) (s u : World) : Prop :=
  ∃ state, group.read s = .ok state u ∧ before = cut group state

/-- Once issuance has won, even an empty roster cannot use the
unused-claim path. No effect follows this read in cancelUnused. -/
public theorem cancelUnused_issued {group : Group} {before : Cut} {s u : World}
    (read : ReadCut group before s u) (issued : before.issued) :
    group.cancelUnused s = .ok false u := by
  obtain ⟨state, seen, rfl⟩ := read
  change state.issued = true at issued
  unfold Group.cancelUnused
  refine EST.bind_ok.mpr ⟨_, _, seen, ?_⟩
  simp only [issued, Bool.true_or, ite_true]
  rfl

/-- The resolver passed the commit or replay check. The release may be
a retry. A successful cancellation alone cannot imply a fresh release. -/
public def Settled (group : Group) (decision : Evidenced.Decision ByteArray) (changed : Bool)
    (s t : World) : Prop :=
  let d := group.dispatch
  let key := group.roster.execution.key
  ∃ v result,
    group.pool.store.resolve key d.claimant d.assignment decision s = .ok result v ∧
    (result == .committed || result == .alreadyCommitted) = true ∧
    group.pool.store.release key d.assignment v = .ok changed t

private theorem settled {group : Group} {decision : Evidenced.Decision ByteArray} {s t : World}
    (ok : group.pool.complete group.roster.execution.key group.dispatch decision s = .ok true t) :
    ∃ changed, Settled group decision changed s t := by
  unfold Pool.complete at ok
  obtain ⟨result, u, resolve, done⟩ := EST.bind_ok.mp ok
  split at done <;> try cases done
  rename_i yes
  obtain ⟨_, _, release, last⟩ := EST.bind_ok.mp done
  obtain ⟨changed, _, released, finish⟩ := EST.bind_ok.mp release
  cases finish
  cases last
  exact ⟨changed, _, _, resolve, yes, released⟩

private theorem recovered {group : Group} {s t : World}
    {inspect : GrantRecovery.Dispatch UInt64 UInt64 String → IO (Option (Evidenced.Decision ByteArray))}
    (ok : group.pool.recoverCompleted group.roster.execution.key group.roster.execution.request.descriptor
      inspect s = .ok true t) :
    ∃ dispatch decision u v, inspect dispatch u = .ok (some decision) v ∧
      group.pool.complete group.roster.execution.key dispatch decision v = .ok true t := by
  unfold Pool.recoverCompleted at ok
  obtain ⟨grant, _, _, more⟩ := EST.bind_ok.mp ok
  rcases grant with _ | ⟨⟨(_|_)⟩|_|_⟩ <;> try cases more
  obtain ⟨permission, _, _, more⟩ := EST.bind_ok.mp more
  cases permission <;> try cases more
  all_goals
    obtain ⟨reply, _, inspected, done⟩ := EST.bind_ok.mp more
    cases reply <;> try cases done
    exact ⟨_, _, _, _, inspected, done⟩

private theorem recovered_unused {group : Group} {s t : World}
    (ok : group.pool.recoverCompleted group.roster.execution.key group.roster.execution.request.descriptor
      (fun observed => pure (if observed == group.dispatch then some .cancelled else none))
      s = .ok true t) :
    ∃ v changed, Settled group .cancelled changed v t := by
  obtain ⟨dispatch, _, _, _, inspected, done⟩ := recovered ok
  split at inspected <;> cases inspected
  rename_i exactDispatch
  rw [eq_of_beq exactDispatch] at done
  exact ⟨_, settled done⟩

/-- A successful unused cancellation starts from unissued work with
no live demand and calls the resolver before the exact slot release. -/
public theorem cancelUnused_success {group : Group} {s t : World}
    (ok : group.cancelUnused s = .ok true t) :
    ∃ before u v changed, ReadCut group before s u ∧ before.issued = false ∧
      before.reasons = [] ∧ Settled group .cancelled changed v t := by
  unfold Group.cancelUnused at ok
  obtain ⟨state, u, read, rest⟩ := EST.bind_ok.mp ok
  split at rest <;> try cases rest
  rename_i guard
  simp at guard
  obtain ⟨v, change, result⟩ : ∃ v changed, Settled group .cancelled changed v t := by
    obtain ⟨_, _, _, after⟩ := EST.bind_ok.mp rest
    split at after
    · obtain ⟨_, _, _, complete⟩ := EST.bind_ok.mp after
      exact recovered_unused complete
    · exact recovered_unused after
  exact ⟨cut group state, u, v, change, ⟨_, read, rfl⟩, guard.1, guard.2, result⟩

/-- If issuance and owner withdrawal both succeed and that edit leaves
no live reason, their order on a protected history is forced. Every
subsequent observation there prevents the unused cancellation path. -/
public theorem last_withdrawal {requested : Scope} {credential : Credential} {key : Key}
    {pending : Group.Pending} {lease} {s t p q : World} (aligned : controller.Aligned)
    (withdrawn : controller.request ⟨requested, credential, .withdraw key⟩ s = .ok true t)
    (issued : pending.issue p = .ok (some lease) q) :
    ∃ owner before after launch, controller.Authenticated requested credential key owner ∧
      (∃ member ∈ requested.members, member.key = key ∧ member.owner = owner) ∧
      controller.Edit before after ∧ Issued pending launch lease ∧
      after.paid = before.paid ∧ after.reasons = before.reasons.filter (fun r => decide (r.1 ≠ key)) ∧
      (after.reasons = [] →
        (after.Extends launch ∨ Cut.Extends {launch with issued := true} before) →
        after.issued ∧ ∀ group later u v, after.Extends later → ReadCut group later u v →
          group.cancelUnused u = .ok false v) := by
  obtain ⟨owner, before, after, auth, member, edit, _, paid, preserved, reasons⟩ :=
    controller.withdraw_success aligned withdrawn
  obtain ⟨launch, started⟩ := issue_success issued
  refine ⟨owner, before, after, launch, auth, member, edit, started, paid, reasons, ?_⟩
  intro gone ordered
  have earlier := ordered.resolve_left fun later => started.not_after_empty later gone
  have won : after.issued = true := preserved.trans (earlier.issued rfl)
  exact ⟨won, fun _ _ _ _ later read => cancelUnused_issued read (later.issued won)⟩

/-- The configured executor observed the exact issued attempt. Its
quiescence and result predicates accepted the same piece of evidence. -/
public def Inspected (attempt : Attempt) (evidence : Evidence) (decision : Evidenced.Decision ByteArray)
    (u v : World) : Prop :=
  attempt = ⟨controller.scope.history, controller.group.roster.execution.key, controller.group.dispatch⟩ ∧
    controller.executor.inspect attempt u = .ok (some evidence) v ∧
    controller.executor.quiescent attempt evidence ∧
    controller.executor.accept attempt evidence = some decision

/-- Evidence for one successful reconciliation, including the release
reply, which may report no change. -/
public def Reconciled (s t : World) : Prop :=
    ∃ before x attempt evidence decision u v changed,
      ReadCut controller.group before s x ∧ before.issued ∧
      controller.Inspected attempt evidence decision u v ∧
      Settled controller.group decision changed v t

/-- Reconciliation cannot use the lack of demand as evidence of a stopped
executor. It must inspect the exact grant before settlement and release. -/
public theorem reconcile_success {s t : World} (ok : controller.reconcile s = .ok true t) :
    controller.Reconciled s t := by
  unfold reconcile Group.recoverCompleted at ok
  obtain ⟨state, x, read, rest⟩ := EST.bind_ok.mp ok
  split at rest <;> try cases rest
  rename_i issued
  obtain ⟨dispatch, decision, u, v, inspected, done⟩ := recovered rest
  split at inspected <;> try cases inspected
  rename_i exactDispatch
  have same : dispatch = controller.group.dispatch := eq_of_beq exactDispatch
  subst dispatch
  obtain ⟨reply, _, observed, final⟩ := EST.bind_ok.mp inspected
  change EST.Out.ok (controller.executor.decision _ reply) _ = _ at final
  obtain ⟨checked, rfl⟩ := EST.Out.ok.inj final
  obtain ⟨evidence, rfl, stopped, accepted⟩ := (Executor.decision_iff ..).mp checked
  obtain ⟨changed, resolved⟩ := settled done
  exact ⟨cut controller.group state, x, _, evidence, decision, u, _, changed, ⟨_, read, rfl⟩,
    issued, ⟨rfl, observed, stopped, accepted⟩, resolved⟩

end Service

end Hydra.Controller.SharedSubscribers
