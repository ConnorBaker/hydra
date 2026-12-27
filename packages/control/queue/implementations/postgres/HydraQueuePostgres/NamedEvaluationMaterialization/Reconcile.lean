module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgres.GroupEvaluationBudget
public import HydraQueue.NamedEvaluationMaterialization.Delivery
import HydraFoundationAlgebras.TicketedHandoff
import HydraQueue.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import all HydraQueuePostgres.RegistrationAdmission
import HydraQueuePostgres.Enrollment
import HydraQueue.DurableQueue.EnrollmentPlacements
import HydraCompletionPostgres.ResourceReserved
import HydraWorker.ReservationScope.Core
import HydraQueuePostgres.Cursor

/-! Reconcile and group transfer for scheduled and managed-warm evaluations. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

open Hydra.Completion Hydra.Evaluator DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open ManagedWarm (GroupLink)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

namespace Reconcile

private def readOnlyLedgerTx (e : ManagedWarm.Ledger) : Hydra.Sql.Postgres.Transaction :=
  fun sql _ => e.writer sql true

private def throwUnavailable (events : Array (AdmissionLoop.Observation UInt64 UInt64 String)) : IO Unit := do
  for event in events do if let some cause := event.unavailable then throw cause

private def admitWithGroupBudget (l : ManagedWarm.Transfer grouped)
    (policy : GroupEvaluationBudget.Policy) (groupSession : Hydra.Sql.Session) :
    IO AdmissionLoop.Exit := do
  let e := l.evaluator; let c := e.config
  let s := PostgresAdmission.Identity.scope e.source e.writer c
  let tx := PostgresAdmission.Identity.ledger e.writer s
  let guarded := PostgresAdmission.Enrollment.ledger tx s
  let read := PostgresAdmission.Identity.read e.source c
  s.binding.verify
  discard <| PostgresRegistration.Cursor.observe tx s
  let basePort := PostgresAdmission.Enrollment.port tx s read 8
  let budgetPort : RegistrationAdmission.Port := { basePort with check := fun cand => do
    unless ← basePort.check cand do return false
    let demand ← IO.ofExcept (GroupEvaluationBudget.Postgres.grantDemand cand)
    let gid := GroupEvaluationBudget.Postgres.grantId c.pin.identity cand
    GroupEvaluationBudget.Postgres.acquireHold groupSession policy gid 0 cand.request.claimant demand }
  let journal ← PostgresGrantProposalJournal.recoverWith guarded (PostgresAdmission.journalName s)
  let store ← ResourceReservedPostgres.reopen guarded c.pool c.limits c.pin.identity
  match ← (RegistrationAdmission.runOnce budgetPort journal store "evaluation"
      (fun frame => pure frame.plan) throwUnavailable).toBaseIO with
  | .ok exit => return exit
  | .error err => if RegistrationAdmission.isOptimisticContention err then return .stopped else throw err

private def admitAndObserve (l : ManagedWarm.Transfer grouped) (trigger : Scheduled.Trigger)
    {id : JournalAuthority.Id} (route : Protected ε id) (held : IO Unit)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO (Option Grant) := do
  let e := l.evaluator; let lro := readOnlyLedgerTx e
  discard <| Scheduled.enroll l trigger route
  let (gSvc?, exit) ← match groupBudget with
    | none =>
      let exit ← PostgresAdmission.Identity.runOnce e.source e.writer e.config 8 "evaluation"
        (fun frame => pure frame.plan) throwUnavailable
      pure (none, exit)
    | some policy =>
      let s ← GroupEvaluationBudget.Postgres.requireService groupService
      discard <| GroupEvaluationBudget.Postgres.reconcileLane s.session lro e.config.pin.identity
      let exit ← admitWithGroupBudget l policy s.session
      pure (some s, exit)
  let .stopped := exit | throw (IO.userError "interrupted evaluator admission")
  held
  let obs ← Scheduled.observe l trigger route
  if let some s := gSvc? then
    discard <| GroupEvaluationBudget.Postgres.reconcileLane s.session lro e.config.pin.identity
  return obs

/-- Enroll and transfer only the named trigger. Admission and held visits each
advance one bounded round for the whole dedicated evaluator roster. Return
true for a confirmed transfer, independently of seal or physical release. -/
public def runOnce (l : ManagedWarm.Link) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO Bool := do
  let e := l.evaluator
  ScheduledObservation.verifyTransfer l
  let trigger : Scheduled.Trigger := ⟨scope, token, (← Scheduled.lookupPlacement e scope token placement).1⟩
  let some grant ← admitAndObserve l trigger route
    (NamedEvaluationConsumer.Postgres.runOnce e.source e.writer e.config #[Endpoint.bound route] decode quiescent 8) | return false
  return (← ManagedWarm.deliverIfReadyBatched l render grant route).isSome

/-- Reconstruct only assignment zero. A newer winner is compatible
with this receipt but confers no authority to consume further reports. -/
public def originalGrant (l : ManagedWarm.Transfer grouped) (trigger : Scheduled.Trigger)
    (id : JournalAuthority.Id) (claimant : UInt64) : IO Grant := do
  let (call, original) ← Scheduled.proposalAt l trigger id claimant
  let e := l.evaluator; let c := e.config
  let view ← ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits call
  unless view.receipt = some (.recorded (.granted 0)) ∧
      (← PostgresAdmission.Identity.checkedEnrollment e.source e.writer c call) = some original do
    throw (IO.userError "missing original evaluator grant or enrollment")
  return ⟨call, 0, id.val⟩

private def repairCheckpoint (l : ManagedWarm.Transfer grouped) (g : Grant) (page : Page)
    (pending : Option (Range × ByteArray)) (item : SelectedIntent) (existing : Option Key)
    (offer : α) : IO (SelectedIntent × Key × α) :=
  Delivery.Repair.repairM {
    stage := do
      let before ← ManagedWarm.appendFrom l g item page
      if let some key := existing then
        unless firstRealization ≤ key.request && key.request ≤ lastRealization && key.generation == 0 do
          throw (IO.userError "changed selection registration")
      return (before, match pending with | some p => .pending p | none => .completed ())
    confirm := fun before (r, citation) => do
      unless before = some r.before ∧ citation = item.evidence do
        throw (IO.userError "changed selection or predecessor")
      checkPending l.tx l.policy g r item.evidence
      let key ← Early.confirm l.destination.source l.destination.config item
      unless existing.all (· == key) do throw (IO.userError "changed managed child key")
      finish l.tx l.policy g (some r.before) page item.evidence
      return key
    reuse := fun before _ => do
      let some key := existing | throw (IO.userError "missing registered child")
      unless before.isNone do throw (IO.userError "missing completed checkpoint")
      return key
    deliver := fun _ key _ => do
      unless (← readback l.tx l.policy g ⟨⟨page.start, none⟩, page⟩).isSome do
        throw (IO.userError "missing recovered report")
      return (item, key, offer)
    complete := fun _ _ => pure () }

private def stageCheckpoint (l : ManagedWarm.Transfer grouped) (g : Grant) :
    IO (Descriptor × Option (Range × ByteArray) × Page) := do
  let work ← IO.ofExcept g.work
  let pending ← pendingSelection l.tx l.policy g
  let page ← match pending with
    | some (r, _) => pure r.page
    | none =>
      let sql ← IO.ofExcept (latestStatement l.policy g)
      IO.ofExcept (ManagedWarm.lastPage work (← IO.ofExcept (parse (← l.tx sql true))))
  return (work, pending, page)

private def restoreWith (l : ManagedWarm.Transfer grouped) (render : Render) (g : Grant)
    (validate : SelectedIntent → IO α) : IO (SelectedIntent × Key × α) := do
  let (work, pending, page) ← stageCheckpoint l g
  let item ← IO.ofExcept (ManagedWarm.classify l render g page)
  let offer ← validate item
  let existing ← match (← ManagedWarm.inventory l work).toList with
    | [] => pure none
    | [(saved, key)] =>
      unless saved = item do throw (IO.userError "changed selection registration")
      pure (some key)
    | _ => throw (IO.userError "ambiguous selection registration")
  repairCheckpoint l g page pending item existing offer

private def restore (l : ManagedWarm.Link) (render : Render) (g : Grant) : IO Unit := do
  let d := l.destination
  let (item, key, offer) ← restoreWith l render g (Early.validateOffer d.config l.rule)
  PostgresAdmission.Identity.retainUsing .managedWarm d.source d.writer d.config
    (ManagedWarm.proposal key offer) (ManagedWarm.expected item offer)

private def checkedTrigger (l : ManagedWarm.Link) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) : IO Scheduled.Trigger := do
  l.verify
  ScheduledObservation.verifyTransfer l
  return ⟨scope, token, (← Scheduled.lookupPlacement l.evaluator scope token placement).1⟩

/-- Recover one previously accepted transfer. No producer endpoint, launch
permission, new evaluation admission or observation of a fresh row is needed. -/
public def recoverSelection (l : ManagedWarm.Link) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) : IO Unit := do
  let trigger ← checkedTrigger l scope token placement
  restore l render (← originalGrant l trigger id placement.claimant)

/-- A superseded trigger can only replay its accepted selection. A
current trigger with an enrolled child still needs ordinary held visits
for settlement. Missing or uncertain history never counts as an empty
selection unless the corresponding read confirms absence. -/
public def needsRecovery (l : ManagedWarm.Link) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) : IO Bool := do
  let trigger ← checkedTrigger l scope token placement
  let (call, _) ← Scheduled.proposalAt l trigger id placement.claimant
  let c := l.evaluator.config
  let view ← ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits call
  if view.winner.isNone && view.receipt.isNone then return false
  unless view.receipt = some (.recorded (.granted 0)) do throw (IO.userError "unconfirmed scheduled evaluator comparison")
  if view.winner.map (·.row.call) ≠ some call then return true
  let g : Grant := ⟨call, 0, id.val⟩
  let (pending, snapshot) ← selectionStatus l.tx l.policy g
  if pending then return true
  let work ← IO.ofExcept g.work
  let start ← IO.ofExcept (ManagedWarm.resume l work snapshot)
  if start == snapshot.position.next then return false
  let (item, key) ← ManagedWarm.registeredSelection l render g work snapshot
    "missing or ambiguous scheduled registration" "changed scheduled registration"
  let offer ← Early.validateOffer l.destination.config l.rule item
  let some enrolled ← PostgresAdmission.Enrollment.recover (ManagedWarm.writer l) l.target
      (ManagedWarm.proposal key offer) | return true
  unless enrolled = ManagedWarm.expected item offer do throw (IO.userError "changed scheduled enrollment")
  return false

/-- One exact or roster visit chooses a single action. A failed recovery
is retried from durable history on a later visit. -/
public def visit (l : ManagedWarm.Link) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO Bool := do
  if ← needsRecovery l render scope token placement id then
    recoverSelection l render scope token placement id; return true
  runOnce l render scope token placement route decode quiescent

end Reconcile

namespace ManagedWarm

private def boundGroup (l : GroupLink) : IO GroupLink := do
  let d := l.destination; let e := l.evaluator
  unless JournalAuthority.valid l.rule.authority && Profiles.validKey l.rule.profile &&
      0 < l.rule.placements.size && d.config.scopes.isEmpty && d.config.policy.isNone &&
      Agent.ReservationScope.valid l.route.scope && Agent.ReservationScope.valid l.route.history &&
      e.config.pin.identity != d.config.pin.identity do
    throw (IO.userError "expected a dedicated managed placement group")
  discard <| IO.ofExcept (PlacementSet.validate l.rule)
  let ids := (l.rule.placements.map (·.claimant)).qsort (· < ·)
  let claimants := String.intercalate "," (ids.map toString).toList
  let table := ResourceReservedPostgres.table
  let fleetMatch ← IO.ofExcept (PostgresSql.warmFleetMatch? table l.route.history l.route.scope claimants)
  let guard := s!"DO $group$ BEGIN IF NOT EXISTS (SELECT FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton, lineage, binding)
      WHERE {fleetMatch}) THEN RAISE EXCEPTION 'changed managed placement fleet'; END IF; END $group$;"
  let tx := PostgresAdmission.Identity.ledger d.writer l.target
  let checked : Hydra.Sql.Postgres.Transaction := fun sql ro => tx (guard ++ sql) ro
  let link := {l with destination := {d with source := checked, writer := checked}}
  (PostgresAdmission.Identity.scope e.source e.writer e.config).binding.verify
  link.target.binding.verify
  return link

/-- Bind the whole rule and destination audience before accepting work.
Provisions `group_migrations` on the destination and `report_policy_history`
(with its immutability trigger) on the evaluator upfront. -/
public def installGroup (l : GroupLink) (idempotent : Bool := false) : IO Unit := do
  let link ← boundGroup l
  link.destination.config.pin.verify
  let table := ResourceReservedPostgres.table
  Hydra.Sql.checkReply link.destination.writer s!"
    CREATE TABLE IF NOT EXISTS {table}.group_migrations (
      id bigserial PRIMARY KEY,
      from_binding bytea NOT NULL,
      to_binding bytea NOT NULL,
      from_claimants numeric[] NOT NULL,
      to_claimants numeric[] NOT NULL,
      old_caller_scope text NOT NULL,
      new_caller_scope text NOT NULL,
      lane_policies jsonb NOT NULL,
      completed boolean NOT NULL DEFAULT false,
      UNIQUE (to_binding, to_claimants));
    SELECT 'installed'" "installed" "unconfirmed group_migrations installation"
  let hasReportPolicy ← if idempotent then
    pure ((← link.tx s!"SELECT to_regclass('{table}.report_policy') IS NOT NULL" true) == "t")
    else pure false
  unless hasReportPolicy do
    provision link.tx link.policy
  Hydra.Sql.checkReply link.tx s!"
    CREATE TABLE IF NOT EXISTS {table}.report_policy_history (
      policy bytea PRIMARY KEY,
      rule_json bytea NOT NULL,
      destination_limits bytea NOT NULL);
    {Hydra.Sql.Postgres.immutableTableTriggerSql table "retain_policy_history" "retain_policy_history" "report_policy_history" "immutable report policy history" (ifMissing := true)}
    SELECT 'installed'" "installed" "unconfirmed report_policy_history installation"

private def validateGroup (l : GroupLink) (item : SelectedIntent) : IO Unit :=
  discard <| IO.ofExcept (PlacementSet.discover l.rule l.destination.config.limits item item)

private def confirmGroup (l : GroupLink) (item : SelectedIntent) (key : Key) : IO Unit := do
  let d := l.destination
  let _ ← PostgresAdmission.Enrollment.retainRegistered d.writer d.config l.rule item key
  let _ ← NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config l.route.history l.route.scope l.rule item key
  pure ()

private def deliverGroup (l : GroupLink) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO Bool := do
  let e := l.evaluator
  let d := l.destination
  let res ← deliverTransferBatched l render g route
    (Early.prepareAgainst e.source e.writer e.config l.rule l.policy g route)
    (validateGroup l) "unconfirmed managed group checkpoint"
    (fun item _ key => confirmGroup l item key *> pure key)
    (afterConfirm := fun item key =>
      discard <| PostgresAdmission.Enrollment.retainRegistered d.writer d.config l.rule item key)
  return res.isSome

end ManagedWarm

/-- Exact installed bytes also used by the scheduled roster. -/
public def ScheduledObservation.groupPolicyBytes (l : GroupLink) : ByteArray := l.policyBytes

public def verifiedGroup (l : GroupLink) : IO GroupLink := do
  let link ← ManagedWarm.boundGroup l
  let table := ResourceReservedPostgres.table
  let answer ← link.evaluator.readTx s!"SELECT 'matched' FROM {table}.pool p JOIN {table}.report_policy b
      ON b.singleton AND b.lineage = p.lineage AND b.binding = p.binding
    WHERE p.singleton AND b.policy = {Hydra.Sql.Postgres.sqlBytes (ScheduledObservation.groupPolicyBytes link)}
      AND to_regclass('{table}.report_policy_history') IS NOT NULL
      AND EXISTS (SELECT 1 FROM pg_catalog.pg_trigger
        WHERE tgname = 'retain_policy_history'
          AND tgrelid = to_regclass('{table}.report_policy_history'))" true
  unless answer == "matched" do throw (IO.userError "scheduled group transfer policy differs")
  let hasMig ← link.destination.writer s!"SELECT to_regclass('{table}.group_migrations') IS NOT NULL" true
  unless hasMig == "t" do throw (IO.userError "scheduled group transfer policy differs")
  return link

/-- Check both registrations, the managed fleet and the v2 policy using reads only. -/
public def ScheduledObservation.verifyGroup (l : GroupLink) : IO Unit := discard (verifiedGroup l)

namespace Reconcile

public def triggerAt (e : ManagedWarm.Ledger) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) : IO Scheduled.Trigger := do
  unless e.config.scopes.contains scope do throw (IO.userError "unserved evaluator scope")
  return ⟨scope, token, (← Scheduled.lookupPlacement e scope token placement).1⟩

/-- Reconstruct the original trigger under the complete installed group policy. -/
public def groupTrigger (l : GroupLink) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) : IO Scheduled.Trigger := do
  let link ← verifiedGroup l
  triggerAt link.evaluator scope token placement

private def restoreGroup (l : GroupLink) (render : Render) (g : Grant) : IO Unit := do
  let (item, key, _) ← restoreWith l render g (ManagedWarm.validateGroup l)
  ManagedWarm.confirmGroup l item key

private def classifyWithPolicy (g : Grant) (rule : Rule) (render : Render)
    (policyHex : String) (page : Page) : Except String SelectedIntent := do
  let base ← Early.classifyAt page.start g rule render page
  let citation ← Lean.Json.parse (← Hydra.Sql.decodeUtf8 "invalid warm citation" base.evidence)
  let parent := Lean.toJson (policyHex, g.call.key.request, g.call.key.generation)
  return {base with evidence := (citation.setObjVal! "managedEvaluation" parent).compress.toUTF8}

private def finishHistoricalGroup (l : GroupLink) (g : Grant) (page : Page)
    (pending : Option (Range × ByteArray)) (item : SelectedIntent) (existing : Option Key)
    (effRule : Rule) : IO Unit := do
  let d := l.destination
  discard <| IO.ofExcept (PlacementSet.discover effRule d.config.limits item item)
  let (_, key, _) ← repairCheckpoint l g page pending item existing ()
  discard <| PostgresAdmission.Enrollment.retainRegistered d.writer d.config effRule item key
  discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
    l.route.history l.route.scope effRule item key (some (l.rule.placements.map (·.claimant)))

private def restoreGroupHistorical (l : GroupLink) (render : Render)
    (mk : Array ResourceReservation.Limit → Render) (g : Grant) : IO Unit := do
  let (work, pending, page) ← stageCheckpoint l g
  let currentHex := Sql.encodeBlob (ScheduledObservation.groupPolicyBytes l)
  let e := l.evaluator; let d := l.destination
  match (← ManagedWarm.inventory l work).toList with
  | [(saved, key)] =>
    if (← IO.ofExcept (GroupExpansion.extractPolicyHex saved)).raw == currentHex then
      restoreGroup l render g
    else
      let effRule ← GroupExpansion.verifyItemClassification (e.readTx · true) (d.writer · true)
        (ScheduledObservation.groupPolicyBytes l) l.rule d.config.limits mk g page saved
        (changedMsg := "changed grouped selection")
      finishHistoricalGroup l g page pending saved (some key) effRule
  | [] =>
    match pending with
    | some (_, citation) =>
      let citHex := (← IO.ofExcept (GroupExpansion.extractCitationPolicyHex citation)).raw
      if citHex == currentHex then restoreGroup l render g
      else
        let entries ← GroupExpansion.historicalChain (e.readTx · true) (d.writer · true) currentHex
        let some hist := entries.find? (·.oldPolicy == citHex)
          | throw (IO.userError "realization report policy is neither current nor a verified predecessor of the group policy")
        let item ← IO.ofExcept (classifyWithPolicy g hist.oldRule (mk hist.oldLimits) hist.oldPolicy page)
        unless item.evidence == citation do throw (IO.userError "changed grouped selection")
        finishHistoricalGroup l g page pending item none hist.oldRule
    | none => restoreGroup l render g
  | _ => throw (IO.userError "ambiguous selection registration")

/-- Repair an accepted ticket or completed checkpoint without an evaluator
endpoint, resolving pre-expansion historical items when `mkRender` is supplied. -/
public def recoverGroupWith (l : GroupLink) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO Unit := do
  let link ← verifiedGroup l
  let trigger ← triggerAt link.evaluator scope token placement
  let g ← originalGrant link trigger id placement.claimant
  match mkRender with
  | none => restoreGroup link render g
  | some mk => restoreGroupHistorical link render mk g

/-- Repair an accepted ticket or completed checkpoint without an evaluator endpoint. -/
public def recoverGroup (l : GroupLink) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) : IO Unit :=
  recoverGroupWith l render scope token placement id none

private def verifyGroupClass (link : GroupLink) (render : Render) (g : Grant) (page : Page)
    (item : SelectedIntent) (mkRender : Option (Array ResourceReservation.Limit → Render))
    (changedMsg : String := "changed grouped report") : IO (Rule × Option (Array UInt64)) := do
  let d := link.destination
  match mkRender with
  | none =>
    let expected ← IO.ofExcept (ManagedWarm.classify link render g page)
    unless decide (expected = item) do throw (IO.userError changedMsg)
    return (link.rule, none)
  | some mk =>
    let eff ← GroupExpansion.verifyItemClassification (link.evaluator.readTx · true) (d.writer · true)
      (ScheduledObservation.groupPolicyBytes link) link.rule d.config.limits mk g page item
      (changedMsg := changedMsg)
    return (eff, some (link.rule.placements.map (·.claimant)))

private def alreadyDelivered (l : GroupLink) (render : Render) (g : Grant) (work : Descriptor)
    (snapshot : Snapshot)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO Bool := do
  let page ← IO.ofExcept (ManagedWarm.lastPage work snapshot)
  let [(saved, key)] := (← ManagedWarm.inventory l work).toList
    | throw (IO.userError "missing or ambiguous grouped registration")
  let d := l.destination
  let (effRule, fleetClaimants) ← verifyGroupClass l render g page saved mkRender "changed grouped selection"
  let answer ← d.writer s!"SELECT CASE WHEN EXISTS (SELECT FROM {ResourceReservedPostgres.table}.proposal_enrollment
      WHERE scope = {PostgresAdmission.Enrollment.caller l.target} AND {PostgresSql.parentKey key})
    THEN 'present' ELSE 'absent' END" true
  if answer == "absent" then return false
  unless answer == "present" do throw (IO.userError "unconfirmed grouped enrollment")
  discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
    l.route.history l.route.scope effRule saved key fleetClaimants
  return true

private def decodeReconcileTicket (l : GroupLink) (render : Render)
    (trigger : Scheduled.Trigger) (g : Grant) (succCall : GrantCall) (bytes : ByteArray) :
    Except String (Descriptor × SelectedIntent) := do
  let ticket : ManagedWarm.SuccessorTicket ← Hydra.Config.parseUtf8Json "invalid successor selection" bytes
  let work ← NamedCapacity.interpret ticket.successor.2
  unless ticket.successor.1 == succCall.operation && ticket.successor.2 == succCall.request.descriptor do
    throw "changed successor winner"
  let retained ← ticket.retained.restore (← g.work)
  let compared ← ticket.compared.restore work
  let suffix ← ticket.suffix.restore work
  let item ← SuccessorSelection.propose IetsJournal.decodeReport render l.policyBytes l.rule
    g succCall retained compared suffix
  let expected := ManagedWarm.encodeRawTicket trigger.scope trigger.token trigger.run.request
    trigger.run.binding l.policyBytes g.call succCall retained compared suffix item.registered.evidence
  unless bytes = expected ∧ trigger.run.attempt = item.registered.origin.attempt do
    throw "changed successor ticket"
  return (work, item.registered)

private def repairTransferredWinner (link : GroupLink) (render : Render)
    (trigger : Scheduled.Trigger) (g : Grant) (winner : ResourceReservedPostgres.Decision.Grant)
    (entry : Authorized.Entry)
    (mkRender : Option (Array ResourceReservation.Limit → Render)) : IO Bool := do
  let e := link.evaluator
  let d := link.destination
  let c := e.config
  let table := ResourceReservedPostgres.table
  let parent := PostgresSql.parentKey g.call.key
  let succCall := winner.row.call
  -- Confirm matching immutable transfer record and open predecessor prefix.
  let verifiedTransfer ← link.tx s!"SELECT EXISTS (
    SELECT 1 FROM {table}.report_successors s
    JOIN {table}.report_cursor c
      ON (c.request_id, c.generation, c.operation) = (s.request_id, s.generation, s.predecessor)
    WHERE s.request_id = {g.call.key.request} AND s.generation = {g.call.key.generation}
      AND s.predecessor = {g.call.operation} AND s.successor = {succCall.operation}
      AND c.frontier BETWEEN 0 AND 256 AND c.total IS NULL AND c.outcome IS NULL AND c.pending IS NULL)" true
  unless verifiedTransfer == "t" do
    throw (IO.userError "unconfirmed scheduled evaluator grant")
  -- Release a terminal assignment-1 hold locally (zero evaluator RPCs).
  match entry with
  | .terminal 1 _ =>
    if winner.held then
      let store ← ResourceReservedPostgres.reopen link.tx c.pool c.limits c.pin.identity
      discard <| store.authority.release g.call.key 1
  | _ => pure ()
  let ticketState ← link.tx s!"SELECT CASE
    WHEN EXISTS (SELECT FROM {table}.successor_selection WHERE {parent}) THEN 'accepted'
    WHEN EXISTS (SELECT FROM {table}.successor_delivery WHERE {parent}) THEN 'orphan'
    ELSE 'absent' END" true
  let fleetClaimants := mkRender.map fun _ => link.rule.placements.map (·.claimant)
  let port : Hydra.Semantics.TicketedHandoff.Port IO
      (GroupLink × SelectedIntent × Option Key × ByteArray) Key
      (Option (GroupLink × SelectedIntent × Key)) := {
    inspect := do
      match ticketState with
      | "orphan" => throw (IO.userError "invalid successor ticket observation")
      | "absent" => return .idle
      | "accepted" =>
        let text ← link.tx s!"SELECT encode(ticket, 'hex') FROM {table}.successor_selection
          WHERE {parent}" true
        let some bytes := Sql.decodeBlob text | throw (IO.userError "missing successor selection")
        let (ticketLink, succWork, item) ← match decodeReconcileTicket link render trigger g succCall bytes with
          | .ok (w, item) => pure (link, w, item)
          | .error currentErr =>
            match mkRender with
            | none => throw (IO.userError currentErr)
            | some mk =>
              GroupExpansion.tryHistoricalLinks link (ScheduledObservation.groupPolicyBytes link)
                (fun histLink oldLimits =>
                  pure ((decodeReconcileTicket histLink (mk oldLimits) trigger g succCall bytes).map
                    (fun (w, item) => (histLink, w, item)) |>.mapError IO.userError))
                (IO.userError currentErr)
        let oldWork ← IO.ofExcept g.work
        unless (← ManagedWarm.inventory link succWork).isEmpty do
          throw (IO.userError "crossed successor registration")
        let existing : Option Key ← match (← ManagedWarm.inventory link oldWork).toList with
          | [] => pure none
          | [(saved, key)] =>
            unless saved = item && firstRealization ≤ key.request && key.request ≤ lastRealization && key.generation == 0 do
              throw (IO.userError "conflicting logical child")
            pure (some key)
          | _ => throw (IO.userError "ambiguous logical child")
        discard <| IO.ofExcept (PlacementSet.discover ticketLink.rule d.config.limits item item)
        let delReply ← link.tx s!"SELECT coalesce((SELECT child::text FROM {table}.successor_delivery WHERE {parent}), 'pending')" true
        match delReply, entry with
        | "pending", .terminal 1 .failed | "pending", .terminal 1 .cancelled => return .settled none
        | "pending", _ => return .pending (ticketLink, item, existing, bytes)
        | childStr, _ =>
          let some childReq := Hydra.Sql.parseUInt64 childStr
            | throw (IO.userError "missing or changed successor ticket")
          unless toString childReq == childStr do throw (IO.userError "invalid delivered key")
          let some k := existing | throw (IO.userError "missing delivered child")
          unless k.request == childReq do throw (IO.userError "different delivered child")
          return .settled (some (ticketLink, item, k))
      | _ => throw (IO.userError "invalid successor ticket observation")
    stage := fun _ => return .error "unexpected successor ticket stage"
    commit := fun (ticketLink, item, _, bytes) k => do
      discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
        link.route.history link.route.scope ticketLink.rule item k fleetClaimants
      let recReply ← link.tx s!"INSERT INTO {table}.successor_delivery (request_id, generation, child)
        SELECT {g.call.key.request}, {g.call.key.generation}, {k.request}
        WHERE EXISTS (SELECT FROM {table}.successor_selection WHERE {parent} AND ticket = {Hydra.Sql.Postgres.sqlBytes bytes})
        ON CONFLICT DO NOTHING;
        SELECT coalesce((SELECT child::text FROM {table}.successor_delivery WHERE {parent}), 'missing')" false
      unless recReply == toString k.request do
        return .error "unconfirmed successor delivery"
      return .ok (some (ticketLink, item, k)) }
  match ← Hydra.Semantics.TicketedHandoff.stepM port (pure none) fun (ticketLink, item, existing, _) => do
      let k ← Early.confirm d.source d.config item
      unless existing.all (· == k) do throw (IO.userError "unconfirmed successor child")
      discard <| PostgresAdmission.Enrollment.retainRegistered d.writer d.config ticketLink.rule item k
      return k with
  | .replayed (some (ticketLink, item, k)) =>
    discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
      link.route.history link.route.scope ticketLink.rule item k fleetClaimants
    return true
  | .replayed none | .committed _ => return true
  | .nothingToDo =>
    match entry with
    | .terminal 1 .failed | .terminal 1 .cancelled => return true
    | _ => return false
  | .conflict err => throw (IO.userError err)

private def visitGroupUsing (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (held : IO Unit)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO Bool := do
  let link ← verifiedGroup l
  let trigger ← triggerAt link.evaluator scope token placement
  let (call, original) ← Scheduled.proposal link trigger route
  let e := link.evaluator
  let c := e.config
  let table := ResourceReservedPostgres.table
  let syncGroupBudget : IO Unit := do
    if groupBudget.isSome then
      let s ← GroupEvaluationBudget.Postgres.requireService groupService
      discard <| GroupEvaluationBudget.Postgres.reconcileLane s.session (readOnlyLedgerTx e) c.pin.identity
  syncGroupBudget
  let view ← ResourceReservedPostgres.Decision.read e.readTx c.pin c.pool c.limits call
  match view.winner with
  | none =>
    let some g ← admitAndObserve link trigger route held groupBudget groupService | return false
    ManagedWarm.deliverGroup link render g route
  | some winner =>
    if winner.row.assignment == 1 then
      unless view.receipt = some (.recorded (.granted 0)) ∧
          (← PostgresAdmission.Identity.recover e.source e.writer c call) = some original do
        throw (IO.userError "unconfirmed scheduled evaluator grant")
      let res ← repairTransferredWinner link render trigger ⟨call, 0, id.val⟩ winner view.entry mkRender
      syncGroupBudget
      return res
    unless winner.row.assignment == 0 ∧
        view.receipt = some (.recorded (.granted 0)) ∧
        winner.row.call = call ∧
        (← PostgresAdmission.Identity.recover e.source e.writer c call) = some original do
      throw (IO.userError "unconfirmed scheduled evaluator grant")
    let g : Grant := ⟨call, 0, id.val⟩
    let releaseIfTerminalHeld (v : ResourceReservedPostgres.Decision.View) : IO Unit := do
      if (match v.entry with | .terminal 0 _ => true | _ => false) &&
          (v.charged == some true || v.winner.any (·.held)) then
        let store ← ResourceReservedPostgres.reopen link.tx c.pool c.limits c.pin.identity
        discard <| store.authority.release g.call.key 0
      syncGroupBudget
    let checkAbandoned : IO Bool := do
      if view.entry == .terminal 0 .cancelled then return true
      let hasAbandoned ← link.tx s!"SELECT to_regclass('{table}.abandoned_evaluations') IS NOT NULL" true
      if hasAbandoned == "t" then
        return (← link.tx s!"SELECT EXISTS (
          SELECT 1 FROM {table}.abandoned_evaluations
          WHERE {PostgresSql.parentKey g.call.key} AND operation = {g.call.operation})" true) == "t"
      return false
    if (← checkAbandoned) || view.entry == .terminal 0 .failed then
      releaseIfTerminalHeld view
      return true
    let (pending, snapshot) ← selectionStatus link.tx link.policy g
    let work ← IO.ofExcept g.work
    let repair := match mkRender with
      | none => restoreGroup link render g
      | some mk => restoreGroupHistorical link render mk g
    let finishAndSettle (doRepair : Bool) : IO Bool := do
      if doRepair then repair
      releaseIfTerminalHeld view
      if view.entry == .pending (some 0) then held; syncGroupBudget
      return true
    if pending then return (← finishAndSettle true)
    if (← IO.ofExcept (ManagedWarm.resume link work snapshot)) != snapshot.position.next then
      return (← finishAndSettle (!(← alreadyDelivered link render g work snapshot mkRender)))
    if view.entry == .terminal 0 .succeeded then
      releaseIfTerminalHeld view
      if snapshot.position.exhausted then return true
      if ← ManagedWarm.deliverGroup link render g route then return true
      return (← selectionStatus link.tx link.policy g).2.position.exhausted
    let some g' ← admitAndObserve link trigger route held groupBudget groupService | return false
    if ← ManagedWarm.deliverGroup link render g' route then return true
    if (← selectionStatus link.tx link.policy g').2.position.exhausted then
      let view' ← ResourceReservedPostgres.Decision.read e.readTx c.pin c.pool c.limits g'.call
      match view'.entry with
      | .terminal 0 _ => releaseIfTerminalHeld view'; return true
      | _ => return false
    return false

/-- A retained selection can only repair its original group. Fresh work
still requires current evaluator admission and a live protected journal. -/
public def visitGroup (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO Bool := do
  let e := l.evaluator
  visitGroupUsing l render scope token placement route
    (NamedEvaluationConsumer.Postgres.runOnce e.source e.writer e.config #[Endpoint.bound route] decode quiescent 8)
    mkRender groupBudget groupService

end Reconcile

private def ScheduledObservation.groupGrantContext (l : GroupLink)
    (scope : String) (token : ByteArray) (placement : EvaluationEnrollment.Placement)
    (id : JournalAuthority.Id) :
    IO (Option (GroupLink × Hydra.Sql.Postgres.Transaction × Grant × Descriptor)) := do
  let link ← verifiedGroup l; let e := link.evaluator
  let trigger ← Reconcile.triggerAt e scope token placement
  let (call, original) ← Scheduled.proposalAt link trigger id placement.claimant
  let c := e.config
  let tx := PostgresAdmission.Identity.scopedLedger e.source e.writer c
  let view ← ResourceReservedPostgres.Decision.read tx c.pin c.pool c.limits call
  if view.winner.isNone then return none
  let saved ← PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call
  unless view.receipt = some (.recorded (.granted 0)) ∧ view.winner.map (·.row.call) = some call ∧ saved = some original do
    throw (IO.userError "unconfirmed grouped evaluator grant")
  let g : Grant := ⟨call, 0, id.val⟩
  return some (link, tx, g, ← IO.ofExcept g.work)

/-- The gateway and issuer share this assignment-zero association. A
registered child without a completed checkpoint and whole group fails.
When `mkRender` is supplied, pre-expansion historical realizations are
resolved through `report_policy_history` and `group_migrations` and
verified against the expanded fleet roster. -/
public def ScheduledObservation.inspectGroup (l : GroupLink) (render : Render)
    (scope : String) (token : ByteArray) (placement : EvaluationEnrollment.Placement)
    (id : JournalAuthority.Id)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) :
    IO (Option (Grant × Option (SelectedIntent × Key))) := do
  let some (link, tx, g, work) ← ScheduledObservation.groupGrantContext l scope token placement id | return none
  let d := link.destination
  let rows ← ManagedWarm.inventory link work
  let (pending, snapshot) ← selectionStatus tx link.policy g
  if rows.isEmpty then
    unless (← IO.ofExcept (ManagedWarm.resume link work snapshot)) == snapshot.position.next do
      throw (IO.userError "missing committed group registration")
    return some (g, none)
  let [(item, key)] := rows.toList | throw (IO.userError "ambiguous grouped registration")
  let page ← IO.ofExcept (ManagedWarm.lastPage work snapshot)
  unless !pending do throw (IO.userError "changed grouped report")
  let (effRule, fleetClaimants) ← Reconcile.verifyGroupClass link render g page item mkRender
  discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
    link.route.history link.route.scope effRule item key fleetClaimants
  return some (g, some (item, key))

/-- Live read-only grouped observation for gateway historical GETs. Unlike
`inspectGroup`, treats in-flight ticketed transfers (between `accept`/`confirm`
and `finish`/`retainRegistered`) as provisional (`some (g, none)`) rather than
failing with an empty-row JSON error, while still verifying every committed
ticket, classification, and enrollment invariant. When `mkRender` is supplied,
pre-expansion historical realizations are verified through
`report_policy_history` and `group_migrations` against the expanded fleet roster. -/
public def ScheduledObservation.observeGroupLive (l : GroupLink) (render : Render)
    (scope : String) (token : ByteArray) (placement : EvaluationEnrollment.Placement)
    (id : JournalAuthority.Id)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) :
    IO (Option (Grant × Option (SelectedIntent × Key))) := do
  let some (link, tx, g, work) ← ScheduledObservation.groupGrantContext l scope token placement id | return none
  let d := link.destination
  let fleetClaimants := link.rule.placements.map (·.claimant)
  ScheduledObservation.observeLiveTransfer link tx g work (ManagedWarm.inventory link work)
    "ambiguous grouped registration"
    "missing pending grouped selection ticket"
    "missing committed group registration"
    (fun item page citation => do
      discard <| Reconcile.verifyGroupClass link render g page item mkRender
      unless citation = item.evidence do throw (IO.userError "changed pending grouped selection"))
    (fun item key snap => do
      let page ← IO.ofExcept (ManagedWarm.lastPage work snap)
      let (effRule, _) ← Reconcile.verifyGroupClass link render g page item mkRender
      let answer ← d.writer s!"SELECT CASE WHEN EXISTS (SELECT FROM {ResourceReservedPostgres.table}.proposal_enrollment
          WHERE scope = {PostgresAdmission.Enrollment.caller link.target} AND {PostgresSql.parentKey key})
        THEN 'present' ELSE 'absent' END" true
      if answer == "absent" then
        let granted ← d.writer s!"SELECT EXISTS (SELECT FROM {ResourceReservedPostgres.table}.recoverable_grants
          WHERE {PostgresSql.parentKey key})" true
        unless granted == "f" do throw (IO.userError "grouped realization granted without enrollment")
        return some (g, none)
      unless answer == "present" do throw (IO.userError "unconfirmed grouped enrollment")
      discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
        link.route.history link.route.scope effRule item key (some fleetClaimants)
      return some (g, some (item, key)))

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
