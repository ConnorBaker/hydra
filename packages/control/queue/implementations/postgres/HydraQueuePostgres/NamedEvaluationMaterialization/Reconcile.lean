module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueue.NamedEvaluationMaterialization.Delivery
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

private def admitAndObserve (l : ManagedWarm.Transfer grouped) (trigger : Scheduled.Trigger)
    {id : JournalAuthority.Id} (route : Protected ε id) (held : IO Unit) : IO (Option Grant) := do
  let e := l.evaluator
  let _ ← Scheduled.enroll l trigger route
  let .stopped ← PostgresAdmission.Identity.runOnce e.source e.writer e.config 8 "evaluation"
      (fun frame => pure frame.plan) (fun events => do
        for event in events do if let some cause := event.unavailable then throw cause)
    | throw (IO.userError "interrupted evaluator admission")
  held
  Scheduled.observe l trigger route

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

private def restoreWith (l : ManagedWarm.Transfer grouped) (render : Render) (g : Grant)
    (validate : SelectedIntent → IO α) : IO (SelectedIntent × Key × α) :=
  Delivery.Repair.repairM {
    stage := do
      let work ← IO.ofExcept g.work
      let pending ← pendingSelection l.tx l.policy g
      let page ← match pending with
        | some (r, _) => pure r.page
        | none => do
          let sql ← IO.ofExcept (latestStatement l.policy g)
          IO.ofExcept (ManagedWarm.lastPage work (← IO.ofExcept (parse (← l.tx sql true))))
      let item ← IO.ofExcept (ManagedWarm.classify l render g page)
      let offer ← validate item
      let before ← ManagedWarm.appendFrom l g item page
      let existing ← match (← ManagedWarm.inventory l work).toList with
        | [] => pure none
        | [(saved, key)] => do
          unless saved = item && firstRealization ≤ key.request && key.request ≤ lastRealization && key.generation == 0 do
            throw (IO.userError "changed selection registration")
          pure (some key)
        | _ => throw (IO.userError "ambiguous selection registration")
      let status : Delivery.Repair.Status (Range × ByteArray) Unit := match pending with | some p => .pending p | none => .completed ()
      return ((page, item, offer, before, existing), status)
    confirm := fun (page, item, _, before, existing) (r, citation) => do
      unless before = some r.before ∧ citation = item.evidence do throw (IO.userError "changed selection or predecessor")
      checkPending l.tx l.policy g r item.evidence
      let key ← Early.confirm l.destination.source l.destination.config item
      unless existing.all (· == key) do throw (IO.userError "changed managed child key")
      finish l.tx l.policy g (some r.before) page item.evidence
      return key
    reuse := fun (_, _, _, before, existing) _ => do
      let some key := existing | throw (IO.userError "missing registered child")
      unless before.isNone do throw (IO.userError "missing completed checkpoint")
      return key
    deliver := fun (page, item, offer, _, _) key _ => do
      unless (← readback l.tx l.policy g ⟨⟨page.start, none⟩, page⟩).isSome do throw (IO.userError "missing recovered report")
      return (item, key, offer)
    complete := fun _ _ => pure ()
  }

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
  let guard := s!"DO $group$ BEGIN IF NOT EXISTS (SELECT FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton, lineage, binding)
      WHERE {PostgresSql.warmFleetMatch table l.route.history l.route.scope claimants}) THEN RAISE EXCEPTION 'changed managed placement fleet'; END IF; END $group$;"
  let tx := PostgresAdmission.Identity.ledger d.writer l.target
  let checked : Hydra.Sql.Postgres.Transaction := fun sql ro => tx (guard ++ sql) ro
  let link := {l with destination := {d with source := checked, writer := checked}}
  (PostgresAdmission.Identity.scope e.source e.writer e.config).binding.verify
  link.target.binding.verify
  return link

/-- Bind the whole rule and destination audience before accepting work.
Provisions `group_migrations` on the destination and `report_policy_history`
(with its immutability trigger) on the evaluator upfront. -/
public def installGroup (l : GroupLink) : IO Unit := do
  let link ← boundGroup l
  link.destination.config.pin.verify
  let table := ResourceReservedPostgres.table
  PostgresSql.checkReply link.destination.writer s!"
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
  provision link.tx link.policy
  PostgresSql.checkReply link.tx s!"
    CREATE TABLE IF NOT EXISTS {table}.report_policy_history (
      policy bytea PRIMARY KEY,
      rule_json bytea NOT NULL,
      destination_limits bytea NOT NULL);
    DO $policy_hist_trig$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger
          WHERE tgname = 'retain_policy_history' AND tgrelid = '{table}.report_policy_history'::regclass) THEN
        CREATE OR REPLACE FUNCTION {table}.retain_policy_history() RETURNS trigger LANGUAGE plpgsql AS $keep$
        BEGIN RAISE EXCEPTION 'immutable report policy history'; END $keep$;
        CREATE TRIGGER retain_policy_history BEFORE UPDATE OR DELETE OR TRUNCATE
          ON {table}.report_policy_history FOR EACH STATEMENT EXECUTE FUNCTION {table}.retain_policy_history();
      END IF;
    END $policy_hist_trig$;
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
  let res ← deliverTransferBatched l render g route (Early.prepareAgainst e.source e.writer e.config l.rule l.policy g route)
    (validateGroup l) "unconfirmed managed group checkpoint" (fun item _ key => confirmGroup l item key)
    (afterConfirm := fun item key =>
      discard <| PostgresAdmission.Enrollment.retainRegistered d.writer d.config l.rule item key)
  return res.isSome

end ManagedWarm

/-- Exact installed bytes also used by the scheduled roster. -/
public def ScheduledObservation.groupPolicyBytes (l : GroupLink) : ByteArray := l.policy.policy

private def verifiedGroup (l : GroupLink) : IO GroupLink := do
  let link ← ManagedWarm.boundGroup l
  let table := ResourceReservedPostgres.table
  let answer ← link.evaluator.readTx s!"SELECT 'matched' FROM {table}.pool p JOIN {table}.report_policy b
      ON b.singleton AND b.lineage = p.lineage AND b.binding = p.binding
    WHERE p.singleton AND b.policy = {PostgresSql.sqlBytes (ScheduledObservation.groupPolicyBytes link)}" true
  unless answer == "matched" do throw (IO.userError "scheduled group transfer policy differs")
  return link

/-- Check both registrations, the managed fleet and the v2 policy using reads only. -/
public def ScheduledObservation.verifyGroup (l : GroupLink) : IO Unit := discard (verifiedGroup l)

namespace Reconcile

private def triggerAt (e : ManagedWarm.Ledger) (scope : String)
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

/-- Repair an accepted ticket or completed checkpoint without an evaluator endpoint. -/
public def recoverGroup (l : GroupLink) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) : IO Unit := do
  let link ← verifiedGroup l
  let trigger ← triggerAt link.evaluator scope token placement
  restoreGroup link render (← originalGrant link trigger id placement.claimant)

private def extractCitationPolicyHex (citation : ByteArray) : Except String String := do
  let json : Lean.Json ← PostgresSql.parseUtf8Json "invalid managed citation UTF-8" citation
  let some first := (← json.getObjValAs? (Array Lean.Json) "managedEvaluation")[0]?
    | throw "missing managedEvaluation policy"
  first.getStr?

private def classifyWithPolicy (g : Grant) (rule : Rule) (render : Render)
    (policyHex : String) (page : Page) : Except String SelectedIntent := do
  let base ← Early.classifyAt page.start g rule render page
  let citation ← Lean.Json.parse (← PostgresSql.decodeUtf8 "invalid warm citation" base.evidence)
  let parent := Lean.toJson (policyHex, g.call.key.request, g.call.key.generation)
  return {base with evidence := (citation.setObjVal! "managedEvaluation" parent).compress.toUTF8}

private def finishHistoricalGroup (l : GroupLink) (g : Grant) (page : Page)
    (pending : Option (Range × ByteArray)) (item : SelectedIntent) (existing : Option Key)
    (effRule : Rule) : IO Unit := do
  let d := l.destination
  discard <| IO.ofExcept (PlacementSet.discover effRule d.config.limits item item)
  let fleetClaimants := some (l.rule.placements.map (·.claimant))
  let (_, key) ← Delivery.Repair.repairM {
    stage := do
      let before ← ManagedWarm.appendFrom l g item page
      if let some key := existing then
        unless firstRealization ≤ key.request && key.request ≤ lastRealization && key.generation == 0 do
          throw (IO.userError "changed selection registration")
      let status : Delivery.Repair.Status (Range × ByteArray) Unit :=
        match pending with | some p => .pending p | none => .completed ()
      return (before, status)
    confirm := fun before (r, citation) => do
      unless before = some r.before ∧ citation = item.evidence do
        throw (IO.userError "changed selection or predecessor")
      checkPending l.tx l.policy g r item.evidence
      let key ← Early.confirm d.source d.config item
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
      return (item, key)
    complete := fun _ _ => pure ()
  }
  discard <| PostgresAdmission.Enrollment.retainRegistered d.writer d.config effRule item key
  discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
    l.route.history l.route.scope effRule item key fleetClaimants

private def restoreGroupHistorical (l : GroupLink) (render : Render)
    (mk : Array ResourceReservation.Limit → Render) (g : Grant) : IO Unit := do
  let work ← IO.ofExcept g.work
  let pending ← pendingSelection l.tx l.policy g
  let page ← match pending with
    | some (r, _) => pure r.page
    | none => do
      let sql ← IO.ofExcept (latestStatement l.policy g)
      IO.ofExcept (ManagedWarm.lastPage work (← IO.ofExcept (parse (← l.tx sql true))))
  let currentHex := Sql.encodeBlob (ScheduledObservation.groupPolicyBytes l)
  let e := l.evaluator
  let d := l.destination
  match (← ManagedWarm.inventory l work).toList with
  | [(saved, key)] =>
    let itemHex ← IO.ofExcept (GroupExpansion.extractPolicyHex saved)
    if itemHex == currentHex then
      restoreGroup l render g
    else
      let effRule ← GroupExpansion.verifyItemClassification (e.readTx · true) (d.writer · true)
        (ScheduledObservation.groupPolicyBytes l) l.rule d.config.limits mk g page saved
        (changedMsg := "changed grouped selection")
      finishHistoricalGroup l g page pending saved (some key) effRule
  | [] =>
    match pending with
    | some (_, citation) =>
      let citHex ← IO.ofExcept (extractCitationPolicyHex citation)
      if citHex == currentHex then
        restoreGroup l render g
      else
        let entries ← GroupExpansion.historicalChain (e.readTx · true) (d.writer · true) currentHex
        let some hist := entries.find? (·.oldPolicy == citHex)
          | throw (IO.userError "realization report policy is neither current nor a verified predecessor of the group policy")
        let item ← IO.ofExcept (classifyWithPolicy g hist.oldRule (mk hist.oldLimits) hist.oldPolicy page)
        unless item.evidence == citation do
          throw (IO.userError "changed grouped selection")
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

private def alreadyDelivered (l : GroupLink) (render : Render) (g : Grant) (work : Descriptor)
    (snapshot : Snapshot)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO Bool := do
  let page ← IO.ofExcept (ManagedWarm.lastPage work snapshot)
  let [(saved, key)] := (← ManagedWarm.inventory l work).toList
    | throw (IO.userError "missing or ambiguous grouped registration")
  let d := l.destination
  let (effRule, fleetClaimants) ← match mkRender with
    | none =>
      let expected ← IO.ofExcept (ManagedWarm.classify l render g page)
      unless decide (expected = saved) do throw (IO.userError "changed grouped selection")
      pure (l.rule, none)
    | some mk =>
      let eff ← GroupExpansion.verifyItemClassification (l.evaluator.readTx · true) (d.writer · true)
        (ScheduledObservation.groupPolicyBytes l) l.rule d.config.limits mk g page saved
        (changedMsg := "changed grouped selection")
      pure (eff, some (l.rule.placements.map (·.claimant)))
  let answer ← d.writer s!"SELECT CASE WHEN EXISTS (SELECT FROM {ResourceReservedPostgres.table}.proposal_enrollment
      WHERE scope = {PostgresAdmission.Enrollment.caller l.target} AND {PostgresSql.parentKey key})
    THEN 'present' ELSE 'absent' END" true
  if answer == "absent" then return false
  unless answer == "present" do throw (IO.userError "unconfirmed grouped enrollment")
  discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
    l.route.history l.route.scope effRule saved key fleetClaimants
  return true

private def visitGroupUsing (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (held : IO Unit)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO Bool := do
  let link ← verifiedGroup l
  let trigger ← triggerAt link.evaluator scope token placement
  if let some g ← Scheduled.observe link trigger route then
    let (pending, snapshot) ← selectionStatus link.tx link.policy g
    let work ← IO.ofExcept g.work
    let repair := match mkRender with
      | none => restoreGroup link render g
      | some mk => restoreGroupHistorical link render mk g
    if pending then repair; return true
    -- Never re-contact an offline/dead evaluator when an assignment-0 evaluation
    -- is already terminally cancelled/failed/succeeded or recorded in abandoned_evaluations.
    let isTerminalOrAbandoned : IO Bool := do
      let eCfg := link.evaluator.config
      let view ← ResourceReservedPostgres.Decision.read link.tx eCfg.pin eCfg.pool eCfg.limits g.call
      let isTerminal := match view.entry with
        | .terminal 0 .cancelled | .terminal 0 .failed | .terminal 0 .succeeded => true
        | _ => false
      if isTerminal then return true
      let table := ResourceReservedPostgres.table
      let hasAbandoned ← link.tx s!"SELECT to_regclass('{table}.abandoned_evaluations') IS NOT NULL" true
      if hasAbandoned == "t" then
        let abandoned ← link.tx s!"SELECT EXISTS (
          SELECT 1 FROM {table}.abandoned_evaluations
          WHERE {PostgresSql.parentKey g.call.key} AND operation = {g.call.operation})" true
        return abandoned == "t"
      return false
    if (← IO.ofExcept (ManagedWarm.resume link work snapshot)) != snapshot.position.next then
      if ← alreadyDelivered link render g work snapshot mkRender then
        unless ← isTerminalOrAbandoned do held
      else repair
      return true
    if ← isTerminalOrAbandoned then return true
  let some g ← admitAndObserve link trigger route held | return false
  ManagedWarm.deliverGroup link render g route

/-- A retained selection can only repair its original group. Fresh work
still requires current evaluator admission and a live protected journal. -/
public def visitGroup (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO Bool := do
  let e := l.evaluator
  visitGroupUsing l render scope token placement route
    (NamedEvaluationConsumer.Postgres.runOnce e.source e.writer e.config #[Endpoint.bound route] decode quiescent 8)
    mkRender

end Reconcile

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
  let link ← verifiedGroup l; let e := link.evaluator; let d := link.destination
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
  let work ← IO.ofExcept g.work
  let rows ← ManagedWarm.inventory link work
  let (pending, snapshot) ← selectionStatus tx link.policy g
  if rows.isEmpty then
    unless (← IO.ofExcept (ManagedWarm.resume link work snapshot)) == snapshot.position.next do
      throw (IO.userError "missing committed group registration")
    return some (g, none)
  let [(item, key)] := rows.toList | throw (IO.userError "ambiguous grouped registration")
  let page ← IO.ofExcept (ManagedWarm.lastPage work snapshot)
  unless !pending do throw (IO.userError "changed grouped report")
  let (effRule, fleetClaimants) ← match mkRender with
    | none =>
      let expected ← IO.ofExcept (ManagedWarm.classify link render g page)
      unless decide (expected = item) do throw (IO.userError "changed grouped report")
      pure (link.rule, none)
    | some mk =>
      let eff ← GroupExpansion.verifyItemClassification (e.readTx · true) (d.writer · true)
        (ScheduledObservation.groupPolicyBytes link) link.rule d.config.limits mk g page item
      pure (eff, some (link.rule.placements.map (·.claimant)))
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
  let link ← verifiedGroup l; let e := link.evaluator; let d := link.destination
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
  let work ← IO.ofExcept g.work
  let fleetClaimants := link.rule.placements.map (·.claimant)
  let verifyClass (page : Page) (item : SelectedIntent) : IO Rule := do
    match mkRender with
    | none =>
      let expected ← IO.ofExcept (ManagedWarm.classify link render g page)
      unless decide (expected = item) do throw (IO.userError "changed grouped report")
      return link.rule
    | some mk =>
      GroupExpansion.verifyItemClassification (e.readTx · true) (d.writer · true)
        (ScheduledObservation.groupPolicyBytes link) link.rule d.config.limits mk g page item
  let checkFinished (item : SelectedIntent) (key : Key) (snap : Snapshot) :
      IO (Option (Grant × Option (SelectedIntent × Key))) := do
    let page ← IO.ofExcept (ManagedWarm.lastPage work snap)
    let effRule ← verifyClass page item
    let answer ← d.writer s!"SELECT CASE WHEN EXISTS (SELECT FROM {ResourceReservedPostgres.table}.proposal_enrollment
        WHERE scope = {PostgresAdmission.Enrollment.caller link.target} AND {PostgresSql.parentKey key})
      THEN 'present' ELSE 'absent' END" true
    if answer == "absent" then
      let granted ← d.writer s!"SELECT EXISTS (SELECT FROM {ResourceReservedPostgres.table}.recoverable_grants
        WHERE {PostgresSql.parentKey key})" true
      unless granted == "f" do
        throw (IO.userError "grouped realization granted without enrollment")
      return some (g, none)
    unless answer == "present" do
      throw (IO.userError "unconfirmed grouped enrollment")
    discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
      link.route.history link.route.scope effRule item key (some fleetClaimants)
    return some (g, some (item, key))
  let checkRows (rows : Array (SelectedIntent × Key)) (pending : Bool) (snapshot : Snapshot) :
    IO (Option (Grant × Option (SelectedIntent × Key))) := do
    if rows.isEmpty then
      unless (← IO.ofExcept (ManagedWarm.resume link work snapshot)) == snapshot.position.next do
        throw (IO.userError "missing committed group registration")
      return some (g, none)
    let [(item, key)] := rows.toList | throw (IO.userError "ambiguous grouped registration")
    if pending then
      match ← pendingSelection tx link.policy g with
      | some (r, citation) =>
        discard <| verifyClass r.page item
        unless citation = item.evidence do
          throw (IO.userError "changed pending grouped selection")
        return some (g, none)
      | none =>
        let (pending2, snapshot2) ← selectionStatus tx link.policy g
        if pending2 then
          throw (IO.userError "inconsistent pending grouped selection")
        checkFinished item key snapshot2
    else
      checkFinished item key snapshot
  let rows ← ManagedWarm.inventory link work
  let (pending, snapshot) ← selectionStatus tx link.policy g
  if rows.isEmpty && pending then
    match ← pendingSelection tx link.policy g with
    | some _ => return some (g, none)
    | none =>
      -- A concurrent transfer may have finished between selectionStatus and pendingSelection.
      let rows2 ← ManagedWarm.inventory link work
      let (pending2, snapshot2) ← selectionStatus tx link.policy g
      if rows2.isEmpty && pending2 then
        throw (IO.userError "missing pending grouped selection ticket")
      checkRows rows2 pending2 snapshot2
  else if rows.isEmpty && !pending &&
      (← IO.ofExcept (ManagedWarm.resume link work snapshot)) != snapshot.position.next then
    -- A concurrent transfer may have inserted the child and cleared pending between reads.
    let rows2 ← ManagedWarm.inventory link work
    let (pending2, snapshot2) ← selectionStatus tx link.policy g
    checkRows rows2 pending2 snapshot2
  else
    checkRows rows pending snapshot

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
