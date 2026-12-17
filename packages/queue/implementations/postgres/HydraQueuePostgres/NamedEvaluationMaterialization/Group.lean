module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraCompletionPostgres.ResourceReserved
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import HydraWorker.ReservationScope.Core
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Exact scheduled transfer into a co-located managed fleet. The evaluator
checkpoint authorizes registration. Only complete enrollment authorizes the
scheduler to compare operations. No transfer step chooses a worker. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

open Hydra.Completion Hydra.Evaluator DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open ManagedWarm (GroupLink)

namespace ManagedWarm

-- Use the destination writer for both the registry and queue. Even
-- registration and enrollment retries require the same installed audience.
private def boundGroup (l : GroupLink) : IO GroupLink := do
  let d := l.destination
  let e := l.evaluator
  unless JournalAuthority.valid l.rule.authority && Profiles.validKey l.rule.profile &&
      l.rule.placements.size > 1 && d.config.scopes.isEmpty && d.config.policy.isNone &&
      Agent.ReservationScope.valid l.route.scope && Agent.ReservationScope.valid l.route.history &&
      e.config.pin.identity != d.config.pin.identity do
    throw (IO.userError "expected a dedicated managed placement group")
  discard <| IO.ofExcept (PlacementSet.validate l.rule)
  let ids := (l.rule.placements.map (·.claimant)).qsort (· < ·)
  let claimants := String.intercalate "," (ids.map toString).toList
  let table := ResourceReservedPostgres.table
  let guard := s!"DO $group$ BEGIN
    IF NOT EXISTS (SELECT FROM {table}.pool p JOIN {table}.warm_fleet f
        USING (singleton, lineage, binding)
        WHERE f.wire_history = decode('{l.route.history}', 'hex')
          AND f.scope = decode('{l.route.scope}', 'hex')
          AND f.claimants = ARRAY[{claimants}]::numeric[]
          AND f.claimants = ARRAY(SELECT claimant FROM {table}.warm_workers ORDER BY claimant))
      THEN RAISE EXCEPTION 'changed managed placement fleet'; END IF;
    END $group$;"
  let tx := PostgresAdmission.Identity.ledger d.writer l.target
  let checked : Hydra.Sql.Postgres.Transaction := fun sql ro => tx (guard ++ sql) ro
  let link := {l with destination := {d with source := checked, writer := checked}}
  (PostgresAdmission.Identity.scope e.source e.writer e.config).binding.verify
  link.target.binding.verify
  return link

/-- Bind the whole rule and destination audience before accepting work. -/
public def installGroup (l : GroupLink) : IO Unit := do
  let link ← boundGroup l
  link.destination.config.pin.verify
  provision link.tx link.policy

private def validateGroup (l : GroupLink) (item : SelectedIntent) : IO Unit :=
  discard <| IO.ofExcept (PlacementSet.discover l.rule l.destination.config.limits item item)

private def confirmGroup (l : GroupLink) (item : SelectedIntent) (key : Key) : IO Unit := do
  let d := l.destination
  let _ ← PostgresAdmission.Enrollment.retainRegistered d.writer d.config l.rule item key
  let _ ← NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
    l.route.history l.route.scope l.rule item key
  pure ()

private def deliverGroup (l : GroupLink) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO Bool := do
  let e := l.evaluator
  let work ← Early.prepareAgainst e.source e.writer e.config l.rule l.policy g route
  let some page ← nextPage l work g route | return false
  let item ← IO.ofExcept (classify l render g page)
  validateGroup l item
  let page ← originalPage l.tx l.policy g page item.evidence
  let before ← appendFrom l g item page
  accept l.tx l.policy g before page item.evidence
  let key ← Early.confirm l.destination.source l.destination.config item
  finish l.tx l.policy g before page item.evidence
  unless (← readback l.tx l.policy g ⟨⟨page.start, none⟩, {page with terminal := none}⟩).isSome do
    throw (IO.userError "unconfirmed managed group checkpoint")
  confirmGroup l item key
  return true

end ManagedWarm

/-- Exact installed bytes also used by the scheduled roster. -/
public def ScheduledObservation.groupPolicyBytes (l : GroupLink) : ByteArray := l.policy.policy

private def verifiedGroup (l : GroupLink) : IO GroupLink := do
  let link ← ManagedWarm.boundGroup l
  let e := link.evaluator
  let tx := PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer e.config)
  let table := ResourceReservedPostgres.table
  let expected := Hydra.Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link)
  let answer ← tx s!"SELECT 'matched'
    FROM {table}.pool p JOIN {table}.report_policy b
      ON b.singleton AND b.lineage = p.lineage AND b.binding = p.binding
    WHERE p.singleton AND b.policy = decode('{expected}', 'hex')" true
  unless answer == "matched" do throw (IO.userError "scheduled group transfer policy differs")
  return link

/-- Check both registrations, the managed fleet and the v2 policy using reads only. -/
public def ScheduledObservation.verifyGroup (l : GroupLink) : IO Unit :=
  discard (verifiedGroup l)

namespace Reconcile

private def triggerAt (e : ManagedWarm.Ledger) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) : IO Scheduled.Trigger := do
  unless e.config.scopes.contains scope do throw (IO.userError "unserved evaluator scope")
  let registry ← Scheduled.registry e
  let some run ← registry.lookup scope.toUTF8 token | throw (IO.userError "missing scheduled trigger")
  let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
  let .single enrolled ← IO.ofExcept (Lean.Json.parse text >>= EvaluationEnrollment.Schedule.decode)
    | throw (IO.userError "expected one scheduled evaluator")
  unless Lean.toJson enrolled == Lean.toJson placement do
    throw (IO.userError "changed scheduled evaluation placement")
  return ⟨scope, token, run⟩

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
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) :
    IO Unit := do
  let link ← verifiedGroup l
  let trigger ← triggerAt link.evaluator scope token placement
  let g ← originalGrant link trigger id placement.claimant
  restoreGroup link render g

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Exact registration and queue checks following a checkpoint repair. -/
public def RepairedGroup (l : GroupLink) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id)
    (s t : Token) : Prop :=
  ∃ link a trigger b g x item key y rows z decision,
    verifiedGroup l s = .ok link a ∧
    triggerAt link.evaluator scope token placement a = .ok trigger b ∧
    originalGrant link trigger id placement.claimant b = .ok g x ∧
    g.assignment = 0 ∧ g.authority = id.val ∧
    restoreWith link render g (ManagedWarm.validateGroup link) x = .ok (item, key, ()) y ∧
    PostgresAdmission.Enrollment.RetainedGroup link.destination.writer
      link.destination.config link.rule item key rows y z ∧
    NamedRealizationConsumer.Postgres.ManagedObservation.Observed (link.destination.writer · true)
      link.destination.config link.route.history link.route.scope link.rule item key decision z t

/-- A completed checkpoint alone cannot yield success. Repair also needs
the exact group write receipt and the grouped observation for this child. -/
public theorem repairedGroup {l render scope token placement id s t}
    (ok : recoverGroup l render scope token placement id s = .ok () t) :
    RepairedGroup l render scope token placement id s t := by
  unfold recoverGroup at ok
  obtain ⟨link, a, checked, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨trigger, b, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨g, x, original, ok⟩ := Hydra.EST.bind_ok.mp ok
  have grant := original_granted original
  unfold restoreGroup at ok
  obtain ⟨⟨item, key, ⟨⟩⟩, y, restored, ok⟩ := Hydra.EST.bind_ok.mp ok
  unfold ManagedWarm.confirmGroup at ok
  obtain ⟨rows, z, retained, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨decision, _, observed, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases ok
  exact ⟨link, a, trigger, b, g, x, item, key, y, rows, z, decision,
    checked, found, original, grant.1, grant.2.1, restored,
    PostgresAdmission.Enrollment.retainedGroup retained,
    NamedRealizationConsumer.Postgres.ManagedObservation.observedGroup observed⟩

-- A positive probe only permits a full recheck. If the first enrollment
-- transaction was interrupted, repair without consulting the producer.
private def alreadyDelivered (l : GroupLink) (render : Render) (g : Grant) (work : Descriptor)
    (snapshot : Snapshot) : IO Bool := do
  let page ← IO.ofExcept (ManagedWarm.lastPage work snapshot)
  let item ← IO.ofExcept (ManagedWarm.classify l render g page)
  let [(saved, key)] := (← ManagedWarm.inventory l work).toList
    | throw (IO.userError "missing or ambiguous grouped registration")
  unless saved = item do throw (IO.userError "changed grouped selection")
  let d := l.destination
  let answer ← d.writer s!"SELECT CASE WHEN EXISTS (SELECT
      FROM {ResourceReservedPostgres.table}.proposal_enrollment
      WHERE scope = {PostgresAdmission.Enrollment.caller l.target}
        AND request_id = {key.request} AND generation = {key.generation})
    THEN 'present' ELSE 'absent' END" true
  if answer == "absent" then return false
  unless answer == "present" do throw (IO.userError "unconfirmed grouped enrollment")
  discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
    l.route.history l.route.scope l.rule item key
  return true

private def visitGroupUsing (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (held : IO Unit) : IO Bool := do
  let link ← verifiedGroup l
  let e := link.evaluator
  let trigger ← triggerAt e scope token placement
  let current ← Scheduled.observe link trigger route
  if let some g := current then
    let (pending, snapshot) ← selectionStatus link.tx link.policy g
    let work ← IO.ofExcept g.work
    if pending then
      restoreGroup link render g
      return true
    if (← IO.ofExcept (ManagedWarm.resume link work snapshot)) != snapshot.position.next then
      if ← alreadyDelivered link render g work snapshot then held
      else restoreGroup link render g
      return true
  discard <| Scheduled.enroll link trigger route
  let .stopped ← PostgresAdmission.Identity.runOnce e.source e.writer e.config 8 "evaluation"
      (fun frame => pure frame.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause)
    | throw (IO.userError "interrupted evaluator admission")
  held
  let some g ← Scheduled.observe link trigger route | return false
  ManagedWarm.deliverGroup link render g route

/-- A retained selection can only repair its original group. Fresh work
still requires current evaluator admission and a live protected journal. -/
public def visitGroup (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO Bool := do
  let e := l.evaluator
  let held := NamedEvaluationConsumer.Postgres.runOnce e.source e.writer e.config
    #[Endpoint.bound route] decode quiescent 8
  visitGroupUsing l render scope token placement route held

end Reconcile

/-- The gateway and issuer share this assignment-zero association. A
registered child without a completed checkpoint and whole group fails. -/
public def ScheduledObservation.inspectGroup (l : GroupLink) (render : Render)
    (scope : String) (token : ByteArray) (placement : EvaluationEnrollment.Placement)
    (id : JournalAuthority.Id) : IO (Option (Grant × Option (SelectedIntent × Key))) := do
  let link ← verifiedGroup l
  let e := link.evaluator
  let d := link.destination
  let trigger ← Reconcile.triggerAt e scope token placement
  let (call, original) ← Scheduled.proposalAt link trigger id placement.claimant
  let c := e.config
  let tx := PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c)
  let view ← ResourceReservedPostgres.Decision.read tx c.pin c.pool c.limits call
  if view.winner.isNone then return none
  let saved ← PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call
  unless view.receipt = some (.recorded (.granted 0)) ∧
      view.winner.map (·.row.call) = some call ∧ saved = some original do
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
  let expected ← IO.ofExcept (ManagedWarm.classify link render g page)
  unless !pending && decide (expected = item) do throw (IO.userError "changed grouped report")
  discard <| NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
    link.route.history link.route.scope link.rule expected key
  return some (g, some (item, key))

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
