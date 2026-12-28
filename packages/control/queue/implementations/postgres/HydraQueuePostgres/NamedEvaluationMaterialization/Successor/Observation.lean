module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.Cursor

/-! Observe the physical producer of a scheduled or grouped report without changing
the trigger or logical realization identity. Neither journal is contacted. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation

open Hydra.Evaluator Hydra.Completion DurableQueue Checkpoint ScheduledObservation
open RealizationHandoff (SelectedIntent)
open NamedRealizationConsumer.Postgres RemoteEvaluationWork
open ManagedWarm (GroupLink)
open ResourceReservedPostgres (table)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Physical report identity. The caller retains the original logical attempt separately. -/
public structure Producer where
  /-- Protected producer authority. -/
  authority : String
  /-- Comparison operation on the original parent request. -/
  operation : UInt64
  /-- Evaluation assignment, independent of the realization's assignment. -/
  assignment : Nat
  /-- Actual producer attempt within the invocation. -/
  attempt : Journal.Attempt
  /-- Profile and producer token used by that attempt. -/
  source : ByteArray

private abbrev Result := Option (Producer × Option (SelectedIntent × Call))

private def initial (r : Reader) (trigger : Scheduled.Trigger) : IO Result := OptionT.run do
  let (g, child) ← OptionT.mk (ScheduledObservation.inspect r trigger)
  let work ← OptionT.lift (IO.ofExcept g.work)
  return (⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩, child)

private def ticket (r : Reader) (g : Grant) : IO (Option ByteArray) := OptionT.run do
  let answer ← r.tx s!"SELECT coalesce((SELECT encode(ticket,'hex')
    FROM {table}.successor_selection WHERE {PostgresSql.parentKey g.call.key}), 'pending')" true
  guard (answer != "pending")
  OptionT.lift (Hydra.Sql.decodeBlobIO "invalid successor ticket" answer)

private def observeDelivered (tx : Sql.Postgres.Transaction) (live : ManagedWarm.Transfer grouped)
    (ticketLink : ManagedWarm.Transfer grouped) (decoded : Except String Selection.Decoded)
    (winner : Call) (bytes : ByteArray) (expectedTarget : Option JournalAuthority.Id)
    (finishChild : SelectedIntent → Key → IO α) : IO (Producer × Option (SelectedIntent × α)) := do
  let d ← IO.ofExcept decoded
  unless expectedTarget.all (fun target => decide (d.target = target)) ∧ d.receipt.successor = winner do
    throw (IO.userError "changed successor winner")
  let producer : Producer := ⟨d.target.val, winner.operation, 1, d.suffix.attempt, d.suffix.source⟩
  let some child ← Selection.deliveredUsingWith tx live.policy ticketLink d.intent d.receipt bytes none
    | return (producer, none)
  let item := d.selection.registered
  let key ← Selection.deliveredChild (← Selection.inventory ticketLink d.selection) child
  return (producer, some (item, ← finishChild item key))

private def fromTicket (r : Reader) (trigger : Scheduled.Trigger) (g : Grant) (winner : Call) : IO Result :=
  OptionT.run do
    OptionT.lift r.verifyPolicy
    let bytes ← OptionT.mk (ticket r g)
    OptionT.lift <| observeDelivered r.tx r.link r.link
        (Selection.decode r.link r.render trigger g bytes) winner bytes none fun item key => do
      let offer ← Early.validateOffer r.destination.config r.rule item
      let call := ManagedWarm.proposal key offer
      let _ ← ManagedObservation.progress r.results item call
      return call

private def inspectUsing (r : Reader) (trigger : Scheduled.Trigger) (live : Bool) : IO Result :=
  OptionT.run do
    let (call, original) ← OptionT.lift (Scheduled.proposalAt r.link trigger r.authority r.claimant)
    let e := r.link.evaluator
    let c := e.config
    let read := ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits call
    let fromWinner (view : ResourceReservedPostgres.Decision.View)
        (winner : ResourceReservedPostgres.Decision.Grant) : OptionT IO _ := do
      let saved ← OptionT.lift (PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call)
      unless winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧ saved = some original do
        OptionT.lift (throw (IO.userError "unexpected scheduled replacement"))
      OptionT.mk (fromTicket r trigger ⟨call, 0, r.authority.val⟩ winner.row.call)
    let view ← OptionT.lift read
    let winner ← OptionT.mk (pure view.winner)
    if winner.row.assignment = 0 then
      if live then
        match ← (ScheduledObservation.observeLive r trigger).toBaseIO with
        | .ok (some (g, child)) =>
          let work ← OptionT.lift (IO.ofExcept g.work)
          return (⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩, child)
        | .ok none => failure
        | .error err =>
          -- Re-read once in case an assignment 0 -> 1 takeover committed concurrently.
          let view ← OptionT.lift read
          let winner ← OptionT.mk (pure view.winner)
          unless winner.row.assignment = 1 do OptionT.lift (throw err)
          fromWinner view winner
      else OptionT.mk (initial r trigger)
    else fromWinner view winner

/-- Read the original schedule or its single accepted replacement. Only
assignment one may use a replacement ticket. An accepted but undelivered
selection cannot authorize a child read. No active dispatch, settlement or
fresh report is inferred from these historical reads. -/
public def inspect (r : Reader) (trigger : Scheduled.Trigger) :
    IO (Option (Producer × Option (SelectedIntent × Call))) :=
  inspectUsing r trigger false

/-- Live read-only successor observation for gateway historical GETs. Uses
`ScheduledObservation.observeLive` on assignment zero so concurrent in-flight
transfers remain provisional instead of returning HTTP 500. -/
public def inspectLive (r : Reader) (trigger : Scheduled.Trigger) :
    IO (Option (Producer × Option (SelectedIntent × Call))) :=
  inspectUsing r trigger true

private def groupTicket (l : GroupLink) (trigger : Scheduled.Trigger)
    (original target : JournalAuthority.Id) (g : Grant) (winner : GrantCall) : IO (Option ByteArray) :=
  OptionT.run do
    let whereKey := PostgresSql.parentKey g.call.key
    let raw ← OptionT.lift <| l.evaluator.readTx s!"SELECT concat(c.frontier, ':', coalesce(
        (SELECT encode(ticket,'hex') FROM {table}.successor_selection WHERE {whereKey}),
        (SELECT 'orphan' FROM {table}.successor_delivery WHERE {whereKey}), 'pending'))
      FROM {table}.report_successors s JOIN {table}.report_cursor c USING (request_id, generation)
      WHERE {whereKey} AND s.predecessor = {g.call.operation} AND s.successor = {winner.operation}
        AND c.operation = s.predecessor AND c.frontier BETWEEN 0 AND 256
        AND c.total IS NULL AND c.outcome IS NULL AND c.pending IS NULL" true
    let [size, ticket] := raw.splitOn ":" | OptionT.lift <| throw (IO.userError "missing grouped successor transfer")
    let frontier ← OptionT.lift (Hydra.Sql.parseNatIO "invalid grouped successor frontier" size)
    let work ← OptionT.lift (IO.ofExcept (NamedCapacity.interpret winner.request.descriptor))
    let (producer, next) ← OptionT.lift (IO.ofExcept
      (candidate ⟨trigger, original, frontier, work.attempt.number, winner.operation, work.operation⟩ g target))
    unless producer = work ∧ next = winner do OptionT.lift (throw (IO.userError "crossed grouped successor"))
    guard (ticket != "pending")
    OptionT.lift (Hydra.Sql.decodeBlobIO "invalid grouped successor ticket" ticket)

private def inspectGroupFetched (link : GroupLink) (render : Render)
    (mkRender : Option (Array ResourceReservation.Limit → Render))
    (trigger : Scheduled.Trigger) (call : GrantCall) (expected : PostgresAdmission.Expected)
    (view : ResourceReservedPostgres.Decision.View) (original target : JournalAuthority.Id) :
    IO (Option (Producer × Option (SelectedIntent × Key))) :=
  OptionT.run do
    let e := link.evaluator
    let dest := link.destination
    let c := e.config
    let some winner := view.winner | OptionT.lift <| throw (IO.userError "missing grouped evaluator grant")
    let saved ← OptionT.lift (PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call)
    unless winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧ saved = some expected do
      OptionT.lift (throw (IO.userError "expected authorized grouped successor"))
    let g : Grant := ⟨call, 0, original.val⟩
    let bytes ← OptionT.mk (groupTicket link trigger original target g winner.row.call)
    let prepared := Selection.prepare trigger g bytes
    let fleetClaimants := mkRender.map fun _ => link.rule.placements.map (·.claimant)
    let attempt (current : Bool) (l : GroupLink) (r : Render) :=
      observeDelivered e.readTx link l (Selection.validate prepared bytes l r)
        winner.row.call bytes (some target) fun item key => do
          let rule ← if current && mkRender.isSome then do
            let eff ← GroupExpansion.resolveRuleForItem (e.readTx · true) (dest.writer · true)
              (Sql.encodeBlob link.policyBytes) link.rule dest.config.limits item
            pure eff.1
          else pure l.rule
          let _ ← ManagedObservation.observe (dest.writer · true) dest.config link.route.history
            link.route.scope rule item key fleetClaimants
          return key
    let currentRender := mkRender.elim render (· dest.config.limits)
    OptionT.lift <| Selection.retryTicket link mkRender (attempt true link currentRender) (attempt false)

/-- Read only the original trigger's assignment-one history. No ticket
returns none. A checked ticket awaiting delivery exposes its producer but
no child. When `mkRender` is supplied, resolves pre-expansion realizations
through `report_policy_history` and `group_migrations` in a single recursive
SQL CTE against the expanded fleet roster. -/
public def inspectGroup (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original target : JournalAuthority.Id)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) :
    IO (Option (Producer × Option (SelectedIntent × Key))) :=
  OptionT.run do
    let link ← OptionT.lift (verifiedGroup l)
    let e := link.evaluator
    let trigger ← OptionT.lift (Reconcile.triggerAt e scope token placement)
    let (call, expected) ← OptionT.lift (Scheduled.proposalAt link trigger original placement.claimant)
    let c := e.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read e.readTx c.pin c.pool c.limits call)
    OptionT.mk (inspectGroupFetched link render mkRender trigger call expected view original target)

/-- Read the grouped trigger's current assignment-zero or assignment-one
producer and any delivered child without requiring the caller to pin
whether a replacement authority took over. Reuses the already-fetched
`(link, trigger, call, expected, view)` on the assignment-one branch.
When `mkRender` is supplied, resolves pre-expansion realizations against
the expanded fleet roster. -/
public def inspectAnyGroup (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) :
    IO (Option (Producer × Option (SelectedIntent × Key))) :=
  OptionT.run do
    let link ← OptionT.lift (verifiedGroup l)
    let e := link.evaluator
    let trigger ← OptionT.lift (Reconcile.triggerAt e scope token placement)
    let (call, expected) ← OptionT.lift (Scheduled.proposalAt link trigger original placement.claimant)
    let c := e.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read e.readTx c.pin c.pool c.limits call)
    let winner ← OptionT.mk (pure view.winner)
    if winner.row.assignment = 0 then
      let (g, child) ← OptionT.mk (ScheduledObservation.inspectGroup l render scope token placement original mkRender)
      let work ← OptionT.lift (IO.ofExcept g.work)
      return (⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩, child)
    else if winner.row.assignment = 1 then
      let work ← OptionT.lift (IO.ofExcept (NamedCapacity.interpret winner.row.call.request.descriptor))
      let target ← OptionT.lift (IO.ofExcept (JournalAuthority.parse work.authority))
      OptionT.mk (inspectGroupFetched link render mkRender trigger call expected view original target)
    else
      OptionT.lift (throw (IO.userError "unconfirmed grouped evaluator grant"))

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation
