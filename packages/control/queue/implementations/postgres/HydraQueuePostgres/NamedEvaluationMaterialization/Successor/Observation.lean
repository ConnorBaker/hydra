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

private def deliveredUsing (tx : Sql.Postgres.Transaction) (link : ManagedWarm.Transfer grouped)
    (d : Selection.Decoded) (bytes : ByteArray) : IO (Option UInt64) :=
  Selection.deliveredUsing tx link d.intent d.receipt bytes none

private def observeDelivered {α : Type} (tx : Sql.Postgres.Transaction)
    (link : ManagedWarm.Transfer grouped) (render : Render) (trigger : Scheduled.Trigger)
    (g : Grant) (winner : Call) (bytes : ByteArray) (expectedTarget : Option JournalAuthority.Id)
    (finishChild : SelectedIntent → Key → IO α) : IO (Producer × Option (SelectedIntent × α)) := do
  let d ← IO.ofExcept (Selection.decode link render trigger g bytes)
  unless expectedTarget.all (fun target => decide (d.target = target)) ∧ d.receipt.successor = winner do
    throw (IO.userError "changed successor winner")
  let producer : Producer := ⟨d.target.val, winner.operation, 1, d.suffix.attempt, d.suffix.source⟩
  match ← deliveredUsing tx link d bytes with
  | none => return (producer, none)
  | some child =>
    let some key ← Selection.inventory link d | throw (IO.userError "missing delivered child")
    unless key.request = child do throw (IO.userError "different delivered child")
    let item := d.selection.registered
    return (producer, some (item, ← finishChild item key))

private def fromTicket (r : Reader) (trigger : Scheduled.Trigger) (g : Grant) (winner : Call) : IO Result :=
  OptionT.run do
    OptionT.lift r.verifyPolicy
    let bytes ← OptionT.mk (ticket r g)
    OptionT.lift <| observeDelivered r.tx r.link r.render trigger g winner bytes none fun item key => do
      let offer ← Early.validateOffer r.destination.config r.rule item
      let call := ManagedWarm.proposal key offer
      let _ ← ManagedObservation.progress r.results item call
      return call

/-- Read the original schedule or its single accepted replacement. Only
assignment one may use a replacement ticket. An accepted but undelivered
selection cannot authorize a child read. No active dispatch, settlement or
fresh report is inferred from these historical reads. -/
public def inspect (r : Reader) (trigger : Scheduled.Trigger) :
    IO (Option (Producer × Option (SelectedIntent × Call))) :=
  OptionT.run do
    let (call, original) ← OptionT.lift (Scheduled.proposalAt r.link trigger r.authority r.claimant)
    let e := r.link.evaluator
    let c := e.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits call)
    let winner ← OptionT.mk (pure view.winner)
    if winner.row.assignment = 0 then
      OptionT.mk (initial r trigger)
    else
      let saved ← OptionT.lift (PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call)
      unless winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧ saved = some original do
        OptionT.lift (throw (IO.userError "unexpected scheduled replacement"))
      OptionT.mk (fromTicket r trigger ⟨call, 0, r.authority.val⟩ winner.row.call)

/-- Live read-only successor observation for gateway historical GETs. Uses
`ScheduledObservation.observeLive` on assignment zero so concurrent in-flight
transfers remain provisional instead of returning HTTP 500. -/
public def inspectLive (r : Reader) (trigger : Scheduled.Trigger) :
    IO (Option (Producer × Option (SelectedIntent × Call))) :=
  OptionT.run do
    let (call, original) ← OptionT.lift (Scheduled.proposalAt r.link trigger r.authority r.claimant)
    let e := r.link.evaluator
    let c := e.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits call)
    let winner ← OptionT.mk (pure view.winner)
    if winner.row.assignment = 0 then
      match ← (ScheduledObservation.observeLive r trigger).toBaseIO with
      | .ok (some (g, child)) =>
        let work ← OptionT.lift (IO.ofExcept g.work)
        return (⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩, child)
      | .ok none => failure
      | .error err =>
        -- Re-read once in case an assignment 0 -> 1 takeover committed concurrently.
        let view2 ← OptionT.lift (ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits call)
        let winner2 ← OptionT.mk (pure view2.winner)
        if winner2.row.assignment = 1 then
          let saved ← OptionT.lift (PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call)
          unless view2.receipt = some (.recorded (.granted 0)) ∧ saved = some original do
            OptionT.lift (throw (IO.userError "unexpected scheduled replacement"))
          OptionT.mk (fromTicket r trigger ⟨call, 0, r.authority.val⟩ winner2.row.call)
        else
          OptionT.lift (throw err)
    else
      let saved ← OptionT.lift (PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call)
      unless winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧ saved = some original do
        OptionT.lift (throw (IO.userError "unexpected scheduled replacement"))
      OptionT.mk (fromTicket r trigger ⟨call, 0, r.authority.val⟩ winner.row.call)

private def reader (link : GroupLink) := link.evaluator.readTx

private def groupTicket (l : GroupLink) (trigger : Scheduled.Trigger)
    (original target : JournalAuthority.Id) (g : Grant) (winner : GrantCall) : IO (Option ByteArray) :=
  OptionT.run do
    let whereKey := PostgresSql.parentKey g.call.key
    let raw ← OptionT.lift <| reader l s!"SELECT concat(c.frontier, ':', coalesce(
        (SELECT encode(ticket,'hex') FROM {table}.successor_selection WHERE {whereKey}),
        (SELECT 'orphan' FROM {table}.successor_delivery WHERE {whereKey}), 'pending'))
      FROM {table}.report_successors s JOIN {table}.report_cursor c USING (request_id, generation)
      WHERE {whereKey} AND s.predecessor = {g.call.operation} AND s.successor = {winner.operation}
        AND c.operation = s.predecessor AND c.frontier BETWEEN 1 AND 256
        AND c.total IS NULL AND c.outcome IS NULL AND c.pending IS NULL" true
    let [size, ticket] := raw.splitOn ":" | OptionT.lift <| throw (IO.userError "missing grouped successor transfer")
    let frontier ← OptionT.lift (Hydra.Sql.parseNatIO "invalid grouped successor frontier" size)
    let work ← OptionT.lift (IO.ofExcept (NamedCapacity.interpret winner.request.descriptor))
    let (producer, next) ← OptionT.lift (IO.ofExcept
      (candidate ⟨trigger, original, frontier, work.attempt.number, winner.operation, work.operation⟩ g target))
    unless producer = work ∧ next = winner do OptionT.lift (throw (IO.userError "crossed grouped successor"))
    guard (ticket != "pending")
    OptionT.lift (Hydra.Sql.decodeBlobIO "invalid grouped successor ticket" ticket)

/-- Read only the original trigger's assignment-one history. No ticket
returns none. A checked ticket awaiting delivery exposes its producer but
no child. Any other assignment or incomplete delivery history fails. -/
public def inspectGroup (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original target : JournalAuthority.Id) :
    IO (Option (Producer × Option (SelectedIntent × Key))) :=
  OptionT.run do
    let link ← OptionT.lift (verifiedGroup l)
    let e := link.evaluator
    let trigger ← OptionT.lift (Reconcile.triggerAt e scope token placement)
    let (call, expected) ← OptionT.lift (Scheduled.proposalAt link trigger original placement.claimant)
    let c := e.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read (reader link) c.pin c.pool c.limits call)
    let some winner := view.winner | OptionT.lift <| throw (IO.userError "missing grouped evaluator grant")
    let saved ← OptionT.lift (PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call)
    unless winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧ saved = some expected do
      OptionT.lift (throw (IO.userError "expected authorized grouped successor"))
    let g : Grant := ⟨call, 0, original.val⟩
    let bytes ← OptionT.mk (groupTicket link trigger original target g winner.row.call)
    OptionT.lift <| observeDelivered (reader link) link render trigger g winner.row.call bytes (some target)
      fun item key => do
        let dest := link.destination
        let _ ← ManagedObservation.observe (dest.writer · true) dest.config link.route.history
          link.route.scope link.rule item key
        return key

/-- Read the grouped trigger's current assignment-zero or assignment-one
producer and any delivered child without requiring the caller to pin
whether a replacement authority took over. Absence of a winner returns
none; any assignment beyond one or unconfirmed grant fails closed. -/
public def inspectAnyGroup (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id) :
    IO (Option (Producer × Option (SelectedIntent × Key))) :=
  OptionT.run do
    let link ← OptionT.lift (verifiedGroup l)
    let e := link.evaluator
    let trigger ← OptionT.lift (Reconcile.triggerAt e scope token placement)
    let (call, _) ← OptionT.lift (Scheduled.proposalAt link trigger original placement.claimant)
    let c := e.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read (reader link) c.pin c.pool c.limits call)
    let winner ← OptionT.mk (pure view.winner)
    if winner.row.assignment = 0 then
      let (g, child) ← OptionT.mk (ScheduledObservation.inspectGroup l render scope token placement original)
      let work ← OptionT.lift (IO.ofExcept g.work)
      return (⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩, child)
    else if winner.row.assignment = 1 then
      let work ← OptionT.lift (IO.ofExcept (NamedCapacity.interpret winner.row.call.request.descriptor))
      let target ← OptionT.lift (IO.ofExcept (JournalAuthority.parse work.authority))
      OptionT.mk (inspectGroup l render scope token placement original target)
    else
      OptionT.lift (throw (IO.userError "unconfirmed grouped evaluator grant"))

/-- Variant of `inspectGroup` that resolves pre-expansion realizations through
`report_policy_history` and `group_migrations` and verifies them against the
expanded fleet roster. -/
public def inspectGroupWithHistory (l : GroupLink)
    (mkRender : Array ResourceReservation.Limit → Render)
    (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original target : JournalAuthority.Id) :
    IO (Option (Producer × Option (SelectedIntent × Key))) :=
  OptionT.run do
    let link ← OptionT.lift (verifiedGroup l)
    let e := link.evaluator
    let dest := link.destination
    let trigger ← OptionT.lift (Reconcile.triggerAt e scope token placement)
    let (call, expected) ← OptionT.lift (Scheduled.proposalAt link trigger original placement.claimant)
    let c := e.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read (reader link) c.pin c.pool c.limits call)
    let some winner := view.winner | OptionT.lift <| throw (IO.userError "missing grouped evaluator grant")
    let saved ← OptionT.lift (PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call)
    unless winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧ saved = some expected do
      OptionT.lift (throw (IO.userError "expected authorized grouped successor"))
    let g : Grant := ⟨call, 0, original.val⟩
    let bytes ← OptionT.mk (groupTicket link trigger original target g winner.row.call)
    let fleetClaimants := link.rule.placements.map (·.claimant)
    let currentRender := mkRender dest.config.limits
    match ← (observeDelivered (reader link) link currentRender trigger g winner.row.call bytes (some target)
      fun item key => do
        let effRule ← GroupExpansion.resolveRuleForItem (e.source · true) (dest.writer · true)
          (Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link)) link.rule dest.config.limits item
        let _ ← ManagedObservation.observeWithRoster (dest.writer · true) dest.config link.route.history
          link.route.scope effRule.1 item key fleetClaimants
        return key).toBaseIO with
    | .ok res => return res
    | .error currentErr =>
      -- Check if the ticket was minted under a verified pre-expansion policy.
      let mut curPolicyHex := Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link)
      let mut found? : Option (Producer × Option (SelectedIntent × Key)) := none
      let hasMig ← OptionT.lift <| dest.writer s!"SELECT to_regclass('{table}.group_migrations') IS NOT NULL" true
      if hasMig != "t" then OptionT.lift (throw currentErr)
      let hasPolHist ← OptionT.lift <| e.source s!"SELECT to_regclass('{table}.report_policy_history') IS NOT NULL" true
      if hasPolHist != "t" then OptionT.lift (throw currentErr)
      for _ in [:8] do
        let reply ← OptionT.lift <| dest.writer s!"SELECT COALESCE((SELECT entry::text FROM {table}.group_migrations m,
          jsonb_array_elements(m.lane_policies) AS entry
          WHERE entry->>'newPolicy' = convert_from({PostgresSql.sqlText curPolicyHex}, 'UTF8')
          ORDER BY m.id DESC LIMIT 1), 'null')" true
        if reply == "null" || reply.isEmpty then break
        let hist : GroupExpansion.HistoricalPolicy ← OptionT.lift <|
          IO.ofExcept (Lean.Json.parse reply >>= Lean.fromJson?)
        unless (Hydra.Sql.decodeBlob hist.oldPolicy).isSome do break
        let histOk ← OptionT.lift <| e.source s!"SELECT COALESCE((SELECT 'ok' FROM {table}.report_policy_history
          WHERE policy = decode('{hist.oldPolicy}', 'hex')), 'no')" true
        unless histOk == "ok" do break
        let histLink : GroupLink := {link with
          destination := {dest with config := {dest.config with limits := hist.oldLimits}}
          rule := hist.oldRule}
        match ← (observeDelivered (reader link) histLink (mkRender hist.oldLimits) trigger g winner.row.call bytes (some target)
          fun item key => do
            let _ ← ManagedObservation.observeWithRoster (dest.writer · true) dest.config link.route.history
              link.route.scope hist.oldRule item key fleetClaimants
            return key).toBaseIO with
        | .ok res => found? := some res; break
        | .error _ => curPolicyHex := hist.oldPolicy
      match found? with
      | some res => return res
      | none => OptionT.lift (throw currentErr)

/-- Variant of `inspectAnyGroup` that resolves pre-expansion realizations through
`report_policy_history` and `group_migrations` and verifies them against the
expanded fleet roster. -/
public def inspectAnyGroupWithHistory (l : GroupLink)
    (mkRender : Array ResourceReservation.Limit → Render)
    (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id) :
    IO (Option (Producer × Option (SelectedIntent × Key))) :=
  OptionT.run do
    let link ← OptionT.lift (verifiedGroup l)
    let e := link.evaluator
    let trigger ← OptionT.lift (Reconcile.triggerAt e scope token placement)
    let (call, _) ← OptionT.lift (Scheduled.proposalAt link trigger original placement.claimant)
    let c := e.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read (reader link) c.pin c.pool c.limits call)
    let winner ← OptionT.mk (pure view.winner)
    if winner.row.assignment = 0 then
      let (g, child) ← OptionT.mk (ScheduledObservation.inspectGroupWithHistory l mkRender scope token placement original)
      let work ← OptionT.lift (IO.ofExcept g.work)
      return (⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩, child)
    else if winner.row.assignment = 1 then
      let work ← OptionT.lift (IO.ofExcept (NamedCapacity.interpret winner.row.call.request.descriptor))
      let target ← OptionT.lift (IO.ofExcept (JournalAuthority.parse work.authority))
      OptionT.mk (inspectGroupWithHistory l mkRender scope token placement original target)
    else
      OptionT.lift (throw (IO.userError "unconfirmed grouped evaluator grant"))

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation
