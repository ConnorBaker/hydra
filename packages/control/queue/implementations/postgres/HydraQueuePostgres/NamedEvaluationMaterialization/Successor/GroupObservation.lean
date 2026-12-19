module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm

/-! Read an explicitly authorized assignment-one producer and its logical
grouped child. Neither a live evaluator nor a dispatch permit is required. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation

open Hydra.Evaluator Hydra.Completion DurableQueue Checkpoint

open RealizationHandoff (SelectedIntent)

open NamedRealizationConsumer.Postgres RemoteEvaluationWork

open ManagedWarm (GroupLink)

private def reader (link : GroupLink) :=
  let e := link.evaluator
  PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer e.config)

-- Require an authorized conditional grant even before the ticket exists.
-- Selection.bound rechecks the full frozen prefix at the delivery read.

private def groupTicket (l : GroupLink) (trigger : Scheduled.Trigger)
    (original target : JournalAuthority.Id) (g : Grant) (winner : GrantCall) : IO (Option ByteArray) :=
  OptionT.run do
    let key := g.call.key
    let whereKey := s!"request_id = {key.request} AND generation = {key.generation}"
    let raw ← OptionT.lift <| reader l s!"SELECT concat(c.frontier, ':', coalesce(
        (SELECT encode(ticket,'hex') FROM hydra_resource_reserved.successor_selection WHERE {whereKey}),
        (SELECT 'orphan' FROM hydra_resource_reserved.successor_delivery WHERE {whereKey}), 'pending'))
      FROM hydra_resource_reserved.report_successors s
      JOIN hydra_resource_reserved.report_cursor c USING (request_id, generation)
      WHERE {whereKey} AND s.predecessor = {g.call.operation} AND s.successor = {winner.operation}
        AND c.operation = s.predecessor AND c.frontier BETWEEN 1 AND 256
        AND c.total IS NULL AND c.outcome IS NULL AND c.pending IS NULL" true
    let [size, ticket] := raw.splitOn ":" | OptionT.lift <| throw (IO.userError "missing grouped successor transfer")
    let some frontier := size.toNat? | OptionT.lift <| throw (IO.userError "invalid grouped successor frontier")
    let work ← OptionT.lift (IO.ofExcept (NamedCapacity.interpret winner.request.descriptor))
    let i : Intent := ⟨trigger, original, frontier, work.attempt.number, winner.operation, work.operation⟩
    let (producer, next) ← OptionT.lift (IO.ofExcept (candidate i g target))
    unless producer = work ∧ next = winner do
      OptionT.lift (throw (IO.userError "crossed grouped successor"))
    guard (ticket != "pending")
    let some bytes := Sql.decodeBlob ticket | OptionT.lift <| throw (IO.userError "invalid grouped successor ticket")
    return bytes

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
    unless winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧
        saved = some expected do
      OptionT.lift (throw (IO.userError "expected authorized grouped successor"))
    let g : Grant := ⟨call, 0, original.val⟩
    let bytes ← OptionT.mk (groupTicket link trigger original target g winner.row.call)
    let d ← OptionT.lift (IO.ofExcept (Selection.decode link render trigger g bytes))
    unless d.target = target ∧ d.receipt.successor = winner.row.call do
      OptionT.lift (throw (IO.userError "changed grouped successor winner"))
    let p : Producer := ⟨target.val, winner.row.call.operation, 1, d.suffix.attempt, d.suffix.source⟩
    match ← OptionT.lift (deliveredUsing (reader link) link d bytes) with
    | none => return (p, none)
    | some child =>
      let some key ← OptionT.lift (Selection.inventory link d)
        | OptionT.lift (throw (IO.userError "missing delivered grouped child"))
      unless key.request = child do
        OptionT.lift (throw (IO.userError "different delivered grouped child"))
      let item := d.selection.registered
      let dest := link.destination
      let _ ← OptionT.lift (ManagedObservation.observe (dest.writer · true) dest.config link.route.history
        link.route.scope link.rule item key)
      return (p, some (item, key))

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

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation
