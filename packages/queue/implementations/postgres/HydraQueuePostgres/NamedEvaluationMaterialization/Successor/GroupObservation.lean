module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Read an explicitly authorized assignment-one producer and its logical
grouped child. Neither a live evaluator nor a dispatch permit is required. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation

open Hydra.Evaluator Hydra.Completion DurableQueue Checkpoint
open RealizationHandoff (SelectedIntent)
open NamedRealizationConsumer.Postgres RemoteEvaluationWork
open ManagedWarm (GroupLink)

local notation "Token" => ST.Internal.Void IO.RealWorld

-- Early.ledger takes a roster lock for admissions, even for a query.
-- Use the same identity guard as the ordinary read-only observer.
private def reader (link : GroupLink) :=
  let e := link.evaluator
  PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer e.config)

-- Require an authorized conditional grant even before the ticket exists.
-- Selection.bound rechecks the full frozen prefix at the delivery read.
private def groupTicket (l : GroupLink) (trigger : Scheduled.Trigger)
    (original target : JournalAuthority.Id) (g : Grant) (winner : GrantCall) : IO (Option ByteArray) := do
  let key := g.call.key
  let whereKey := s!"request_id = {key.request} AND generation = {key.generation}"
  let raw ← reader l s!"SELECT concat(c.frontier, ':', coalesce(
      (SELECT encode(ticket,'hex') FROM hydra_resource_reserved.successor_selection WHERE {whereKey}),
      (SELECT 'orphan' FROM hydra_resource_reserved.successor_delivery WHERE {whereKey}), 'pending'))
    FROM hydra_resource_reserved.report_successors s
    JOIN hydra_resource_reserved.report_cursor c USING (request_id, generation)
    WHERE {whereKey} AND s.predecessor = {g.call.operation} AND s.successor = {winner.operation}
      AND c.operation = s.predecessor AND c.frontier BETWEEN 1 AND 256
      AND c.total IS NULL AND c.outcome IS NULL AND c.pending IS NULL" true
  let [size, ticket] := raw.splitOn ":" | throw (IO.userError "missing grouped successor transfer")
  let some frontier := size.toNat? | throw (IO.userError "invalid grouped successor frontier")
  let work ← IO.ofExcept (NamedCapacity.interpret winner.request.descriptor)
  let i : Intent := ⟨trigger, original, frontier, work.attempt.number, winner.operation, work.operation⟩
  let (producer, next) ← IO.ofExcept (candidate i g target)
  unless producer = work ∧ next = winner do throw (IO.userError "crossed grouped successor")
  if ticket == "pending" then return none
  let some bytes := Sql.decodeBlob ticket | throw (IO.userError "invalid grouped successor ticket")
  return some bytes

/-- Read only the original trigger's assignment-one history. No ticket
returns none. A checked ticket awaiting delivery exposes its producer but
no child. Any other assignment or incomplete delivery history fails. -/
public def inspectGroup (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original target : JournalAuthority.Id) :
    IO (Option (Producer × Option (SelectedIntent × Key))) := do
  let link ← verifiedGroup l
  let e := link.evaluator
  let trigger ← Reconcile.triggerAt e scope token placement
  let (call, expected) ← Scheduled.proposalAt link trigger original placement.claimant
  let c := e.config
  let view ← ResourceReservedPostgres.Decision.read (reader link) c.pin c.pool c.limits call
  let some winner := view.winner | throw (IO.userError "missing grouped evaluator grant")
  let saved ← PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call
  unless winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧
      saved = some expected do throw (IO.userError "expected authorized grouped successor")
  let g : Grant := ⟨call, 0, original.val⟩
  let some bytes ← groupTicket link trigger original target g winner.row.call | return none
  let d ← IO.ofExcept (Selection.decode link render trigger g bytes)
  unless d.target = target ∧ d.receipt.successor = winner.row.call do
    throw (IO.userError "changed grouped successor winner")
  let p : Producer := ⟨target.val, winner.row.call.operation, 1, d.suffix.attempt, d.suffix.source⟩
  let some child ← deliveredUsing (reader link) link d bytes | return some (p, none)
  let some key ← Selection.inventory link d | throw (IO.userError "missing delivered grouped child")
  unless key.request = child do throw (IO.userError "different delivered grouped child")
  let item := d.selection.registered
  let dest := link.destination
  let _ ← ManagedObservation.observe (dest.writer · true) dest.config link.route.history
    link.route.scope link.rule item key
  return some (p, some (item, key))

private theorem preserved {l link : GroupLink} {s t : Token}
    (ok : verifiedGroup l s = .ok link t) :
    link.rule = l.rule ∧ link.route = l.route ∧ link.destination.config = l.destination.config := by
  unfold verifiedGroup at ok
  obtain ⟨_, _, bound, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  cases ok
  unfold ManagedWarm.boundGroup at bound
  split at bound
  case isFalse => contradiction
  obtain ⟨_, _, _, bound⟩ := Hydra.EST.bind_ok.mp bound
  obtain ⟨_, _, _, bound⟩ := Hydra.EST.bind_ok.mp bound
  obtain ⟨_, _, _, bound⟩ := Hydra.EST.bind_ok.mp bound
  cases bound
  exact ⟨rfl, rfl, rfl⟩

private theorem exactTrigger {e scope token placement trigger} {s t : Token}
    (ok : Reconcile.triggerAt e scope token placement s = .ok trigger t) :
    trigger.scope = scope ∧ trigger.token = token := by
  unfold Reconcile.triggerAt at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_ | run, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  · contradiction
  dsimp only at ok
  cases h : String.fromUTF8? run.binding with
  | none => rw [h] at ok; cases ok
  | some text =>
    rw [h] at ok
    obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    case h_2 => contradiction
    split at ok
    case isFalse => contradiction
    cases ok
    exact ⟨rfl, rfl⟩

/-- The original enrollment, replacement winner and immutable delivery
refer to the same trigger. The physical producer comes from the successor.
The destination observation checks every index under the original rule. -/
public def GroupAssociated (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original target : JournalAuthority.Id)
    (p : Producer) (item : SelectedIntent) (key : Key) (s t : Token) : Prop :=
  ∃ link a trigger b call expected c view u winner v bytes x d y z decision,
    let e := link.evaluator
    let g : Grant := ⟨call, 0, original.val⟩
    verifiedGroup l s = .ok link a ∧ link.rule = l.rule ∧ link.route = l.route ∧
    link.destination.config = l.destination.config ∧
    Reconcile.triggerAt e scope token placement a = .ok trigger b ∧
    trigger.scope = scope ∧ trigger.token = token ∧
    Scheduled.proposalAt link trigger original placement.claimant b = .ok (call, expected) c ∧
    ResourceReservedPostgres.Decision.read (reader link) e.config.pin e.config.pool e.config.limits
      call .ordinary c = .ok view u ∧
    view.winner = some winner ∧ winner.row.assignment = 1 ∧
    view.receipt = some (.recorded (.granted 0)) ∧
    PostgresAdmission.Identity.observeEnrollment e.source e.writer e.config .ordinary call u =
      .ok (some expected) v ∧
    groupTicket link trigger original target g winner.row.call v = .ok (some bytes) x ∧
    Selection.decode link render trigger g bytes = .ok d ∧
    d.receipt.original = g ∧ d.target = target ∧ d.receipt.successor = winner.row.call ∧
    p = ⟨target.val, winner.row.call.operation, 1, d.suffix.attempt, d.suffix.source⟩ ∧
    deliveredUsing (reader link) link d bytes x = .ok (some key.request) y ∧
    Selection.inventory link d y = .ok (some key) z ∧
    item = d.selection.registered ∧ item.origin.attempt = trigger.run.attempt ∧
    ManagedObservation.Observed (link.destination.writer · true) link.destination.config
      link.route.history link.route.scope link.rule item key decision z t

/-- A returned child cannot use a predecessor grant as its producer or
a singleton enrollment as evidence of the complete group. -/
public theorem inspectedGroup {l render scope token placement original target p item key s t}
    (ok : inspectGroup l render scope token placement original target s = .ok (some (p, some (item, key))) t) :
    GroupAssociated l render scope token placement original target p item key s t := by
  unfold inspectGroup at ok
  obtain ⟨link, _, verified, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨trigger, _, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨call, expected⟩, _, proposed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨view, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases h : view.winner with
  | none => rw [h] at ok; contradiction
  | some winner =>
    rw [h] at ok
    dsimp only at ok
    obtain ⟨_, _, enrolled, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    case isFalse => contradiction
    rename_i pinned
    rw [pinned.2.2] at enrolled
    obtain ⟨_ | bytes, _, ticket, ok⟩ := Hydra.EST.bind_ok.mp ok
    · cases ok
    dsimp only at ok
    obtain ⟨d, _, raw, ok⟩ := Hydra.EST.bind_ok.mp ok
    obtain ⟨decoded, rfl⟩ := PostgresCursor.ofExcept_ok.mp raw
    split at ok
    case isFalse => contradiction
    rename_i same
    obtain ⟨_ | child, _, delivered, ok⟩ := Hydra.EST.bind_ok.mp ok
    · cases ok
    dsimp only at ok
    obtain ⟨_ | address, _, inventory, ok⟩ := Hydra.EST.bind_ok.mp ok
    · contradiction
    dsimp only at ok
    split at ok
    case isFalse => contradiction
    rename_i exactKey
    rw [← exactKey] at delivered
    obtain ⟨_, _, read, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases ok
    obtain ⟨rule, fleet, config⟩ := preserved verified
    obtain ⟨jobset, request⟩ := exactTrigger found
    obtain ⟨old, _, _, logical, _⟩ := Selection.decoded decoded
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      verified, rule, fleet, config, found, jobset, request, proposed, seen, h, pinned.1,
      pinned.2.1, enrolled, ticket, decoded, old, same.1, same.2, rfl, delivered,
      inventory, rfl, logical, ManagedObservation.observedGroup read⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation
