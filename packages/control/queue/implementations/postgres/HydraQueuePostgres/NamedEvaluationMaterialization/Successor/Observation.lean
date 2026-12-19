module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm

/-! Observe the physical producer of a scheduled report without changing
the trigger or logical realization identity. Neither journal is contacted. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation

open Hydra.Evaluator Hydra.Completion DurableQueue Checkpoint ScheduledObservation

open RealizationHandoff (SelectedIntent)

open NamedRealizationConsumer.Postgres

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

private def initial (r : Reader) (trigger : Scheduled.Trigger) : IO Result :=
  OptionT.run do
    let (g, child) ← OptionT.mk (ScheduledObservation.inspect r trigger)
    let work ← OptionT.lift (IO.ofExcept g.work)
    return (⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩, child)

private def ticket (r : Reader) (g : Grant) : IO (Option ByteArray) := OptionT.run do
  let key := g.call.key
  let answer ← r.tx s!"SELECT coalesce((SELECT encode(ticket,'hex')
    FROM hydra_resource_reserved.successor_selection
    WHERE request_id = {key.request} AND generation = {key.generation}), 'pending')" true
  guard (answer != "pending")
  let some bytes := Sql.decodeBlob answer | OptionT.lift <| throw (IO.userError "invalid successor ticket")
  return bytes

-- Recheck exact bytes and the frozen prefix at the delivery receipt.
-- The writer's enrollment locks are not available on the read-only connection.

private def deliveredUsing (tx : Sql.Postgres.Transaction) (link : ManagedWarm.Transfer grouped)
    (d : Selection.Decoded) (bytes : ByteArray) :
    IO (Option UInt64) := OptionT.run do
  let guardSql ← OptionT.lift (IO.ofExcept (Selection.bound link d.intent d.receipt))
  let key := d.receipt.original.call.key
  let answer ← tx s!"SELECT coalesce((SELECT child::text
    FROM hydra_resource_reserved.successor_delivery
    WHERE request_id = {key.request} AND generation = {key.generation}), 'pending')
    FROM hydra_resource_reserved.successor_selection
    WHERE request_id = {key.request} AND generation = {key.generation}
      AND ticket = decode('{Sql.encodeBlob bytes}', 'hex') AND {guardSql}" true
  guard (answer != "pending")
  let some id := answer.toNat? | OptionT.lift <| throw (IO.userError "missing or changed successor ticket")
  unless toString id.toUInt64 == answer do OptionT.lift <| throw (IO.userError "invalid delivered child")
  return id.toUInt64

private def delivered (r : Reader) (d : Selection.Decoded) (bytes : ByteArray) :=
  deliveredUsing r.tx r.link d bytes

private def fromTicket (r : Reader) (trigger : Scheduled.Trigger) (g : Grant)
    (winner : Call) : IO Result :=
  OptionT.run do
    OptionT.lift r.verifyPolicy
    let bytes ← OptionT.mk (ticket r g)
    let d ← OptionT.lift (IO.ofExcept (Selection.decode r.link r.render trigger g bytes))
    unless d.receipt.successor = winner do
      OptionT.lift (throw (IO.userError "changed successor winner"))
    let producer : Producer := ⟨d.target.val, winner.operation, 1, d.suffix.attempt, d.suffix.source⟩
    match ← OptionT.lift (delivered r d bytes) with
    | none => return (producer, none)
    | some child =>
      let some key ← OptionT.lift (Selection.inventory r.link d)
        | OptionT.lift (throw (IO.userError "missing delivered child"))
      unless key.request = child do
        OptionT.lift (throw (IO.userError "different delivered child"))
      let item := d.selection.registered
      let offer ← OptionT.lift (Early.validateOffer r.destination.config r.rule item)
      let call := ManagedWarm.proposal key offer
      let _ ← OptionT.lift (ManagedObservation.progress r.results item call)
      return (producer, some (item, call))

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
      unless winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧
          saved = some original do
        OptionT.lift (throw (IO.userError "unexpected scheduled replacement"))
      OptionT.mk (fromTicket r trigger ⟨call, 0, r.authority.val⟩ winner.row.call)

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation
