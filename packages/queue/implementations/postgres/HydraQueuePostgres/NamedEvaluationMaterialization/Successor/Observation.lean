module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Observe the physical producer of a scheduled report without changing
the trigger or logical realization identity. Neither journal is contacted. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation

open Hydra.Evaluator Hydra.Completion DurableQueue Checkpoint ScheduledObservation
open RealizationHandoff (SelectedIntent)
open NamedRealizationConsumer.Postgres

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Token" => ST.Internal.Void IO.RealWorld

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

private def initial (r : Reader) (trigger : Scheduled.Trigger) : IO Result := do
  let some (g, child) ← ScheduledObservation.inspect r trigger | return none
  let work ← IO.ofExcept g.work
  return some (⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩, child)

private def ticket (r : Reader) (g : Grant) : IO (Option ByteArray) := do
  let key := g.call.key
  let answer ← r.tx s!"SELECT coalesce((SELECT encode(ticket,'hex')
    FROM hydra_resource_reserved.successor_selection
    WHERE request_id = {key.request} AND generation = {key.generation}), 'pending')" true
  if answer == "pending" then return none
  let some bytes := Sql.decodeBlob answer | throw (IO.userError "invalid successor ticket")
  return some bytes

-- Recheck exact bytes and the frozen prefix at the delivery receipt.
-- The writer's enrollment locks are not available on the read-only connection.
private def deliveredUsing (tx : Sql.Postgres.Transaction) (link : ManagedWarm.Transfer grouped)
    (d : Selection.Decoded) (bytes : ByteArray) :
    IO (Option UInt64) := do
  let guard ← IO.ofExcept (Selection.bound link d.intent d.receipt)
  let key := d.receipt.original.call.key
  let answer ← tx s!"SELECT coalesce((SELECT child::text
    FROM hydra_resource_reserved.successor_delivery
    WHERE request_id = {key.request} AND generation = {key.generation}), 'pending')
    FROM hydra_resource_reserved.successor_selection
    WHERE request_id = {key.request} AND generation = {key.generation}
      AND ticket = decode('{Sql.encodeBlob bytes}', 'hex') AND {guard}" true
  if answer == "pending" then return none
  let some id := answer.toNat? | throw (IO.userError "missing or changed successor ticket")
  unless toString id.toUInt64 == answer do throw (IO.userError "invalid delivered child")
  return some id.toUInt64

private def delivered (r : Reader) (d : Selection.Decoded) (bytes : ByteArray) :=
  deliveredUsing r.tx r.link d bytes

private def fromTicket (r : Reader) (trigger : Scheduled.Trigger) (g : Grant)
    (winner : Call) : IO Result := do
  r.verifyPolicy
  let some bytes ← ticket r g | return none
  let d ← IO.ofExcept (Selection.decode r.link r.render trigger g bytes)
  unless d.receipt.successor = winner do throw (IO.userError "changed successor winner")
  let producer : Producer := ⟨d.target.val, winner.operation, 1, d.suffix.attempt, d.suffix.source⟩
  let some child ← delivered r d bytes | return some (producer, none)
  let some key ← Selection.inventory r.link d | throw (IO.userError "missing delivered child")
  unless key.request = child do throw (IO.userError "different delivered child")
  let item := d.selection.registered
  let offer ← Early.validateOffer r.destination.config r.rule item
  let call := ManagedWarm.proposal key offer
  let _ ← ManagedObservation.progress r.results item call
  return some (producer, some (item, call))

/-- Read the original schedule or its single accepted replacement. Only
assignment one may use a replacement ticket. An accepted but undelivered
selection cannot authorize a child read. No active dispatch, settlement or
fresh report is inferred from these historical reads. -/
public def inspect (r : Reader) (trigger : Scheduled.Trigger) :
    IO (Option (Producer × Option (SelectedIntent × Call))) := do
  let (call, original) ← Scheduled.proposalAt r.link trigger r.authority r.claimant
  let e := r.link.evaluator
  let c := e.config
  let view ← ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits call
  let some winner := view.winner | return none
  if winner.row.assignment = 0 then return ← initial r trigger
  let saved ← PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call
  unless winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧
      saved = some original do throw (IO.userError "unexpected scheduled replacement")
  fromTicket r trigger ⟨call, 0, r.authority.val⟩ winner.row.call

/-- Evidence for the replacement branch, from the frozen selection through
the same destination key's checked enrollment. -/
public def Delivered (r : Reader) (trigger : Scheduled.Trigger) (g : Grant) (winner : Call)
    (p : Producer) (item : SelectedIntent) (call : Call) (s t : Token) : Prop :=
  ∃ a bytes b d c e offer f view,
    r.verifyPolicy s = .ok () a ∧ ticket r g a = .ok (some bytes) b ∧
    Selection.decode r.link r.render trigger g bytes = .ok d ∧
    d.receipt.original = g ∧ d.receipt.successor = winner ∧
    p = ⟨d.target.val, winner.operation, 1, d.suffix.attempt, d.suffix.source⟩ ∧
    delivered r d bytes b = .ok (some call.key.request) c ∧
    Selection.inventory r.link d c = .ok (some call.key) e ∧
    item = d.selection.registered ∧ item.origin.attempt = trigger.run.attempt ∧
    Early.validateOffer r.destination.config r.rule item e = .ok offer f ∧
    call = ManagedWarm.proposal call.key offer ∧
    ManagedObservation.Confirmed r.results item call f view t

private theorem fromTicket_checked {r trigger g winner p item call s t}
    (ok : fromTicket r trigger g winner s = .ok (some (p, some (item, call))) t) :
    Delivered r trigger g winner p item call s t := by
  unfold fromTicket at ok
  obtain ⟨_, _, policy, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_ | bytes, _, read, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  obtain ⟨d, _, raw, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨decoded, rfl⟩ := PostgresCursor.ofExcept_ok.mp raw
  split at ok
  case isFalse => contradiction
  rename_i same
  obtain ⟨_ | child, _, completed, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  obtain ⟨_ | key, _, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  · contradiction
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i address
  rw [← address] at completed
  obtain ⟨_, _, checked, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, progress, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases ok
  obtain ⟨original, _, _, logical, _⟩ := Selection.decoded decoded
  exact ⟨_, _, _, _, _, _, _, _, _, policy, read, decoded, original, same, rfl,
    completed, found, rfl, logical, checked, rfl, ManagedObservation.observed progress⟩

/-- The ordinary observer still needs its original comparison. A replacement
needs the original enrollment, the precise next winner and a delivered ticket. -/
public def Associated (r : Reader) (trigger : Scheduled.Trigger) (p : Producer)
    (item : SelectedIntent) (call : Call) (s t : Token) : Prop :=
  let e := r.link.evaluator
  let c := e.config
  ∃ pending original u view v winner,
    Scheduled.proposalAt r.link trigger r.authority r.claimant s = .ok (pending, original) u ∧
    ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits pending .ordinary u = .ok view v ∧
    view.winner = some winner ∧
    ((winner.row.assignment = 0 ∧ ∃ grant work,
        ScheduledObservation.Associated r trigger grant item call v t ∧
        grant.work = .ok work ∧
        p = ⟨grant.authority, grant.call.operation, grant.assignment, work.attempt, work.source⟩) ∨
      (winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧
        ∃ w, PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary pending v =
          .ok (some original) w ∧
          Delivered r trigger ⟨pending, 0, r.authority.val⟩ winner.row.call p item call w t))

/-- A displayed or issued child comes from one of the two checked histories. -/
public theorem inspected {r trigger p item call s t}
    (ok : inspect r trigger s = .ok (some (p, some (item, call))) t) :
    Associated r trigger p item call s t := by
  unfold inspect at ok
  obtain ⟨⟨_, _⟩, _, proposed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨view, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases h : view.winner with
  | none => rw [h] at ok; cases ok
  | some winner =>
    refine ⟨_, _, _, _, _, _, proposed, seen, h, ?_⟩
    rw [h] at ok
    dsimp only at ok
    split at ok
    case isTrue =>
      rename_i first
      unfold initial at ok
      obtain ⟨_ | ⟨grant, child⟩, _, observed, ok⟩ := Hydra.EST.bind_ok.mp ok
      · cases ok
      dsimp only at ok
      obtain ⟨work, _, raw, ok⟩ := Hydra.EST.bind_ok.mp ok
      obtain ⟨decoded, rfl⟩ := PostgresCursor.ofExcept_ok.mp raw
      cases ok
      exact .inl ⟨first, _, _, ScheduledObservation.inspected observed, decoded, rfl⟩
    obtain ⟨_, _, recovered, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    case isFalse => contradiction
    rename_i valid
    rw [valid.2.2] at recovered
    exact .inr ⟨valid.1, valid.2.1, _, recovered, fromTicket_checked ok⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation
