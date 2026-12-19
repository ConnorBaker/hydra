module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ScheduledObservation
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Selection

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation

open Hydra.Evaluator Hydra.Completion DurableQueue Checkpoint ScheduledObservation

open RealizationHandoff (SelectedIntent)

open NamedRealizationConsumer.Postgres

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

local notation "Token" => ST.Internal.Void IO.RealWorld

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
  apply Triple.of_ok ok
  unfold fromTicket
  vcgen
  all_goals try (exfalso; grind)
  subst_vars
  obtain ⟨rfl, hchild⟩ := Prod.mk.inj (Option.some.inj (by assumption : some _ = some _))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hchild)
  obtain ⟨original, _, _, logical, _⟩ := Selection.decoded (by assumption)
  refine ⟨_, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, original,
    rfl, rfl,
    by dsimp only [call, ManagedWarm.proposal]; assumption,
    by dsimp only [call, ManagedWarm.proposal]; assumption,
    rfl, logical, by assumption, rfl,
    ManagedObservation.observed (by assumption)⟩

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
  apply Triple.of_ok ok
  unfold inspect initial
  vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (by assumption : some _ = some _))
    refine ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption,
      .inl ⟨by assumption, _, _, ScheduledObservation.inspected (by assumption), by assumption,
        rfl⟩⟩
  · refine ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption,
      .inr ⟨by grind, by grind, _, ?_, fromTicket_checked (by assumption)⟩⟩
    grind

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation
