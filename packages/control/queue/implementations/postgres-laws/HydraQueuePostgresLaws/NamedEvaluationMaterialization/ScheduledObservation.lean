module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraCompletionPostgres.ResourceReserved
public import HydraRegistryPostgres.RealizationRegistration
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation

open Hydra.Completion Hydra.Evaluator DurableQueue Checkpoint Hydra.WP Std.WP

open RealizationHandoff (SelectedIntent)

open NamedRealizationConsumer.Postgres

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

local notation "Token" => World

section
set_option experimental.vcgen true

/-- The exact registered proposal, winning comparison and independently
retained enrollment on the evaluator history. -/
public def Granted (r : Reader) (trigger : Scheduled.Trigger) (g : Grant) (s t : Token) : Prop :=
  let e := r.evaluator.bound
  let c := e.config
  g.authority = r.authority.val ∧ g.assignment = 0 ∧
    ∃ original u view v,
      Scheduled.proposalAt r.link trigger r.authority r.claimant s = .ok (g.call, original) u ∧
      ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits g.call .ordinary u = .ok view v ∧
      view.receipt = some (.recorded (.granted 0)) ∧ view.winner.map (·.row.call) = some g.call ∧
      PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary g.call v =
        .ok (some original) t

/-- A positive evaluation observation contains the first producer assignment. -/
public theorem granted {r trigger s g t} (ok : evaluation r trigger s = .ok (some g) t) :
    Granted r trigger g s t := by
  unfold evaluation at ok
  apply Triple.of_ReaderT_ok ok
  unfold evaluationM
  vcgen
  all_goals try (exfalso; grind)
  subst_vars
  rename_i hsome
  have hg := Option.some.inj hsome
  have hauth : g.authority = r.authority.val := congrArg Grant.authority hg.symm
  have hassign : g.assignment = 0 := congrArg Grant.assignment hg.symm
  have hcall := congrArg Grant.call hg.symm
  refine ⟨hauth, hassign, ?_⟩
  rw [hcall]
  exact ⟨_, _, _, _, by assumption, by assumption, by grind, by grind, by grind⟩

/-- Ordered reads and classification underlying one displayed selection.
The last retained report determines the entire intent, including parent metadata,
and the destination confirms this exact call and selection by key. -/
public def Associated (r : Reader) (trigger : Scheduled.Trigger) (g : Grant)
    (item : SelectedIntent) (call : Call) (s t : Token) : Prop :=
  ∃ u v rows w snapshot x work page offer y view,
    Granted r trigger g s u ∧ r.link.target.binding.verify u = .ok () v ∧
    r.children trigger v = .ok rows w ∧ rows.toList = [(item, call.key)] ∧
    r.checkpoint g w = .ok snapshot x ∧ g.work = .ok work ∧
    ManagedWarm.lastPage work snapshot = .ok page ∧
    ManagedWarm.classify r.link r.render g page = .ok item ∧
    Early.validateOffer r.destination.config r.rule item x = .ok offer y ∧
    call = ManagedWarm.proposal call.key offer ∧
    ManagedObservation.Confirmed r.results item call y view t

/-- A successful inspection with a child uses one exact registered
comparison on each history and never substitutes another report. -/
public theorem inspected {r trigger s g item call t}
    (ok : inspect r trigger s = .ok (some (g, some (item, call))) t) :
    Associated r trigger g item call s t := by
  unfold inspect at ok
  apply Triple.of_ReaderT_ok ok
  unfold inspectM childM
  vcgen
  all_goals try (exfalso; grind)
  rename_i hopt _
  obtain ⟨hgeq, hpair⟩ := Prod.mk.inj (Option.some.inj hopt)
  obtain ⟨hiteq, hceq⟩ := Prod.mk.inj (Option.some.inj hpair)
  subst hgeq hiteq hceq
  subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, granted (by assumption),
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, rfl, ManagedObservation.observed (by assumption)⟩

end

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation
