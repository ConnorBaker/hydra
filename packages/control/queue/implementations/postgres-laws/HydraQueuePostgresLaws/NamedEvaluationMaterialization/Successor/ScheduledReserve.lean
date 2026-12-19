module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.ScheduledVisit

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork

open ManagedWarm (Transfer)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The returned assignment-one receipt is qualified for the requested
trigger, original key and operation. The replacement carries the submitted
operation. The observations include the exact reservation call, so the
replacement and retained-prefix theorems apply even to a historical retry. -/
public theorem scheduled_reserved {l : Transfer grouped} {scope placement original} {id : JournalAuthority.Id}
    {route : Protected ε id} {r result} {s t : Token}
    (ok : reserveScheduled l scope placement original route r s = .ok result t) :
    ∃ trigger prior a b,
      Registered l scope placement r trigger s a ∧ trigger.scope = scope ∧ trigger.token = r.trigger ∧
      Scheduled.proposalAt l trigger original route.claimant a = .ok (result.original.call, prior) b ∧
      result.original.call.key.request = r.request ∧ result.original.call.key.generation = r.generation ∧
      result.original.call.operation = r.operation ∧
      result.successor.key = result.original.call.key ∧ result.successor.operation = r.nextOperation ∧
      reserve l (r.intent trigger original) route b = .ok result t ∧
      Qualified l (r.intent trigger original) route result b t := by
  apply Triple.of_ok ok
  unfold reserveScheduled
  vcgen
  subst_vars
  have exactTrigger := Registered.exact (by assumption)
  obtain ⟨_, _, _, _, _, _, _, _, _, key, operation, _⟩ := replacement (by assumption)
  dsimp only [Request.intent] at operation
  refine ⟨_, _, _, _, by assumption, exactTrigger.1, exactTrigger.2, by assumption, ?_, ?_, ?_,
    ?_, ?_, by assumption, reserved (by assumption)⟩ <;> grind

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
