module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.AutoRoute
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.AutoRoute
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Discovery
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.ScheduledReserve

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.AutoRoute

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork

open ManagedWarm (Transfer)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Every newly reserved automatic successor passes through `reserveScheduled`
and therefore establishes full `Successor.Qualified` provenance for the exact
original trigger, retained prefix frontier, and assignment-1 grant. -/
public theorem reserved_qualified {l : Transfer grouped} {scope placement original}
    {id : JournalAuthority.Id} {route : Protected ε id} {token receipt} {s t : Token}
    (ok : reserveInFlight l scope placement original route token s = .ok (.reserved receipt) t) :
    ∃ req u trigger prior a b,
      req.trigger = token ∧
      reserveScheduled l scope placement original route req u = .ok receipt t ∧
      Registered l scope placement req trigger u a ∧
      trigger.scope = scope ∧ trigger.token = token ∧
      Scheduled.proposalAt l trigger original route.claimant a = .ok (receipt.original.call, prior) b ∧
      receipt.successor.key = receipt.original.call.key ∧
      receipt.successor.operation = req.nextOperation ∧
      reserve l (req.intent trigger original) route b = .ok receipt t ∧
      Qualified l (req.intent trigger original) route receipt b t := by
  apply Triple.of_ok ok
  unfold reserveInFlight
  vcgen
  all_goals try (exfalso; grind)
  subst_vars
  obtain rfl := Outcome.reserved.inj (by assumption : Outcome.reserved _ = Outcome.reserved _)
  obtain ⟨trigger, prior, a, b, hreg, hscope, htok, hprop, _, _, _, hkey, hop, hrv, hqual⟩ :=
    scheduled_reserved (by assumption)
  refine ⟨_, _, trigger, prior, a, b, rfl, by assumption, hreg, hscope, htok, hprop, hkey, hop, hrv, hqual⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.AutoRoute
