module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Group
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Visit

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork

open ManagedWarm (Transfer)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Observe the installed policy, original registration and placement at
the operator's exact jobset and token. -/
public def Registered (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (r : Request) (trigger : Scheduled.Trigger) (s t : Token) : Prop :=
  checkedTrigger l scope r.trigger placement s = .ok trigger t

/-- The lookup uses the request token and scope, never a neighboring
invocation from the original roster. -/
public theorem Registered.exact {l : Transfer grouped} {scope placement r trigger s t}
    (ok : Registered l scope placement r trigger s t) :
    trigger.scope = scope ∧ trigger.token = r.trigger := by
  apply Triple.of_ok ok
  unfold checkedTrigger
  cases grouped <;>
    simp only [Reconcile.checkedTrigger, Reconcile.groupTrigger, Reconcile.triggerAt] <;>
    vcgen <;> grind

/-- A matched visit came from the exact original grant and its observed
pending, held winner. The visitor's last dispatch check is a later read. -/
public theorem scheduled_matched {l : Transfer grouped} {scope placement original} {id : JournalAuthority.Id}
    {route : Protected ε id} {r result} {s t : Token}
    (ok : visitScheduled l scope placement original route r s = .ok (.matched result) t) :
    let e := l.evaluator
    let c := e.config
    ∃ trigger call prior a b view d winner,
      Registered l scope placement r trigger s a ∧
      Scheduled.proposalAt l trigger original route.claimant a = .ok (call, prior) b ∧
      ResourceReservedPostgres.Decision.read (Early.ledger e.source e.writer c)
        c.pin c.pool c.limits call .ordinary b = .ok view d ∧
      view.winner = some winner ∧ Eligible r call view winner ∧
      visit l (r.intent trigger original) route ⟨winner.row.call, winner.row.assignment⟩ d =
        .ok (.matched result) t := by
  apply Triple.of_ok ok
  unfold visitScheduled
  vcgen
  all_goals try (exfalso; grind)
  exact ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
    by assumption, by grind⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
