module

public import HydraAuthority.AuthorityPromotion
public import HydraIngestion.EvaluationFailover

namespace Hydra.AuthorityPromotion

section Evaluation

open Hydra.Evaluation
open Hydra.Evaluator.ReportDelivery (Event)
open Hydra.Evaluator.ReportStream (EndMarker)

variable {Invocation Id Key Provenance Name Job Diagnostic Terminal : Type*}
  [DecidableEq Invocation] [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]

/-- An authoritative read retains the accepted evaluation report at its exact
position and observes the same named result after any covered history. -/
public theorem evaluation_report_survives
    {before after : State (Invocation × Event Name Job Diagnostic Terminal)}
    (history : Relation.ReflTransGen State.Step before after)
    {epoch : Nat} {snapshot : List (Invocation × Event Name Job Diagnostic Terminal)}
    (served : after.CanServe epoch snapshot) (invocation : Invocation)
    (checkpoint : Hydra.Evaluator.ReportDelivery.State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) (position : Nat) (name : Name)
    (answer : Except Diagnostic Job)
    (accepted : (Journal.replay invocation checkpoint before.protectedLog).reports.positions[position]? =
      some (name, answer)) :
    let recovered := Journal.replay invocation checkpoint snapshot
    recovered.reports.positions[position]? = some (name, answer) ∧
      (recovered.project source).discovery.lookup name = answer.recOn Outcome.error Outcome.present ∧
      recovered.deliver (.report position name answer) = recovered ∧
      recovered.actions (.report position name answer) = [] :=
  Journal.Failover.acknowledged_report_survives invocation checkpoint List.prefix_rfl
    List.prefix_rfl (State.served_prefix_of_steps history served) source position name answer accepted

/-- Once protection covers a retained terminal marker and its full report
range, a later authoritative read reconstructs the same evaluation inbox. -/
public theorem evaluation_seal_survives
    {before after : State (Invocation × Event Name Job Diagnostic Terminal)}
    (history : Relation.ReflTransGen State.Step before after)
    {epoch : Nat} {snapshot : List (Invocation × Event Name Job Diagnostic Terminal)}
    (served : after.CanServe epoch snapshot) (invocation : Invocation)
    (checkpoint : Hydra.Evaluator.ReportDelivery.State Name Job Diagnostic Terminal)
    (marker : EndMarker Name Terminal)
    (retained : (Journal.replay invocation checkpoint before.protectedLog).marker = some marker)
    (complete : (Journal.replay invocation checkpoint before.protectedLog).reports.Complete
      marker.reportCount) :
    Journal.replay invocation checkpoint snapshot = Journal.replay invocation checkpoint before.protectedLog :=
  Journal.Failover.acknowledged_seal_survives invocation checkpoint List.prefix_rfl
    List.prefix_rfl (State.served_prefix_of_steps history served) marker retained complete

end Evaluation

end Hydra.AuthorityPromotion
