module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit

/-! Explicit operation on one operator-authorized scheduled reservation.
An exact retry can return history after cancellation. Dispatch is a
separate visit, even when the original producer is unavailable. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork

open ManagedWarm (Transfer)

/-- Compare the submitted invocation and placement before entering the
reservation writer. Require the returned historical receipt to cite the
same original call. -/
public def reserveScheduled (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original : JournalAuthority.Id) {id : JournalAuthority.Id} (route : Protected ε id)
    (r : Request) : IO Receipt := do
  let trigger ← checkedTrigger l scope r.trigger placement
  let (call, _) ← Scheduled.proposalAt l trigger original route.claimant
  unless call.key.request = r.request ∧ call.key.generation = r.generation ∧
      call.operation = r.operation do throw (IO.userError "changed scheduled reservation")
  let receipt ← reserve l (r.intent trigger original) route
  unless receipt.original.call = call do throw (IO.userError "changed predecessor receipt")
  return receipt

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
