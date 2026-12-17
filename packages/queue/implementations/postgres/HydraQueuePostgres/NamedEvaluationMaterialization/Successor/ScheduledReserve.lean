module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Explicit operation on one operator-authorized scheduled reservation.
An exact retry can return history after cancellation. Dispatch is a
separate visit, even when the original producer is unavailable. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork
open ManagedWarm (Link)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Compare the submitted invocation and placement before entering the
reservation writer. Require the returned historical receipt to cite the
same original call. -/
public def reserveScheduled (l : Link) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original : JournalAuthority.Id) {id : JournalAuthority.Id} (route : Protected ε id)
    (r : Request) : IO Receipt := do
  let trigger ← Reconcile.checkedTrigger l scope r.trigger placement
  let (call, _) ← Scheduled.proposalAt l trigger original route.claimant
  unless call.key.request = r.request ∧ call.key.generation = r.generation ∧
      call.operation = r.operation do throw (IO.userError "changed scheduled reservation")
  let receipt ← reserve l (r.intent trigger original) route
  unless receipt.original.call = call do throw (IO.userError "changed predecessor receipt")
  return receipt

/-- The returned assignment-one receipt is qualified for the requested
trigger, original key and operation. The replacement carries the submitted
operation. The observations include the exact reservation call, so the
replacement and retained-prefix theorems apply even to a historical retry. -/
public theorem scheduled_reserved {l : Link} {scope placement original} {id : JournalAuthority.Id}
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
  unfold reserveScheduled at ok
  obtain ⟨trigger, a, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨call, prior⟩, b, proposed, ok⟩ := Hydra.EST.bind_ok.mp ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i pins
  obtain ⟨receipt, _, issued, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  rename_i same
  cases ok
  subst call
  have exactTrigger := Registered.exact (show Registered l scope placement r trigger s a from found)
  obtain ⟨_, _, _, _, _, _, _, _, _, key, operation, _⟩ := replacement issued
  exact ⟨trigger, prior, a, b, found, exactTrigger.1, exactTrigger.2, proposed,
    pins.1, pins.2.1, pins.2.2, key, operation, issued, reserved issued⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
