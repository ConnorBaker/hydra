module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group

/-! An operator supplies a finite set of retained successor identities.
Each point visit reads the original trigger and its present winner. It
cannot advance the ordinary held or trigger cursor. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork

open ManagedWarm (Transfer)

/-- Operator pins for one already reserved producer. -/
public structure Request where
  /-- Original trigger token within the configured jobset. -/
  trigger : ByteArray
  /-- Registered invocation number. -/
  request : UInt64
  /-- Generation of the original reservation. -/
  generation : UInt64
  /-- Comparison operation of the original placement. -/
  operation : UInt64
  /-- Exclusive end of the retained predecessor prefix. -/
  frontier : Nat
  /-- Recorded attempt on the replacement journal. -/
  nextAttempt : UInt64
  /-- Recorded replacement grant operation. -/
  nextOperation : UInt64
  /-- Recorded producer token of the replacement. -/
  nextToken : ByteArray

/-- Bind the independently supplied successor identity to a point read of
the original trigger, keeping the original attribution. -/
public def Request.intent (r : Request) (trigger : Scheduled.Trigger) (original : JournalAuthority.Id) :
    Intent :=
  ⟨trigger, original, r.frontier, r.nextAttempt, r.nextOperation, r.nextToken⟩

/-- A held predecessor says nothing about a successor's present charge.
Only the winning grant can provide the row for this visit. -/
@[expose] public def Eligible (r : Request) (call : GrantCall) (view : ResourceReservedPostgres.Decision.View)
    (winner : ResourceReservedPostgres.Decision.Grant) : Prop :=
  call.key.request = r.request ∧ call.key.generation = r.generation ∧ call.operation = r.operation ∧
  view.receipt = some (.recorded (.granted 0)) ∧ view.entry = .pending (some 1) ∧
  winner.held = true ∧ winner.row.assignment = 1 ∧ winner.row.call.key = call.key ∧
  winner.row.call.operation = r.nextOperation

private instance (r : Request) (call : GrantCall) (view : ResourceReservedPostgres.Decision.View)
    (winner : ResourceReservedPostgres.Decision.Grant) : Decidable (Eligible r call view winner) := by
  unfold Eligible
  infer_instance

private def checkedTrigger (l : Transfer grouped) :=
  match grouped, l with
  | false, link => Reconcile.checkedTrigger link
  | true, link => Reconcile.groupTrigger link

/-- Recheck the original placement and exact operation before dispatch.
The point observation confers no permission by itself. The visitor still
checks the full transfer and dispatch, including the charged descriptor. -/
public def visitScheduled (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original : JournalAuthority.Id) {id : JournalAuthority.Id} (route : Protected ε id)
    (r : Request) : IO Visit := do
  let trigger ← checkedTrigger l scope r.trigger placement
  let (call, _) ← Scheduled.proposalAt l trigger original route.claimant
  let e := l.evaluator
  let c := e.config
  let view ← ResourceReservedPostgres.Decision.read
    (Early.ledger e.source e.writer c) c.pin c.pool c.limits call
  let some winner := view.winner | return .skipped
  unless Eligible r call view winner do return .skipped
  visit l (r.intent trigger original) route ⟨winner.row.call, winner.row.assignment⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
