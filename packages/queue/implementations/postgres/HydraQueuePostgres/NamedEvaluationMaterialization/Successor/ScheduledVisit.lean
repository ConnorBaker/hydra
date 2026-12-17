module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! An operator supplies a finite set of retained successor identities.
Each point visit reads the original trigger and its present winner. It
cannot advance the ordinary held or trigger cursor. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork
open ManagedWarm (Transfer)

local notation "Token" => ST.Internal.Void IO.RealWorld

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
  unfold Registered checkedTrigger at ok
  cases grouped
  all_goals
    first
    | simp only [Reconcile.checkedTrigger] at ok
      obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
      obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
    | simp only [Reconcile.groupTrigger] at ok
      obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
      unfold Reconcile.triggerAt at ok
      split at ok
      case isFalse => contradiction
    obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
    obtain ⟨_ | run, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
    · contradiction
    dsimp only at ok
    cases h : String.fromUTF8? run.binding with
    | none => rw [h] at ok; cases ok
    | some text =>
      rw [h] at ok
      obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
      split at ok
      case h_2 => contradiction
      split at ok
      case isFalse => contradiction
      cases ok
      exact ⟨rfl, rfl⟩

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
  unfold visitScheduled at ok
  obtain ⟨trigger, a, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨call, prior⟩, b, proposed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨view, d, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases current : view.winner with
  | none => rw [current] at ok; cases ok
  | some winner =>
    rw [current] at ok
    dsimp only at ok
    split at ok
    case isFalse => cases ok
    rename_i valid
    exact ⟨trigger, call, prior, a, b, view, d, winner, found, proposed, seen, current, valid, ok⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
