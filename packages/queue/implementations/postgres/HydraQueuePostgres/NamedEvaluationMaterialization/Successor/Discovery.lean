module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraCompletionApi.AuthorizedCompletion
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Rediscover the immutable transfer using the original trigger stream.
No operator request file or evaluator endpoint participates in this read.
The recovered attempt is a historical identity, never a dispatch permit. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork
open ManagedWarm (Transfer)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The recorded transfer and a later observation of its own comparison. -/
public structure Discovery where
  /-- Original registration and operator-authorized replacement identities. -/
  intent : Intent
  /-- Exact assignment-zero call, retained reports and replacement call. -/
  receipt : Receipt
  /-- Producer decoded from the recorded conditional grant. -/
  producer : Descriptor
  /-- Current authority and physical charge at the decision read. -/
  decision : ResourceReservedPostgres.Decision.View

/-- Reconstruct an explicit visit request without retaining the submitter's file. -/
public def Discovery.request (d : Discovery) : Request :=
  let call := d.receipt.original.call
  ⟨d.intent.trigger.token, call.key.request, call.key.generation, call.operation,
    d.intent.frontier, d.intent.attempt, d.intent.operation, d.intent.token⟩

/-- A live observation still requires all dispatch and registration checks at use. -/
public def Discovery.active (d : Discovery) : Bool :=
  d.decision.entry == .pending (some 1) && d.decision.charged == some true

-- Anchor the query even before the first grant. An assignment-one grant
-- without a transfer, or a transfer with a missing dependency, is an error.
private def hint (l : Transfer grouped) (call : GrantCall) : IO (Option (Nat × UInt64 × String)) := do
  let response ← l.tx s!"SELECT CASE
      WHEN s.request_id IS NULL AND g.request_id IS NULL
        AND (r.winning_operation IS NULL OR r.winning_operation = {call.operation}) THEN 'ordinary'
      WHEN s.predecessor = {call.operation} AND s.successor = g.operation AND c.frontier BETWEEN 1 AND 256
        THEN concat(c.frontier, ':', s.successor, ':', encode(g.descriptor, 'hex'))
      ELSE 'incomplete' END
    FROM (VALUES ({call.key.request}::numeric, {call.key.generation}::numeric)) AS k(request_id,generation)
    LEFT JOIN hydra_resource_reserved.report_successors s USING (request_id,generation)
    LEFT JOIN hydra_resource_reserved.recoverable_requests r USING (request_id,generation)
    LEFT JOIN hydra_resource_reserved.recoverable_grants g
      ON (g.request_id,g.generation,g.assignment) = (k.request_id,k.generation,1)
    LEFT JOIN hydra_resource_reserved.report_cursor c
      ON (c.request_id,c.generation,c.operation) = (k.request_id,k.generation,s.predecessor)" true
  if response == "ordinary" then return none
  let [size, op, encoded] := response.splitOn ":" | throw (IO.userError "incomplete managed successor history")
  let some frontier := size.toNat? | throw (IO.userError "invalid successor frontier")
  let some text := Hydra.Sql.decodeBlob encoded >>= String.fromUTF8?
    | throw (IO.userError "invalid successor descriptor")
  return some (frontier, ← Hydra.Sql.decodeUInt64 op, text)

/-- Look up this registered parent only. Recompute the exact proposal and
transfer bytes from the protected histories. A child may already exist,
so this read can also identify an interrupted delivery after cancellation. -/
public def discover (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original target : JournalAuthority.Id) (token : ByteArray) : IO (Option Discovery) := do
  let trigger ← checkedTrigger l scope token placement
  let (call, _) ← Scheduled.proposalAt l trigger original placement.claimant
  let some (frontier, operation, descriptor) ← hint l call | return none
  let work ← IO.ofExcept (NamedCapacity.interpret descriptor)
  let i : Intent := ⟨trigger, original, frontier, work.attempt.number, operation, work.operation⟩
  let g ← Reconcile.originalGrant l trigger original placement.claimant
  let (producer, next) ← IO.ofExcept (candidate i g target)
  unless g.call = call ∧ producer = work ∧ next.request.descriptor = descriptor do
    throw (IO.userError "crossed successor grant")
  let receipt := Receipt.mk g (← frozenPage l i g) next
  unless ← recorded l i receipt do throw (IO.userError "missing successor transfer")
  let c := l.evaluator.config
  let view ← ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits next
  unless view.receipt = some (.recorded (.granted 1)) do
    throw (IO.userError "unconfirmed successor comparison")
  return some ⟨i, receipt, producer, view⟩

/-- Point discovery certifies the original registered parent, immutable
transfer and comparison. The retained page carries its own producer and
the observed replacement is the one from the stored grant descriptor. -/
public def Identified (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original target : JournalAuthority.Id) (token : ByteArray) (d : Discovery) (s t : Token) : Prop :=
  let i := d.intent
  let r := d.receipt
  let c := l.evaluator.config
  ∃ a b h u v w registered,
    Registered l scope placement d.request i.trigger s a ∧ i.trigger.scope = scope ∧
    i.trigger.token = token ∧ i.original = original ∧
    Scheduled.proposalAt l i.trigger original placement.claimant a = .ok (r.original.call, registered) b ∧
    hint l r.original.call b = .ok (some (i.frontier, i.operation, r.successor.request.descriptor)) h ∧
    NamedCapacity.interpret r.successor.request.descriptor = .ok d.producer ∧
    i.attempt = d.producer.attempt.number ∧ i.token = d.producer.operation ∧
    Reconcile.originalGrant l i.trigger original placement.claimant h = .ok r.original u ∧
    candidate i r.original target = .ok (d.producer, r.successor) ∧
    frozenPage l i r.original u = .ok r.retained v ∧ recorded l i r v = .ok true w ∧
    ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits r.successor .ordinary w =
      .ok d.decision t ∧ d.decision.receipt = some (.recorded (.granted 1))

/-- Every successful discovery of a transfer witnesses the ordered reads.
A hint alone cannot supply a new intent. -/
public theorem identified {l : Transfer grouped} {scope placement original target token d s t}
    (ok : discover l scope placement original target token s = .ok (some d) t) :
    Identified l scope placement original target token d s t := by
  unfold discover at ok
  obtain ⟨trigger, a, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨call, prior⟩, b, proposed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_ | ⟨frontier, op, descriptor⟩, h, raw, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  obtain ⟨work, _, parsed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨decoded, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp parsed
  obtain ⟨g, u, grant, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨producer, next⟩, _, built, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨formed, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp built
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i same
  obtain ⟨first, second, third⟩ := same
  rw [← first] at proposed raw
  rw [← third] at decoded raw
  obtain ⟨page, v, retained, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨confirmed, w, evidence, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases confirmed
  · contradiction
  obtain ⟨view, _, read, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  rename_i receipt
  cases ok
  let r : Request := ⟨token, g.call.key.request, g.call.key.generation, g.call.operation,
    frontier, work.attempt.number, op, work.operation⟩
  obtain ⟨scopeEq, tokenEq⟩ := Registered.exact (show Registered l scope placement r trigger s a from found)
  change trigger.token = token at tokenEq
  rw [← tokenEq] at found ⊢
  rw [second] at formed ⊢
  exact ⟨a, b, h, u, v, w, prior, found, scopeEq, rfl, rfl, proposed, raw, decoded, rfl, rfl,
    grant, formed, retained, evidence, read, receipt⟩

/-- The reconstructed visit request names the original registered key.
Rebinding that request to the same registration recovers the precise
intent, including the producer token allocated before the interruption. -/
public theorem requested {l : Transfer grouped} {scope placement original target token d s t}
    (ok : discover l scope placement original target token s = .ok (some d) t) :
    d.request.trigger = token ∧
    d.request.request = d.intent.trigger.run.attempt.invocation ∧
    d.request.generation = d.intent.trigger.run.attempt.number ∧
    d.request.intent d.intent.trigger original = d.intent ∧
    d.request.nextAttempt = d.producer.attempt.number ∧ d.request.nextToken = d.producer.operation := by
  obtain ⟨_, _, _, _, _, _, _, _, _, same, prior, proposed, _, _, attempt, operation, _⟩ := identified ok
  obtain ⟨_, _, _, _, _, _, key, _⟩ := Scheduled.proposedAt proposed
  refine ⟨same, ?_, ?_, ?_, attempt, operation⟩
  · simp only [Discovery.request, key]
  · simp only [Discovery.request, key]
  · rw [← prior]
    rfl

/-- An active discovery observed the exact pending, held assignment one.
This observation cannot exclude later cancellation or replacement. -/
public theorem active_winner {l : Transfer grouped} {scope placement original target token d s t}
    (ok : discover l scope placement original target token s = .ok (some d) t)
    (active : d.active) :
    d.decision.entry = .pending (some 1) ∧
    ∃ winner, d.decision.winner = some winner ∧ winner.row.call = d.receipt.successor ∧
      winner.row.assignment = 1 ∧ winner.held = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, read, receipt⟩ := identified ok
  obtain ⟨winner, seen, assignment, comparison⟩ :=
    ResourceReservedPostgres.Decision.granted (ResourceReservedPostgres.Decision.read_consistent read) receipt
  simp only [Discovery.active, Bool.and_eq_true, beq_iff_eq] at active
  rw [active.1] at assignment
  change some 1 = some winner.row.assignment at assignment
  have one := Option.some.inj assignment
  rcases comparison with ⟨same, _, charge⟩ | ⟨_, later, _⟩
  · exact ⟨active.1, winner, seen, same, one.symm, Option.some.inj (charge.symm.trans active.2)⟩
  · exact False.elim ((Nat.ne_of_lt later) one)

/-- Resume one authorized group transfer from its original registration alone.
Absence returns none. A historical but inactive transfer cannot authorize Start. -/
public def resumeGroup (l : ManagedWarm.GroupLink) (scope : String)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray) : IO (Option Visit) := do
  let some d ← discover l scope placement original id token | return none
  unless d.active do return some .skipped
  return some (← visitScheduled l scope placement original route d.request)

/-- Only a discovered active assignment and a fresh scheduled visit can
confirm a replacement prefix for the exact group. -/
public theorem resumed_group {l : ManagedWarm.GroupLink} {scope placement original}
    {id : JournalAuthority.Id} {route : Protected ε id} {token result} {s t : Token}
    (ok : resumeGroup l scope placement original route token s = .ok (some (.matched result)) t) :
    ∃ d a, Identified l scope placement original id token d s a ∧ d.active ∧
      visitScheduled l scope placement original route d.request a = .ok (.matched result) t := by
  unfold resumeGroup at ok
  obtain ⟨_ | d, a, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i active
  obtain ⟨_, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases ok
  exact ⟨d, a, identified found, active, seen⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
