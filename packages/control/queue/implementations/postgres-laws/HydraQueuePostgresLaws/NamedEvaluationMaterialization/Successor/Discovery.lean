module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraCompletionApi.AuthorizedCompletion
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.ScheduledVisit

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork

open ManagedWarm (Transfer)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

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
  apply Triple.of_OptionT_some ok
  vcgen
  all_goals simp only [OptionT.lift_some_iff, IO.ofExcept_ok_iff, EIO.throw_eq] at *
  all_goals try (exfalso; grind)
  obtain ⟨hwork, rfl⟩ := (by assumption : NamedCapacity.interpret _ = .ok _ ∧ _)
  obtain ⟨hcand, rfl⟩ := (by assumption : candidate _ _ _ = .ok _ ∧ _)
  subst_vars
  dsimp only [OptionT.mk, OptionT.run] at *
  obtain ⟨hcall, hprod, hdesc⟩ := (by assumption : _ ∧ _ ∧ _)
  clear ok
  obtain ⟨scopeEq, tokenEq⟩ :=
    Registered.exact (r := ⟨token, 0, 0, 0, 0, 0, 0, token⟩) (by assumption)
  refine ⟨_, _, _, _, _, _, _,
    (by unfold Registered; rw [Discovery.request, tokenEq]; dsimp only; with_reducible assumption),
    scopeEq, tokenEq, rfl,
    (by rw [hcall]; dsimp only; with_reducible assumption),
    (by rw [hcall, hdesc]; dsimp only; with_reducible assumption),
    (by rw [hdesc, hprod]; dsimp only; with_reducible assumption),
    (by rw [hprod]), (by rw [hprod]),
    (by dsimp only; with_reducible assumption),
    (by dsimp only; with_reducible assumption),
    (by dsimp only; with_reducible assumption),
    (by dsimp only; with_reducible assumption),
    (by dsimp only; with_reducible assumption),
    (by dsimp only; with_reducible assumption)⟩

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

/-- Only a discovered active assignment and a fresh scheduled visit can
confirm a replacement prefix for the exact group. -/
public theorem resumed_group {l : ManagedWarm.GroupLink} {scope placement original}
    {id : JournalAuthority.Id} {route : Protected ε id} {token result} {s t : Token}
    (ok : resumeGroup l scope placement original route token s = .ok (some (.matched result)) t) :
    ∃ d a, Identified l scope placement original id token d s a ∧ d.active ∧
      visitScheduled l scope placement original route d.request a = .ok (.matched result) t := by
  unfold resumeGroup at ok
  apply Triple.of_OptionT_some ok
  vcgen
  all_goals try simp only [OptionT.lift_some_iff] at *
  all_goals try (exfalso; grind)
  subst_vars
  dsimp only [OptionT.mk, OptionT.run] at *
  exact ⟨_, _, identified (by assumption), by assumption, by assumption⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
