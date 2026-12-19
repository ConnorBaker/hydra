module

public import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor
public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueuePostgres.NamedEvaluationConsumer.Retry
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork DurableQueue Hydra.WP Std.WP

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Config" => PostgresAdmission.Identity.Config

local notation "Token" => World

/-- The selected endpoint is bound to the original authority and sends the
exact successor and assignment on the original claimant's route. -/
public theorem selected {routes : Array (Endpoint ε)} {pin : LedgerLineage}
    {intent : JoinedRetry.Intent} {history : Provenance intent} {row : HeldRound.Grant (role routes) pin}
    {endpoint} (chosen : select routes history row = some endpoint) :
    row.call = history.successor ∧ row.assignment = intent.assignment.succ ∧
    ∃ id, ∃ route : Protected ε id,
      endpoint ∈ routes ∧ endpoint = .bound route ∧
      endpoint.authority = history.failure.failure.val.descriptor.authority ∧ endpoint.claimant = row.call.request.claimant := by
  unfold select at chosen
  have matched : (row.call == history.successor && row.assignment == intent.assignment.succ) = true := by
    cases h : (row.call == history.successor && row.assignment == intent.assignment.succ)
    · simp [h, guard, Alternative.failure] at chosen
    · rfl
  simp only [matched] at chosen
  dsimp [guard] at chosen
  split at chosen
  · rename_i candidate filtered
    cases candidate with
    | legacy => cases chosen
    | bound same =>
      simp only at chosen
      split at chosen
      · rename_i who
        cases chosen
        have inFilter : (.bound same : Endpoint ε) ∈ routes.filter (·.authority == history.failure.failure.val.descriptor.authority) := by
          apply Array.mem_toList_iff.mp
          rw [filtered]
          simp
        have ⟨member, authority⟩ := Array.mem_filter.mp inFilter
        exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp matched).1, eq_of_beq (Bool.and_eq_true_iff.mp matched).2,
          _, same, member, rfl, eq_of_beq authority, eq_of_beq who⟩
      · contradiction
  · contradiction

section
set_option experimental.vcgen true

/-- Without a historical pair the visitor cannot select a route, read
the dispatch or call a producer. -/
public theorem no_transfer {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent intent} {row : HeldRound.Grant (role routes) c.pin} {s t : Token}
    (history : recover source writer c intent s = .ok none t) :
    visit source writer c routes decode quiescent intent row s = .ok false t := by
  apply Triple.ok_of
  unfold visit
  vcgen <;> grind

/-- An exact historical pair survives release. A missing current dispatch
ends a visit at the live read, before it can enter the producer path. -/
public theorem not_current {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent intent} {row : HeldRound.Grant (role routes) c.pin}
    {s u v t : Token} {history endpoint store current}
    (retained : recover source writer c intent s = .ok (some history) u)
    (chosen : select routes history row = some endpoint)
    (opened : let roster := PostgresAdmission.Identity.scope source writer c
      let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v)
    (seen : store.authority.dispatch row.call.key v = .ok current t)
    (stale : current ≠ some (dispatch row)) :
    visit source writer c routes decode quiescent intent row s = .ok false t := by
  apply Triple.ok_of
  unfold visit transaction
  vcgen <;> simp only [beq_iff_eq] at * <;> grind

/-- A completed visit passed the exact retained successor and current
dispatch to the common consumer under the inherited abstention rule. -/
public theorem visited {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent intent} {row : HeldRound.Grant (role routes) c.pin} {s t : Token}
    (ok : visit source writer c routes decode quiescent intent row s = .ok true t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ history endpoint store u v w,
      recover source writer c intent s = .ok (some history) u ∧
      select routes history row = some endpoint ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v ∧
      store.authority.dispatch row.call.key v = .ok (some (dispatch row)) w ∧
      advanceWithPolicy decode store endpoint row.call row.assignment quiescent false
        (some fun _ => pure .abstain) w = .ok () t := by
  apply Triple.of_ok ok
  unfold visit transaction
  vcgen
  simp only [beq_iff_eq] at *
  subst_vars
  dsimp +zetaDelta at *
  exact ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption⟩

end

end Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor
