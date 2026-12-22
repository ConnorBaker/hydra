module

public import HydraCompletionLaws.RecoverableRows
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraCompletionLaws.Execution.Persistence
public import HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion

/-!
# Guarded outcome refinement

Connects authenticated worker report validation and outcome policy admission
to atomic `GrantRecovery.State` resolution (matching both PostgreSQL and
SQLite decoded guard orders), overlapping assignment replacements, and
linearizable persistence durability across covered failures.
-/

namespace Hydra.Completion.GuardedOutcome

open Hydra.RequestResolution
open Hydra.ConcurrentGrants (Invocation)
open Hydra.Persistence

/-- For any reachable recoverable grant history, an adapter that validates
worker provenance/policy through `Request.resolve` and executes the decoded
PostgreSQL or SQLite guarded resolution performs one atomic transition that
(1) agrees identically across PostgreSQL, SQLite, and the abstract guarded
model, (2) preserves all previously recorded terminal decisions, and
(3) leaves the state unchanged when the observation is unconfirmed. -/
public theorem atomic_resolve_refines
    {Op Worker Work Principal Intent Provenance Time Reference Failure : Type*}
    [Preorder Time] [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work] [DecidableEq Reference]
    {s : GrantRecovery.State Op Worker Work}
    (reachable : Relation.ReflTransGen GrantRecovery.State.Step .empty s)
    (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Worker Provenance Time Reference Failure)
    (report : Attempt Worker Provenance Time)
    (observation : WorkerObservation Reference Failure)
    (decision : Evidenced.Decision Reference)
    (evidenced : Evidenced.State Op Worker Work Reference)
    (aligned : evidenced.authority = s) :
    ((GrantRecovery.project s).postgresResolve report.key report.claimant report.assignment decision.status =
        (s.resolve report.key report.claimant report.assignment decision.status).map id GrantRecovery.project ∧
      (GrantRecovery.project s).sqliteResolve report.key report.claimant report.assignment decision.status =
        (s.resolve report.key report.claimant report.assignment decision.status).map id GrantRecovery.project) ∧
    (s.authority.history.decisions ⊆
      (s.resolve report.key report.claimant report.assignment decision.status).2.authority.history.decisions) ∧
    (request.admits policy report observation →
      observation.proposal = some decision →
      (s.resolve report.key report.claimant report.assignment decision.status).1 = Authorized.ResolveResult.committed →
      (request.resolve policy report observation evidenced).1 = some Authorized.ResolveResult.committed ∧
        (request.resolve policy report observation evidenced).2.read request.key = .terminal decision) ∧
    (request.resolve policy report .unconfirmed evidenced = (none, evidenced)) := by
  refine ⟨⟨GrantRecovery.postgres_resolve_refines reachable _ _ _ _,
      GrantRecovery.sqlite_resolve_refines reachable _ _ _ _⟩,
    ?_,
    fun hadm hprop hcomm =>
      request.resolve_committed policy report observation decision evidenced hadm hprop
        (by rw [aligned]; exact hcomm),
    request.resolve_unconfirmed policy report evidenced⟩
  exact Authorized.State.decisions_subset_steps
    (GrantRecovery.State.authority_steps (.single (.resolve s _ _ _ _)))

/-- Across overlapping assignment replacements and worker resolutions (including
hidden commits after I/O errors), a superseded assignment's report is permanently
stale even if the successor commits the same decision, while any concurrent
basic completion trace explained by `InvocationHistory.Explains` retains every
exposed decision across all strictly later reads. -/
public theorem overlapping_replacement_history
    {Op Worker Work : Type*}
    [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]
    {s t : GrantRecovery.State Op Worker Work}
    {key : Key} {oldWinner : Worker}
    {oldAssign newAssign : Authorized.Assignment} {proposed : Outcome}
    (older : oldAssign < newAssign)
    (replaced : (t.authority key).assignment = some newAssign)
    (reachable : Relation.ReflTransGen GrantRecovery.State.Step .empty t)
    (history : Relation.ReflTransGen GrantRecovery.State.Step s t)
    {calls : List (Invocation Call Reply)} {log : List Call}
    (explained : InvocationHistory.Explains Hydra.Persistence.step History.empty calls log) :
    (t.resolve key oldWinner oldAssign proposed = (.stale, t)) ∧
    (s.authority.history.decisions ⊆ t.authority.history.decisions) ∧
    Hydra.Persistence.Retains calls := by
  refine ⟨?_, Authorized.State.decisions_subset_steps (GrantRecovery.State.authority_steps history),
    Hydra.Persistence.retains_of_explains explained⟩
  obtain ⟨op, req, hlatest, hrec⟩ := (GrantRecovery.State.assigned_iff reachable key newAssign).mp replaced
  have hne : newAssign ≠ oldAssign := Nat.ne_of_gt older
  unfold GrantRecovery.State.resolve GrantRecovery.State.currentRecord
  cases h : t.authority key with
  | unknown => simp [h, Authorized.Entry.assignment] at replaced
  | pending a =>
    simp only [h, Authorized.Entry.assignment] at replaced
    subst replaced
    simp [hlatest, hrec, hne]
  | terminal a e =>
    simp only [h, Authorized.Entry.assignment] at replaced
    have ha := Option.some.inj replaced
    subst ha
    simp [hlatest, hrec, hne]

end Hydra.Completion.GuardedOutcome
