module

public import HydraSystemLaws.Execution.DatabaseFailover
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
public import HydraCompletionLaws.Execution.CompletionContext

/-! System-level backend substitution refinement laws combining serial and
concurrent completion-context equivalence, CSLib simulation/progress theorems
for deployed adapters, and database failover history preservation. -/

namespace Hydra.SystemLaws.Execution.BackendSubstitution

open Cslib
open Hydra.Completion
open Hydra.ConcurrentGrants
open Hydra.Completion.Promotion (VerifiedPromotion Position)
open Hydra.BackendSubstitution
open Hydra.BackendSubstitution.CompletionContext
open Hydra.BackendSubstitution.Refinement
open Hydra.Persistence
open Hydra.Persistence.Failover

section CompletionContext

variable {A B Client Local : Type*} {a : Adapter A} {b : Adapter B}
  {scope : Set Key}

/-- Two correct completion adapters agreeing initially on a generation scope
induce identical finite client traces under a shared pending-effect policy,
and transfer every scoped persistence explanation (including unanswered calls). -/
public theorem scoped_context_substitution
    {x : A} {y : B}
    (left : Correct a scope) (right : Correct b scope)
    (same : Set.EqOn (a.view x) (b.view y) scope)
    (allow : Bool) (client : LTS Client (Option (CompletionContext.Event ⊕ Local))) (c : Client)
    {calls : List (Invocation Hydra.Persistence.Call Reply)} (owned : ∀ i ∈ calls, CompletionContext.key i.call ∈ scope)
    {log : List Hydra.Persistence.Call} (explained : InvocationHistory.Explains a.apply x calls log) :
    observations (connect client (protocol a x scope allow)) (c, 0, []) =
      observations (connect client (protocol b y scope allow)) (c, 0, []) ∧
    InvocationHistory.Explains b.apply y calls log :=
  ⟨contextual left right same allow client c,
   explains left right same owned explained⟩

end CompletionContext

section AdapterRefinement

variable {A B Event Input Family : Type*} {View : Family → Type*}
  {impl : LTS A (Option Event)} {spec : LTS B (Option Event)} {R : A → B → Prop}

/-- A local step-matching simulation refines every family observation of the
admitted contract and preserves termination of every pending obligation on
finite maximal executions. -/
public theorem adapter_refinement_and_terminal_progress
    (m : Match impl spec R) (initial : Input → B) (u : Input) {x t : A}
    (start : R x (initial u))
    (publish : ∀ f, Event → Option (View f))
    {pending rank opportunity answer}
    (progress : Response impl spec R pending rank opportunity answer)
    (waiting : pending (initial u))
    {labels : List (Option Event)} (run : impl.MTr x labels t) (stopped : impl.IsTerminal t) :
    Service.Refines (admitted spec initial) Prod.fst
      (fun f h => (h.2.1.filterMap id).filterMap (publish f)) u
      (fun f => List.filterMap (publish f) '' observations impl x) ∧
    ∃ ev, some ev ∈ labels ∧ answer ev :=
  ⟨m.service initial u start publish, m.terminal progress start waiting run stopped⟩

/-- Under recurring concrete opportunities for a pending obligation, every
infinite execution of a matching adapter delivers an answer eventually. -/
public theorem adapter_recurring_progress
    (m : Match impl spec R)
    {pending rank opportunity answer}
    (progress : Response impl spec R pending rank opportunity answer)
    {xs : ωSequence A} {labels : ωSequence (Option Event)} {y : B}
    (start : R (xs 0) y) (waiting : pending y) (run : impl.OmegaExecution xs labels)
    (fair : (∀ i, ¬ ∃ a, labels i = some a ∧ answer a) →
      ∀ n, ∃ i ≥ n, opportunity (xs i) (labels i) (xs (i + 1))) :
    ∃ i a, labels i = some a ∧ answer a :=
  m.recurring progress start waiting run fair

end AdapterRefinement

/-- A checked full-copy failover binds the closed and restarted tables to one
legal completion history extending the protected prefix, permanently fencing
the former writer epoch against subsequent authorizations. -/
public theorem failover_preserves_history_and_fences_old_writer
    {x : Transfer} {p : VerifiedPromotion} {old fresh : Writer}
    {protectedAt : Position} {before : AuthorityHandoff.State Hydra.Persistence.Call}
    {calls more : List (Invocation Hydra.Persistence.Call Hydra.Persistence.Reply)} {boundary : Nat}
    (ok : x.check p old fresh protectedAt)
    (first : Sql.Cuts calls (x.earlier.map Transaction.invocation))
    (last : Sql.Cuts more (x.later.map Transaction.invocation))
    (distinct : (calls.map Invocation.start).Disjoint (more.map Invocation.start))
    (started : ∀ i ∈ calls, max i.start (first.point i.start) ≤ boundary)
    (later : ∀ i ∈ x.later.map Transaction.invocation, boundary ≤ last.point i.start)
    (draining : before.admission = .draining)
    (epochAtClose : old.route.epoch = before.authority.writer.epoch)
    (complete : before.authority.writer.observation = Transaction.calls x.earlier) :
    x.closed.decode = x.activated.decode ∧
      x.reopened.decode = replay (Transaction.calls x.earlier ++ Transaction.calls x.later) ∧
      InvocationHistory.Explains step History.empty (calls ++ more)
        (Transaction.calls x.earlier ++ Transaction.calls x.later) ∧
      Retains (calls ++ more) ∧
      ∃ after : AuthorityHandoff.State Hydra.Persistence.Call,
        Relation.ReflTransGen AuthorityHandoff.State.Step before after ∧
        after.route = some fresh.route.epoch ∧
        after.authority.protectedLog = Transaction.calls x.earlier ++ Transaction.calls x.later ∧
        ∀ future, Relation.ReflTransGen AuthorityHandoff.State.Step after future →
          ¬ future.CanUse old.route.epoch ∧
          ∀ epoch snapshot, future.CanAuthorize epoch snapshot →
            Transaction.calls x.earlier ++ Transaction.calls x.later <+: snapshot :=
  x.history ok first last distinct started later draining epochAtClose complete

end Hydra.SystemLaws.Execution.BackendSubstitution
