module

public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraSystemLaws.Execution.DatabaseFailover
public import HydraAuthorityLaws.Execution.BackendSubstitution
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
public import HydraCompletionLaws.Execution.Persistence
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion

/-!
# Replicated controller refinement

Combines per-scope guarded completion histories, destination publication
fencing (`FencedCell` / `MutablePublication`), cross-scope invariants,
database failover transfer refinement, and recurring-service progress for
replicated controllers.
-/

namespace Hydra.Controller.Replicated

open Hydra.Completion
open Hydra.Semantics.FencedCell (Cell)

/-- State of a replicated controller fleet across declared scopes: each scope
holds an authorized completion history and a fenced mutable publication
destination cell. -/
public structure Fleet (Scope Value : Type*) where
  completion : Scope → Authorized.State
  destination : Scope → Cell (Option Value)

/-- A single replicated controller step acts on one declared scope, either
advancing its authorized completion history (reserve, assign, or resolve) or
advancing its destination cell (epoch install or fenced publication). -/
public inductive Step {Scope Value : Type*} [DecidableEq Scope] [DecidableEq Value]
    (atName : Scope → Hydra.Fencing.Destination) (rank : Value → Nat) :
    Fleet Scope Value → Fleet Scope Value → Prop where
  | reserve {f : Fleet Scope Value} (s : Scope) (k : Key) :
      Step atName rank f
        { f with completion := fun s' => if s' = s then (f.completion s).reserve k else f.completion s' }
  | assign {f : Fleet Scope Value} (s : Scope) (k : Key) (expected : Option Authorized.Assignment) :
      Step atName rank f
        { f with completion := fun s' => if s' = s then ((f.completion s).assign k expected).2 else f.completion s' }
  | resolve {f : Fleet Scope Value} (s : Scope) (k : Key) (a : Authorized.Assignment) (d : Outcome) :
      Step atName rank f
        { f with completion := fun s' => if s' = s then ((f.completion s).resolve k a d).2 else f.completion s' }
  | install {f : Fleet Scope Value} (s : Scope) (epoch : Nat) :
      Step atName rank f
        { f with destination := fun s' => if s' = s then (f.destination s).install epoch else f.destination s' }
  | publish {f : Fleet Scope Value} (s : Scope) (q : Hydra.Fencing.Update Value) :
      Step atName rank f
        { f with destination := fun s' => if s' = s then q.apply (atName s) rank (f.destination s) else f.destination s' }

private theorem step_completion_steps {Scope Value : Type*}
    [DecidableEq Scope] [DecidableEq Value]
    {atName : Scope → Hydra.Fencing.Destination} {rank : Value → Nat}
    {f g : Fleet Scope Value} (h : Step atName rank f g) (s : Scope) :
    Relation.ReflTransGen Authorized.State.Step (f.completion s) (g.completion s) := by
  cases h with
  | reserve s' k =>
    by_cases hs : s = s'
    · subst hs; simp only [ite_true]; exact .single (.reserve _ _)
    · simp only [hs, ite_false]; exact .refl
  | assign s' k exp =>
    by_cases hs : s = s'
    · subst hs; simp only [ite_true]; exact .single (.assign _ _ _)
    · simp only [hs, ite_false]; exact .refl
  | resolve s' k a d =>
    by_cases hs : s = s'
    · subst hs; simp only [ite_true]; exact .single (.resolve _ _ _ _)
    · simp only [hs, ite_false]; exact .refl
  | install => exact .refl
  | publish => exact .refl

private theorem step_destination_steps {Scope Value : Type*}
    [DecidableEq Scope] [DecidableEq Value]
    {atName : Scope → Hydra.Fencing.Destination} {rank : Value → Nat}
    {f g : Fleet Scope Value} (h : Step atName rank f g) (s : Scope) :
    Relation.ReflTransGen Cell.Step (f.destination s) (g.destination s) := by
  cases h with
  | reserve => exact .refl
  | assign => exact .refl
  | resolve => exact .refl
  | install s' epoch =>
    by_cases hs : s = s'
    · subst hs; simp only [ite_true]; exact .single (.install _ _)
    · simp only [hs, ite_false]; exact .refl
  | publish s' q =>
    by_cases hs : s = s'
    · subst hs; simp only [ite_true]
      by_cases ok : q.accept (atName s) rank (f.destination s)
      · rw [(Hydra.Fencing.Update.committed ok).1]
        have hstep := Cell.Step.publish (f.destination s) (f.destination s).epoch (some q.next)
        simpa [Cell.publish] using Relation.ReflTransGen.single hstep
      · simp [Hydra.Fencing.Update.apply, ok]; exact .refl
    · simp only [hs, ite_false]; exact .refl

/-- Safety refinement for replicated controllers: across any finite interleaved
trace of replicas at their declared scopes:
1. every scope projects to a legal `Authorized.State` history preserving all
   prior terminal decisions,
2. every scope projects to a legal `FencedCell` history with monotone epochs,
3. any stale report for a superseded assignment returns `.stale` without
   modifying completion state (even after replacement commits),
4. any delayed destination publication either leaves the visible value
   unchanged or strictly advances the release rank under a non-regressing epoch,
5. any shared cross-scope invariant preserved by each single-scope step holds
   throughout the trace. -/
public theorem safety_refinement {Scope Value : Type*}
    [DecidableEq Scope] [DecidableEq Value]
    {atName : Scope → Hydra.Fencing.Destination} {rank : Value → Nat}
    {initial final : Fleet Scope Value}
    (trace : Relation.ReflTransGen (Step atName rank) initial final)
    (inv : Fleet Scope Value → Prop)
    (invInit : inv initial)
    (invStep : ∀ {f g}, inv f → Step atName rank f g → inv g) :
    (∀ s : Scope,
      Relation.ReflTransGen Authorized.State.Step (initial.completion s) (final.completion s) ∧
      (initial.completion s).history.decisions ⊆ (final.completion s).history.decisions ∧
      Relation.ReflTransGen Cell.Step (initial.destination s) (final.destination s) ∧
      (initial.destination s).epoch ≤ (final.destination s).epoch) ∧
    (∀ (s : Scope) (k : Key) (oldAssign newAssign : Authorized.Assignment) (d : Outcome),
      oldAssign < newAssign →
      (final.completion s k).assignment = some newAssign →
      (final.completion s).resolve k oldAssign d = (.stale, final.completion s)) ∧
    (∀ (s : Scope) (q : Hydra.Fencing.Update Value) (old : Value),
      (final.destination s).observation = some old →
      q.apply (atName s) rank (final.destination s) = final.destination s ∨
        (q.epoch ≥ (initial.destination s).epoch ∧ q.incumbent = some old ∧
          rank old < rank q.next ∧
          q.apply (atName s) rank (final.destination s) = ⟨(final.destination s).epoch, some q.next⟩)) ∧
    inv final := by
  have perScope : ∀ s : Scope,
      Relation.ReflTransGen Authorized.State.Step (initial.completion s) (final.completion s) ∧
      Relation.ReflTransGen Cell.Step (initial.destination s) (final.destination s) := by
    intro s
    induction trace with
    | refl => exact ⟨.refl, .refl⟩
    | tail _ step ih => exact ⟨ih.1.trans (step_completion_steps step s), ih.2.trans (step_destination_steps step s)⟩
  have hInv : ∀ {g}, Relation.ReflTransGen (Step atName rank) initial g → inv g := by
    intro g hg
    induction hg with
    | refl => exact invInit
    | tail _ step ih => exact invStep ih step
  refine ⟨fun s => ?_, fun s k oldA newA d lt cur => ?_, fun s q old vis => ?_, hInv trace⟩
  · obtain ⟨hc, hd⟩ := perScope s
    exact ⟨hc, Authorized.State.decisions_subset_steps hc, hd, Cell.epoch_le_of_steps hd⟩
  · cases h : final.completion s k with
    | unknown => simp [h, Authorized.EntryOf.assignment] at cur
    | pending a =>
      cases a with
      | none => simp [h, Authorized.EntryOf.assignment] at cur
      | some n =>
        simp only [h, Authorized.EntryOf.assignment] at cur
        have hEq := Option.some.inj cur
        subst hEq
        have hne : n ≠ oldA := Nat.ne_of_gt lt
        simp [Authorized.StateOf.resolve, h, Ne.symm hne]
    | terminal a e =>
      simp only [h, Authorized.EntryOf.assignment] at cur
      have hEq := Option.some.inj cur
      subst hEq
      have hne : a ≠ oldA := Nat.ne_of_gt lt
      simp [Authorized.StateOf.resolve, h, Ne.symm hne]
  · exact Hydra.Fencing.Update.delayed q (atName s) rank (initial.destination s) (final.destination s)
      (perScope s).2 old vis

/-- Progress under database failover and fair service: a verified failover
transfer preserves the real-time completion history and fences the replaced
writer, yielding a promoted post-failover state `after`. Any infinite
execution of a substituted controller matching `spec` that starts at
`states 0 = after` with decreasing rank at recurring service opportunities
refines `spec` and delivers a response. -/
public theorem progress_under_failover
    {Spec Label : Type*}
    {before : Hydra.AuthorityHandoff.State Hydra.Persistence.Call}
    {x : Hydra.Persistence.Failover.Transfer}
    {p : Hydra.Completion.Promotion.VerifiedPromotion}
    {old fresh : Hydra.Persistence.Failover.Writer}
    {protectedAt : Hydra.Completion.Promotion.Position}
    {calls more : List (Hydra.ConcurrentGrants.Invocation Hydra.Persistence.Call Hydra.Persistence.Reply)}
    {boundary : Nat}
    (ok : x.check p old fresh protectedAt)
    (first : Hydra.Persistence.Sql.Cuts calls (x.earlier.map Hydra.Persistence.Failover.Transaction.invocation))
    (last : Hydra.Persistence.Sql.Cuts more (x.later.map Hydra.Persistence.Failover.Transaction.invocation))
    (distinct : (calls.map Hydra.ConcurrentGrants.Invocation.start).Disjoint (more.map Hydra.ConcurrentGrants.Invocation.start))
    (started : ∀ i ∈ calls, max i.start (first.point i.start) ≤ boundary)
    (later : ∀ i ∈ x.later.map Hydra.Persistence.Failover.Transaction.invocation, boundary ≤ last.point i.start)
    (draining : before.admission = .draining)
    (epochAtClose : old.route.epoch = before.authority.writer.epoch)
    (complete : before.authority.writer.observation = Hydra.Persistence.Failover.Transaction.calls x.earlier)
    {impl : Cslib.LTS (Hydra.AuthorityHandoff.State Hydra.Persistence.Call) (Option Label)}
    {spec : Cslib.LTS Spec (Option Label)}
    {rel : Hydra.AuthorityHandoff.State Hydra.Persistence.Call → Spec → Prop}
    {pending : Spec → Prop} {rank : Spec → Nat}
    {opportunity : Hydra.AuthorityHandoff.State Hydra.Persistence.Call → Option Label →
      Hydra.AuthorityHandoff.State Hydra.Persistence.Call → Prop}
    {answer : Label → Prop}
    {startS : Spec}
    (matchSim : Hydra.BackendSubstitution.Refinement.Match impl spec rel)
    (progress : Hydra.BackendSubstitution.Refinement.Response impl spec rel pending rank opportunity answer)
    (waiting : pending startS) :
    Hydra.Persistence.Retains (calls ++ more) ∧
    ∃ after : Hydra.AuthorityHandoff.State Hydra.Persistence.Call,
      Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step before after ∧
      after.route = some fresh.route.epoch ∧
      (∀ future, Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step after future →
        ¬ future.CanUse old.route.epoch) ∧
      ∀ (states : Cslib.ωSequence (Hydra.AuthorityHandoff.State Hydra.Persistence.Call))
        (labels : Cslib.ωSequence (Option Label)),
        states 0 = after →
        rel after startS →
        impl.OmegaExecution states labels →
        ((∀ i, ¬ ∃ a, labels i = some a ∧ answer a) →
          ∀ n, ∃ i ≥ n, opportunity (states i) (labels i) (states (i + 1))) →
        (∃ t : Cslib.ωSequence Spec, t 0 = startS ∧ spec.OmegaExecution t labels ∧
          (∀ i, rel (states i) (t i))) ∧
        (∃ i a, labels i = some a ∧ answer a) := by
  obtain ⟨_, _, _, retains, after, steps, route, _, fenced⟩ :=
    Hydra.Persistence.Failover.Transfer.history ok first last distinct started later draining epochAtClose complete
  refine ⟨retains, after, steps, route, fun f cont => (fenced f cont).1,
    fun states labels h0 hrel exec fair => ?_⟩
  have related : rel (states 0) startS := h0.symm ▸ hrel
  exact ⟨matchSim.omega related exec, matchSim.recurring progress related waiting exec fair⟩

end Hydra.Controller.Replicated
