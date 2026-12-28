module

public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraStore.MutablePublication
public import HydraSystemLaws.Execution.DatabaseFailover
public import HydraAuthorityLaws.Execution.BackendSubstitution
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
public import HydraCompletionLaws.Execution.Persistence
import all HydraStore.MutablePublication
import all HydraStore.Retention
import all HydraSystemLaws.Store.PublicationRefinement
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
  · exact Authorized.State.stale_through_steps .refl k cur lt d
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

open Hydra.Store Hydra.Store.MutablePublication Hydra.Store.Retention Hydra.WP

/-- The write inside the retention lock, ending at rename, not at unlock.
This is the actual body passed by `MutablePublication.publish` to the guard. -/
public def Renamed (registry : Registry) (id : Hydra.Fencing.Destination)
    (update : Hydra.Fencing.Update Release) (pin : Retained) (start finish : World) : Prop :=
  MutablePublication.commit registry id update pin start = .ok () finish

/-- The inner lock tail executed before cleanup. -/
public def unlockAfter (registry : Registry) (id : Hydra.Fencing.Destination)
    (update : Hydra.Fencing.Update Release) (pin : Retained) (lock : IO.FS.Handle) : IO Unit :=
  tryFinally (MutablePublication.commit registry id update pin) lock.unlock

/-- The exact prefix of `publish` reaching the locked comparison. Unlike
`GuardedBy`, this stops *before* the handoff and requires no cleanup result.
Execution of this particular call must still be observed independently. -/
public def PublicationEntry (registry : Registry)
    (q : Hydra.Fencing.Update Release) (pin : Retained) (lock : IO.FS.Handle)
    (outer start : World) : Prop :=
  q.next = releaseOf q.next.rank pin ∧ q.next.reference.toUTF8 = pin.handle.reference ∧
  q.next.roots ≠ #[] ∧ ∃ a b c d e f binding,
    registry.checkHandle pin.handle outer = .ok () a ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append a = .ok lock b ∧
    lock.lock true b = .ok () c ∧ readForHandle registry pin.handle c = .ok (some binding) d ∧
    released registry pin.handle.key d = .ok false e ∧ binding.roots e = .ok pin.observation.roots f ∧
    PublicationEvidence.sameMetadata binding.table pin.original = true ∧
    rootsRegistered registry binding f = .ok true start

/-- Reaching the inner comparison requires all three outer selection tests. -/
public theorem PublicationEntry.selection {registry : Registry} {q : Hydra.Fencing.Update Release}
    {pin : Retained} {lock : IO.FS.Handle} {outer start : World}
    (entered : PublicationEntry registry q pin lock outer start) :
    q.next = releaseOf q.next.rank pin ∧ q.next.reference.toUTF8 = pin.handle.reference ∧
      q.next.roots ≠ #[] := ⟨entered.1, entered.2.1, entered.2.2.1⟩

/-- The selected call continues with exactly this commit and this unlock,
including an error returned by cleanup after a visible write. -/
public theorem PublicationEntry.continuation {registry : Registry} {id : Hydra.Fencing.Destination}
    {q : Hydra.Fencing.Update Release} {pin : Retained} {lock : IO.FS.Handle} {outer start : World}
    (entered : PublicationEntry registry q pin lock outer start) :
    MutablePublication.publish registry id q pin outer = unlockAfter registry id q pin lock start := by
  obtain ⟨selected, refEq, roots, a, b, c, d, e, f, binding, checked, opened, locked,
    found, active, exactRoots, metadata, registered⟩ := entered
  unfold MutablePublication.publish
  split
  · simp only [Registry.withRetained, Registry.withLock, IO.FS.withFile_eq,
      EIO.bind_of_ok _ checked, BEq.rfl, ↓reduceIte, EIO.bind_of_ok _ opened,
      EIO.bind_of_ok _ locked, EIO.tryFinally_bind_ok _ _ found,
      EIO.tryFinally_bind_ok _ _ active, Bool.false_eq_true,
      EIO.tryFinally_bind_ok _ _ exactRoots, EIO.tryFinally_bind_ok _ _ registered,
      metadata, Bool.and_self, unlockAfter]
  · rename_i rejected; exact (rejected ⟨selected, refEq, roots⟩).elim

/-- The inner write is already visible when cleanup fails. In particular an
old comparison before promotion cannot be excused by a lost return. -/
public theorem Renamed.failed_unlock {registry : Registry} {id : Hydra.Fencing.Destination}
    {update : Hydra.Fencing.Update Release} {pin : Retained} {a b c : World}
    (written : Renamed registry id update pin a b) {lock : IO.FS.Handle} {err : IO.Error}
    (failed : lock.unlock b = .error err c) :
    unlockAfter registry id update pin lock a = .error err c := by
  unfold Renamed at written
  rw [unlockAfter, EIO.tryFinally_eq, written]; simp only [failed]

/-- The comparison belongs to this very rename, not another observed head. -/
public theorem Renamed.checked {registry : Registry} {id : Hydra.Fencing.Destination}
    {q : Hydra.Fencing.Update Release} {pin : Retained} {start finish : World}
    (ok : Renamed registry id q pin start finish) :
      ∃ current u receipt v,
        IO.FS.readFile (file registry id.name) start = .ok (encode registry id current) u ∧
        q.accept id Release.rank current ∧
        PublicationEvidence.capture registry.nix registry.client
          ⟨registry.destination, id.history, registry.storeDir⟩ pin.observation.roots
          (some pin.original) u = .ok receipt v ∧
        receipt.roots = pin.observation.roots ∧
        writeRecord (file registry id.name) (encode registry id ⟨current.epoch, some q.next⟩)
          v = .ok () finish := by
  change MutablePublication.commit registry id q pin start = .ok () finish at ok
  unfold MutablePublication.commit at ok
  obtain ⟨current, u, observed, rest⟩ := EIO.bind_ok ok
  split at rest
  · rename_i accepted
    obtain ⟨_, v, captured, written⟩ := EIO.bind_ok rest
    obtain ⟨receipt, got⟩ := EIO.discard_ok captured
    rw [(Hydra.Fencing.Update.committed accepted).1] at written
    have read : IO.FS.readFile (file registry id.name) start = .ok (encode registry id current) u := by
      apply Triple.of_ok observed; unfold MutablePublication.readLocked
      set_option experimental.vcgen true in vcgen
      subst current; rwa [beq_iff_eq.mp ‹(encode _ _ _ == _) = true›, ← ‹_ = u›]
    exact ⟨current, u, receipt, v, read, accepted, got,
      (PublicationEvidence.capture_result got).2.2, written⟩
  · exact (EIO.throw_bind_ok_absurd rest).elim

/-- The provider checked the very release it writes, under the same live
retention guard. This is a statement about successful calls, not a converse:
a failed reply can follow a successful rename. -/
public theorem published_under_guard {registry : Registry} {id : Hydra.Fencing.Destination}
    {q : Hydra.Fencing.Update Release} {pin : Retained} {a b : World}
    (published : MutablePublication.publish registry id q pin a = .ok () b) :
    q.next = releaseOf q.next.rank pin ∧ q.next.reference.toUTF8 = pin.handle.reference ∧
    q.next.roots ≠ #[] ∧ GuardedBy registry pin.handle.key pin (fun start finish =>
      ∃ current u receipt v,
        IO.FS.readFile (file registry id.name) start = .ok (encode registry id current) u ∧
        q.accept id Release.rank current ∧
        PublicationEvidence.capture registry.nix registry.client
          ⟨registry.destination, id.history, registry.storeDir⟩ pin.observation.roots
          (some pin.original) u = .ok receipt v ∧
        receipt.roots = pin.observation.roots ∧
        writeRecord (file registry id.name) (encode registry id ⟨current.epoch, some q.next⟩)
          v = .ok () finish) a b := by
  unfold MutablePublication.publish at published
  split at published
  · rename_i selected
    refine ⟨selected.1, selected.2.1, selected.2.2, ?_⟩
    apply GuardedBy.map (Registry.withRetained_guarded published).2
    intro start finish ok
    exact Renamed.checked (registry := registry) (id := id) (q := q) (pin := pin) ok
  · exact (EIO.throw_bind_ok_absurd published).elim

/-- Even before a first publication, a delayed request from the old writer
cannot pass the destination comparison once its successor epoch is installed.
No ordering assumption about delivery, rank or the incumbent is needed. -/
public theorem delayed_after_install {Value : Type*} [DecidableEq Value]
    {initial current : Cell (Option Value)} {epoch : Nat}
    (steps : Relation.ReflTransGen Cell.Step (initial.install epoch) current)
    (id : Hydra.Fencing.Destination) (rank : Value → Nat)
    (q : Hydra.Fencing.Update Value) (old : q.epoch < epoch) :
    ¬ q.accept id rank current ∧ q.apply id rank current = current := by
  have stale := old.trans_le ((Nat.le_max_right _ _).trans (Cell.epoch_le_of_steps steps))
  have denied : ¬q.accept id rank current := fun accepted =>
    stale.ne ((Hydra.Fencing.Update.accept_iff ..).mp accepted).2.1
  exact ⟨denied, by simp [Hydra.Fencing.Update.apply, denied]⟩

/-- A verified promotion alone changes no destination epoch. An old writer
can still publish at a destination on which the new epoch was not installed. -/
public theorem unguarded_destination (p : Promotion.VerifiedPromotion) (id : Hydra.Fencing.Destination) :
    let epoch := p.ready.request.expected.epoch
    let old : Cell (Option Nat) := ⟨epoch, none⟩
    let q : Hydra.Fencing.Update Nat := ⟨id, epoch, none, 1⟩
    q.apply id (fun x => x) old = ⟨epoch, some 1⟩ ∧
    q.apply id (fun x => x) (old.install p.ready.request.candidate.epoch) =
      old.install p.ready.request.candidate.epoch := by
  intro epoch old q
  exact ⟨(Hydra.Fencing.Update.committed ((Hydra.Fencing.Update.accept_iff ..).mpr
      ⟨rfl, rfl, rfl, by simp [old]⟩)).1,
    (delayed_after_install .refl id (fun x => x) q (Promotion.Request.epoch_advances p.ready.valid)).2⟩

/-- A stale successful publication would exhibit the stale *encoded read*
inside this call's own guarded interval, even if a different execution
observed a newer head. The registry owner must exclude that rollback. -/
public theorem stale_publish_refused {registry : Registry} {id : Hydra.Fencing.Destination}
    {q : Hydra.Fencing.Update Release} {pin : Retained} {a b : World} {epoch : Nat}
    (stale : q.epoch < epoch)
    (noRollback : ¬GuardedBy registry pin.handle.key pin (fun start _ =>
      ∃ current u, IO.FS.readFile (file registry id.name) start = .ok (encode registry id current) u ∧
        current.epoch < epoch) a b) :
    MutablePublication.publish registry id q pin a ≠ .ok () b := by
  intro success
  apply noRollback
  apply GuardedBy.map (published_under_guard success).2.2.2
  rintro _ _ ⟨current, u, _, _, read, accepted, _⟩
  exact ⟨current, u, read, ((Hydra.Fencing.Update.accept_iff ..).mp accepted).2.1 ▸ stale⟩

end Hydra.Controller.Replicated
