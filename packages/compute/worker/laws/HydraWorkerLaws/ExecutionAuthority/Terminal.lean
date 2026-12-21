module
public import HydraWorkerLaws.ExecutionAuthority.Retirement
import all HydraWorkerLaws.ExecutionAuthority.Retirement
import HydraFoundationProof.WP
import all HydraWorker.ExecutionAuthority.Core

namespace Hydra.Agent.ExecutionAuthority.Worker
open Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (ManagedJournal ManagedBinding ManagedCursor)
open Hydra.WP Std.WP

private theorem mapM_append_singleton {α β : Type} {f : α → IO β} {xs : List α} {ys : List β}
    {x : α} {y : β} {s u v : World}
    (hxs : xs.mapM f s = .ok ys u) (hx : f x u = .ok y v) :
    (xs ++ [x]).mapM f s = .ok (ys ++ [y]) v := by
  rw [List.mapM_append, EIO.bind_of_ok _ hxs, List.mapM_cons, bind_assoc,
    EIO.bind_of_ok _ hx, List.mapM_nil, pure_bind, pure_bind, EIO.pure_eq]

private theorem mapped_mem {α β : Type} {f : α → IO β} {xs : List α} {ys : List β}
    {s t : World} {y : β} (run : xs.mapM f s = .ok ys t) (mem : y ∈ ys) :
    ∃ x ∈ xs, ∃ a b left right prior later,
      f x a = .ok y b ∧ xs = left ++ x :: right ∧ ys = prior ++ y :: later ∧
      left.mapM f s = .ok prior a ∧ right.mapM f b = .ok later t := by
  let inv : Std.WP.Invariant α (List β) (World → Prop) := fun pref _ acc u =>
    pref.mapM f s = .ok acc u ∧ ∀ z ∈ acc, ∃ x a b left right prior later,
      f x a = .ok z b ∧ pref = left ++ x :: right ∧ acc = prior ++ z :: later ∧
      left.mapM f s = .ok prior a ∧ right.mapM f b = .ok later u
  have ht : Triple (xs.mapM f) (inv [] xs []) (fun ys => inv xs [] ys) (fun _ _ => True) := by
    refine Spec.list_mapM inv fun pref cur _ _ acc => Triple.intro fun u hinv => ?_
    rw [EIO.wp_apply_eq]; cases hf : f cur u with
    | error => trivial
    | ok z v =>
      refine ⟨mapM_append_singleton hinv.1 hf, fun w hw => ?_⟩
      rcases List.mem_append.mp hw with old | fresh
      · obtain ⟨x, a, b, l, r, p, lat, hfx, rfl, rfl, hl, hr⟩ := hinv.2 w old
        exact ⟨x, a, b, l, r ++ [cur], p, lat ++ [z], hfx, by simp, by simp, hl, mapM_append_singleton hr hf⟩
      · cases List.mem_singleton.mp fresh; exact ⟨cur, u, v, pref, [], acc, [], hf, rfl, rfl, hinv.1, by simp [EIO.pure_eq]⟩
  have hres := ht.le_wp s ⟨by simp [EIO.pure_eq], fun _ h => by cases h⟩
  rw [EIO.wp_apply_eq, run] at hres; obtain ⟨x, a, b, l, r, p, lat, hfx, hxs, hys, hl, hr⟩ := hres.2 y mem
  exact ⟨x, hxs ▸ by simp, a, b, l, r, p, lat, hfx, hxs, hys, hl, hr⟩

variable {Output : Type} {worker : Worker UInt64 UInt64 String Output}
    {journal : ManagedJournal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {binding : ManagedBinding UInt64 UInt64 String}
    {claimant : UInt64} {released : Bool} {h : DispatchHandle} {s t : World}

/-- Failure policy returned a guarded receipt for the exact claim and launch occurrence. -/
public def FailureReceipt (worker : Worker UInt64 UInt64 String Output)
    (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output)
    (h : DispatchHandle) (s t : World) : Prop :=
  ∃ permission a recover b receipt,
    journal.read h.key h.dispatch s = .ok (some permission) a ∧
    permission.identity = boundary.identity h ∧
    boundary.recoverJoinedFailure = some recover ∧
    recover (boundary.identity h) h a = .ok true b ∧
    (worker.execution h).resolve h.key h.dispatch.claimant h.dispatch.assignment .failed b =
      .ok receipt t ∧ (receipt = .committed ∨ receipt = .alreadyCommitted)

/-- The dispatch recheck precedes retirement. A nonmatching or absent dispatch
uses the same IO token. A matching dispatch must have a failure receipt. -/
public def TerminalRow (worker : Worker UInt64 UInt64 String Output)
    (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output)
    (binding : ManagedBinding UInt64 UInt64 String)
    (h : DispatchHandle) (claimant : UInt64) (released : Bool) (s t : World) : Prop :=
  h = ⟨binding.key, binding.dispatch⟩ ∧ binding.occurrence = (boundary.identity h).occurrence ∧
  h.dispatch.claimant = claimant ∧ ∃ seen a b c,
    (worker.execution h).dispatch h.key s = .ok seen a ∧
    (if seen = some h.dispatch then worker.FailureReceipt journal boundary h a b else a = b) ∧
    journal.retireUnsettled h.key h.dispatch (boundary.identity h) b = .ok true c ∧
    worker.finishRetirement h c = .ok (.settled released) t

section
set_option experimental.vcgen true

private theorem row (policy : worker.terminalFailure = some (claimant, .failed))
    (run : worker.recoverBinding journal boundary binding true s =
      .ok (h, .ok (.settled released)) t) :
    worker.TerminalRow journal boundary binding h claimant released s t := by
  apply Triple.of_ok run; unfold recoverBinding; simp only [policy]; vcgen
  all_goals simp only [Prod.mk.injEq, Except.ok.injEq, Option.isSome_some, reduceCtorEq, not_true_eq_false, and_false] at *
  all_goals obtain ⟨rfl, hset⟩ := (‹_› : _ = h ∧ _)
  all_goals cases hset
  all_goals subst_vars
  all_goals
    refine ⟨rfl, ‹_›, rfl, _, _, _, _, ‹_›, ?_, ‹_›, ‹_›⟩
    first
    | rw [ite_eq_right ‹_›]
    | (rw [ite_eq_left rfl]; obtain ⟨p, got⟩ := Option.isSome_iff_exists.mp ‹_›
       have hmp : managedPermission journal boundary ⟨binding.key, binding.dispatch⟩ _ = EST.Out.ok _ _ := ‹_›
       rw [got] at hmp; have read := permission_read hmp
       first | exact ⟨p, _, _, _, .committed, read.1, read.2, ‹_›, ‹_›, ‹_›, .inl rfl⟩
             | exact ⟨p, _, _, _, .alreadyCommitted, read.1, read.2, ‹_›, ‹_›, ‹_›, .inr rfl⟩)

end

/-- The managed journal and execution boundary selected by this worker. -/
public def ManagedSource (worker : Worker UInt64 UInt64 String Output)
    (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output) : Prop :=
  worker.managed = some (journal, boundary)

private theorem page_binding {Decision : Type}
    {current : Worker UInt64 UInt64 String Output Decision}
    {after next : Option ManagedCursor} {limit : Nat} {results}
    (run : current.reconcileManagedPage after limit s = .ok (next, results) t)
    (settled : (h, .ok (.settled released)) ∈ results) :
    ∃ journal boundary bindings u, current.managed = some (journal, boundary) ∧
      journal.unsettled boundary.scope { after, limit := some limit } s = .ok bindings u ∧
      ∃ binding ∈ bindings, ∃ a b, current.recoverBinding journal boundary binding true a =
        .ok (h, .ok (.settled released)) b ∧
        ∃ left right prior later,
          bindings.toList = left ++ binding :: right ∧
          results.toList = prior ++ (h, .ok (.settled released)) :: later ∧
          left.mapM (fun row => current.recoverBinding journal boundary row true) u = .ok prior a ∧
          right.mapM (fun row => current.recoverBinding journal boundary row true) b = .ok later t := by
  change id _; apply Triple.of_ok run; unfold reconcileManagedPage
  set_option experimental.vcgen true in vcgen
  case inv1 =>
    rename_i journal boundary _ u _
    exact fun pref _ acc v =>
      pref.mapM (fun row => current.recoverBinding journal boundary row true) u = .ok acc.toList v
  · simp [EIO.pure_eq]
  · subst_vars; obtain ⟨_, hres⟩ := Prod.mk.inj ‹(next, _) = (_, results)›; cases hres; rename_i _ hscan _
    obtain ⟨x, mem, a, b, left, right, prior, later, call, hxs, hys, hl, hr⟩ :=
      mapped_mem hscan (by simpa using settled)
    exact ⟨_, _, _, _, ‹current.managed = some _›, ‹_›, x, by simpa using mem, a, b,
      by simpa using call, left, right, prior, later, hxs, hys, hl, hr⟩
  · simpa using mapM_append_singleton ‹_› ‹_›
  · obtain ⟨_, hres⟩ := Prod.mk.inj ‹(none, #[]) = (_, results)›; rw [← hres] at settled; simp at settled

/-- Extract the actual inventory and matching handler for one returned
settlement. The dispatch test is local to that handler, before retirement.
A repeated settlement need not release a hold. Positive callback answers
are evidence at this interface only. -/
public theorem terminal_page {after next : Option ManagedCursor} {limit : Nat} {results}
    (run : (worker.withTerminalJoinedFailure claimant).reconcileManagedPage after limit s =
      .ok (next, results) t)
    (settled : (h, .ok (.settled released)) ∈ results) :
    ∃ journal boundary bindings u, worker.ManagedSource journal boundary ∧
      journal.unsettled boundary.scope { after, limit := some limit } s = .ok bindings u ∧
      ∃ binding ∈ bindings, ∃ a b, (worker.withTerminalJoinedFailure claimant).TerminalRow
        journal boundary binding h claimant released a b :=
  let ⟨journal, boundary, bindings, u, managed, listed, binding, member, a, b, called, _⟩ := page_binding run settled
  ⟨journal, boundary, bindings, u, managed, listed, binding, member, a, b, row rfl called⟩

end Hydra.Agent.ExecutionAuthority.Worker
