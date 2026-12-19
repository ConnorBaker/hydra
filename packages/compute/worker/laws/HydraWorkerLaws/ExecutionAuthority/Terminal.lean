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
local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_pure {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem mapped {α β : Type} {f : α → IO β} {xs : List α} {ys : List β}
    {s t : Token} {y : β} (run : xs.mapM f s = .ok ys t) (mem : y ∈ ys) :
    ∃ x ∈ xs, ∃ a b, f x a = .ok y b ∧ ∃ left right prior later,
      xs = left ++ x :: right ∧ ys = prior ++ y :: later ∧
      left.mapM f s = .ok prior a ∧ right.mapM f b = .ok later t := by
  induction xs generalizing s ys with
  | nil =>
    rw [List.mapM_nil] at run
    obtain ⟨rfl, rfl⟩ := eio_pure_ok run
    contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨z, u, called, rest⟩ := eio_bind_ok run
    obtain ⟨zs, v, tail, done⟩ := eio_bind_ok rest
    obtain ⟨rfl, rfl⟩ := eio_pure_ok done
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨x, by simp, _, _, called, [], xs, [], zs, rfl, rfl, by rw [List.mapM_nil]; exact eio_pure _ _, tail⟩
    · obtain ⟨row, found, a, b, call, left, right, prior, after, rows, replies, first, last⟩ := ih tail later
      refine ⟨row, List.mem_cons_of_mem _ found, a, b, call, x :: left, right, z :: prior,
        after, by simp [rows], by simp [replies], ?_, last⟩
      rw [List.mapM_cons, EIO.bind_of_ok _ called, EIO.bind_of_ok _ first]
      exact eio_pure _ _

variable {Output : Type} {worker : Worker UInt64 UInt64 String Output}
    {journal : ManagedJournal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {binding : ManagedBinding UInt64 UInt64 String}
    {claimant : UInt64} {released : Bool} {h : DispatchHandle} {s t : Token}

private theorem caught_ok {α : Type} {x : IO α} {y : α}
    (run : (liftM x.toBaseIO : IO _) s = .ok (.ok y) t) : x s = .ok y t := by
  have hwp := (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
    (fun r' u => r' = .ok y → u = t → x s = .ok y t) (fun _ _ => True)).le_wp s
    ((Spec.toBaseIO_EIO x (fun r' u => r' = .ok y → u = t → x s = .ok y t) estack⟨⟩).le_wp s
      (by
        rw [EIO.wp_apply_eq]
        cases x s with
        | ok _ _ => intro h1 h2; cases h1; subst h2; rfl
        | error _ _ => intro h1; cases h1))
  change (MonadLift.monadLift x.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok y) t at run
  rw [EIO.wp_apply_eq, run] at hwp
  exact hwp rfl rfl

/-- Failure policy returned a guarded receipt for the exact claim and launch occurrence. -/
public def FailureReceipt (worker : Worker UInt64 UInt64 String Output)
    (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output)
    (h : DispatchHandle) (s t : Token) : Prop :=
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
    (h : DispatchHandle) (claimant : UInt64) (released : Bool) (s t : Token) : Prop :=
  h = ⟨binding.key, binding.dispatch⟩ ∧ binding.occurrence = (boundary.identity h).occurrence ∧
  h.dispatch.claimant = claimant ∧ ∃ seen a b c,
    (worker.execution h).dispatch h.key s = .ok seen a ∧
    (if seen = some h.dispatch then worker.FailureReceipt journal boundary h a b else a = b) ∧
    journal.retireUnsettled h.key h.dispatch (boundary.identity h) b = .ok true c ∧
    worker.finishRetirement h c = .ok (.settled released) t

private theorem row (policy : worker.terminalFailure = some (claimant, .failed))
    (run : worker.recoverBinding journal boundary binding true s =
      .ok (h, .ok (.settled released)) t) :
    worker.TerminalRow journal boundary binding h claimant released s t := by
  unfold recoverBinding at run
  simp only [policy, Option.isSome_some, ↓reduceIte] at run
  obtain ⟨r, u, action, done⟩ := eio_bind_ok run
  obtain ⟨heq, rfl⟩ := eio_pure_ok done
  cases heq
  clear run
  have run := caught_ok action
  clear action
  split at run
  case isFalse => cases (eio_pure_ok run).1
  rename_i same
  split at run
  case isFalse => cases (eio_pure_ok run).1
  rename_i owner
  obtain ⟨seen, a, observed, tail⟩ := eio_bind_ok run
  refine ⟨rfl, same, owner, seen, a, ?_⟩
  split at tail
  case isFalse =>
    rename_i miss
    obtain ⟨retired, c, read, done⟩ := eio_bind_ok tail
    split at done
    · rename_i yes
      subst retired
      exact ⟨a, c, observed, by rw [ite_eq_right miss], read, done⟩
    · cases (eio_pure_ok done).1
  rename_i matchDispatch
  cases configured : boundary.recoverJoinedFailure <;> rw [configured] at tail
  case none => cases (eio_pure_ok tail).1
  rename_i recover
  obtain ⟨permission, b, got, rest⟩ := eio_bind_ok tail
  cases permission
  case none => cases (eio_pure_ok rest).1
  rename_i p
  have read := permission_read got
  simp only [Option.isSome_some, ↓reduceIte] at rest
  obtain ⟨failed, c, positive, result⟩ := eio_bind_ok rest
  split at result
  case isFalse => cases (eio_pure_ok result).1
  rename_i yes
  subst failed
  obtain ⟨receipt, d, resolve, finish⟩ := eio_bind_ok result
  cases receipt <;> try cases (eio_pure_ok finish).1
  all_goals
    obtain ⟨retired, e, retiredOk, done⟩ := eio_bind_ok finish
    split at done
    case isFalse => cases (eio_pure_ok done).1
    rename_i yes
    subst retired
    refine ⟨d, e, observed, ?_, retiredOk, done⟩
    rw [ite_eq_left matchDispatch]
    first
    | exact ⟨p, b, recover, c, .committed, read.1, read.2, configured, positive,
        by simp only [owner]; exact resolve, .inl rfl⟩
    | exact ⟨p, b, recover, c, .alreadyCommitted, read.1, read.2, configured, positive,
        by simp only [owner]; exact resolve, .inr rfl⟩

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
  unfold reconcileManagedPage at run
  cases managed : current.managed <;> rw [managed] at run
  case none =>
    obtain ⟨heq, rfl⟩ := eio_pure_ok run
    cases heq
    simp at settled
  rename_i pair
  obtain ⟨journal, boundary⟩ := pair
  obtain ⟨bindings, u, listed, rest⟩ := eio_bind_ok run
  obtain ⟨outcomes, v, visited, done⟩ := eio_bind_ok rest
  obtain ⟨heq, rfl⟩ := eio_pure_ok done
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp] at visited
  obtain ⟨answers, w, scan, found⟩ := eio_bind_ok visited
  obtain ⟨rfl, rfl⟩ := eio_pure_ok found
  obtain ⟨binding, member, a, b, called⟩ := mapped scan (by simpa using settled)
  exact ⟨journal, boundary, bindings, u, rfl, listed, binding, by simpa using member,
    a, b, by simpa using called⟩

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
        journal boundary binding h claimant released a b := by
  obtain ⟨journal, boundary, bindings, u, managed, listed, binding, member, a, b, called, _⟩ :=
    page_binding run settled
  exact ⟨journal, boundary, bindings, u, managed, listed, binding, member, a, b, row rfl called⟩

end Hydra.Agent.ExecutionAuthority.Worker
