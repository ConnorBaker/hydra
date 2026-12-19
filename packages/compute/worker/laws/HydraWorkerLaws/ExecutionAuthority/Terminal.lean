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

private structure MappedWitness {α β : Type} (f : α → IO β) (xs : List α) (ys : List β)
    (s t : World) (y : β) where
  x : α
  mem : x ∈ xs
  a : World
  b : World
  call : f x a = .ok y b
  left : List α
  right : List α
  prior : List β
  later : List β
  xs_eq : xs = left ++ x :: right
  ys_eq : ys = prior ++ y :: later
  first : left.mapM f s = .ok prior a
  last : right.mapM f b = .ok later t

private theorem mapped {α β : Type} {f : α → IO β} {xs : List α} {ys : List β}
    {s t : World} {y : β} (run : xs.mapM f s = .ok ys t) (mem : y ∈ ys) :
    Nonempty (MappedWitness f xs ys s t y) := by
  induction xs generalizing s ys with
  | nil =>
    rw [List.mapM_nil] at run
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok run
    contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨z, u, called, rest⟩ := EIO.bind_ok run
    obtain ⟨zs, v, tail, done⟩ := EIO.bind_ok rest
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨⟨x, by simp, s, u, called, [], xs, [], zs, rfl, rfl,
        by rw [List.mapM_nil]; exact EIO.pure_eq _ _, tail⟩⟩
    · obtain ⟨w⟩ := ih tail later
      refine ⟨⟨w.x, List.mem_cons_of_mem _ w.mem, w.a, w.b, w.call, x :: w.left, w.right,
        z :: w.prior, w.later, by simp [w.xs_eq], by simp [w.ys_eq], ?_, w.last⟩⟩
      rw [List.mapM_cons, EIO.bind_of_ok _ called, EIO.bind_of_ok _ w.first]
      exact EIO.pure_eq _ _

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

private theorem row (policy : worker.terminalFailure = some (claimant, .failed))
    (run : worker.recoverBinding journal boundary binding true s =
      .ok (h, .ok (.settled released)) t) :
    worker.TerminalRow journal boundary binding h claimant released s t := by
  unfold recoverBinding at run
  simp only [policy, Option.isSome_some, ↓reduceIte] at run
  obtain ⟨r, u, action, done⟩ := EIO.bind_ok run
  obtain ⟨heq, rfl⟩ := EIO.pure_ok done
  cases heq
  clear run
  have run := EIO.lift_toBaseIO_ok action
  clear action
  split at run
  case isFalse => cases (EIO.pure_ok run).1
  rename_i same
  split at run
  case isFalse => cases (EIO.pure_ok run).1
  rename_i owner
  obtain ⟨seen, a, observed, tail⟩ := EIO.bind_ok run
  refine ⟨rfl, same, owner, seen, a, ?_⟩
  split at tail
  case isFalse =>
    rename_i miss
    obtain ⟨retired, c, read, done⟩ := EIO.bind_ok tail
    split at done
    · rename_i yes
      subst retired
      exact ⟨a, c, observed, by rw [ite_eq_right miss], read, done⟩
    · cases (EIO.pure_ok done).1
  rename_i matchDispatch
  cases configured : boundary.recoverJoinedFailure <;> rw [configured] at tail
  case none => cases (EIO.pure_ok tail).1
  rename_i recover
  obtain ⟨permission, b, got, rest⟩ := EIO.bind_ok tail
  cases permission
  case none => cases (EIO.pure_ok rest).1
  rename_i p
  have read := permission_read got
  simp only [Option.isSome_some, ↓reduceIte] at rest
  obtain ⟨failed, c, positive, result⟩ := EIO.bind_ok rest
  split at result
  case isFalse => cases (EIO.pure_ok result).1
  rename_i yes
  subst failed
  obtain ⟨receipt, d, resolve, finish⟩ := EIO.bind_ok result
  cases receipt <;> try cases (EIO.pure_ok finish).1
  all_goals
    obtain ⟨retired, e, retiredOk, done⟩ := EIO.bind_ok finish
    split at done
    case isFalse => cases (EIO.pure_ok done).1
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
    obtain ⟨heq, rfl⟩ := EIO.pure_ok run
    cases heq
    simp at settled
  rename_i pair
  obtain ⟨journal, boundary⟩ := pair
  obtain ⟨bindings, u, listed, rest⟩ := EIO.bind_ok run
  obtain ⟨outcomes, v, visited, done⟩ := EIO.bind_ok rest
  obtain ⟨heq, rfl⟩ := EIO.pure_ok done
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp] at visited
  obtain ⟨answers, w, scan, found⟩ := EIO.bind_ok visited
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok found
  obtain ⟨mw⟩ := mapped scan (by simpa using settled)
  exact ⟨journal, boundary, bindings, u, rfl, listed, mw.x, by simpa using mw.mem,
    mw.a, mw.b, by simpa using mw.call, mw.left, mw.right, mw.prior, mw.later,
    mw.xs_eq, mw.ys_eq, mw.first, mw.last⟩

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
