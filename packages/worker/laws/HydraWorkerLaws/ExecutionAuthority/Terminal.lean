module
public import HydraWorkerLaws.ExecutionAuthority.Retirement
import all HydraWorkerLaws.ExecutionAuthority.Retirement
import HydraFoundation.EST
import all HydraWorker.ExecutionAuthority.Core
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Agent.ExecutionAuthority.Worker
open Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (ManagedJournal ManagedBinding ManagedCursor)
local notation "Token" => ST.Internal.Void IO.RealWorld
local instance : LawfulMonad IO := LawfulMonad.mk' _
  (by
    intro α x
    funext w
    change EST.bind x (fun a => EST.pure a) w = _
    unfold EST.bind; cases x w <;> rfl)
  (by intros; rfl)
  (by
    intro α β γ x f g
    funext w
    change EST.bind (EST.bind x f) g w = EST.bind x (fun a => EST.bind (f a) g) w
    unfold EST.bind; cases x w <;> rfl)

private theorem mapped {α β : Type} {f : α → IO β} {xs : List α} {ys : List β}
    {s t : Token} {y : β} (run : xs.mapM f s = .ok ys t) (mem : y ∈ ys) :
    ∃ x ∈ xs, ∃ a b, f x a = .ok y b ∧ ∃ left right prior later,
      xs = left ++ x :: right ∧ ys = prior ++ y :: later ∧
      left.mapM f s = .ok prior a ∧ right.mapM f b = .ok later t := by
  induction xs generalizing s ys with
  | nil =>
    rw [List.mapM_nil] at run
    cases run
    contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨z, u, called, rest⟩ := EST.bind_ok.mp run
    obtain ⟨zs, v, tail, done⟩ := EST.bind_ok.mp rest
    cases done
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨x, by simp, _, _, called, [], xs, [], zs, rfl, rfl, by rw [List.mapM_nil]; rfl, tail⟩
    · obtain ⟨row, found, a, b, call, left, right, prior, after, rows, replies, first, last⟩ := ih tail later
      refine ⟨row, List.mem_cons_of_mem _ found, a, b, call, x :: left, right, z :: prior,
        after, by simp [rows], by simp [replies], ?_, last⟩
      rw [List.mapM_cons]
      exact EST.bind_ok.mpr ⟨_, _, called, EST.bind_ok.mpr ⟨_, _, first, rfl⟩⟩

variable {Output : Type} {worker : Worker UInt64 UInt64 String Output}
    {journal : ManagedJournal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {binding : ManagedBinding UInt64 UInt64 String}
    {claimant : UInt64} {released : Bool} {h : DispatchHandle} {s t : Token}

private theorem caught_ok {α : Type} {x : IO α} {y : α}
    (run : (liftM x.toBaseIO : IO _) s = .ok (.ok y) t) : x s = .ok y t := by
  change BaseIO.toEIO x.toBaseIO s = _ at run
  unfold BaseIO.toEIO EIO.toBaseIO at run
  cases h : x s <;> rw [h] at run <;> cases run
  rfl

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
  obtain ⟨r, u, action, done⟩ := EST.bind_ok.mp run
  cases done
  clear run
  have run := caught_ok action
  clear action
  split at run
  case isFalse => cases run
  rename_i same
  split at run
  case isFalse => cases run
  rename_i owner
  obtain ⟨seen, a, observed, tail⟩ := EST.bind_ok.mp run
  refine ⟨rfl, same, owner, seen, a, ?_⟩
  split at tail
  case isFalse =>
    rename_i miss
    obtain ⟨retired, c, read, done⟩ := EST.bind_ok.mp tail
    split at done
    · rename_i yes
      subst retired
      exact ⟨a, c, observed, by rw [ite_eq_right miss], read, done⟩
    · cases done
  rename_i matchDispatch
  cases configured : boundary.recoverJoinedFailure <;> rw [configured] at tail
  case none => cases tail
  rename_i recover
  obtain ⟨permission, b, got, rest⟩ := EST.bind_ok.mp tail
  cases permission
  case none => cases rest
  rename_i p
  have read := permission_read got
  simp only [Option.isSome_some, ↓reduceIte] at rest
  obtain ⟨failed, c, positive, result⟩ := EST.bind_ok.mp rest
  split at result
  case isFalse => cases result
  rename_i yes
  subst failed
  obtain ⟨receipt, d, resolve, finish⟩ := EST.bind_ok.mp result
  cases receipt <;> try cases finish
  all_goals
    obtain ⟨retired, e, retiredOk, done⟩ := EST.bind_ok.mp finish
    split at done
    case isFalse => cases done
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
  case none => cases run; simp at settled
  rename_i pair
  obtain ⟨journal, boundary⟩ := pair
  obtain ⟨bindings, u, listed, rest⟩ := EST.bind_ok.mp run
  obtain ⟨outcomes, v, visited, done⟩ := EST.bind_ok.mp rest
  cases done
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp] at visited
  obtain ⟨answers, w, scan, found⟩ := EST.bind_ok.mp visited
  cases found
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
