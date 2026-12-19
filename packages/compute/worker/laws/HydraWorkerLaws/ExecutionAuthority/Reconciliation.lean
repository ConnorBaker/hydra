module

import HydraWorkerSession.Protocol.WorkerControl
public import HydraWorkerLaws.ExecutionAuthority.Settlement
import all HydraWorkerLaws.ExecutionAuthority.Settlement
import all HydraWorkerLaws.ExecutionAuthority.Terminal
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorkerSession.Protocol.WorkerControl
import all HydraAuthority.WorkerExecution
import HydraFoundationProof.WP
import HydraFoundationProof.Mutex

namespace Hydra.Agent.ExecutionAuthority.Worker
open Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (ManagedJournal ManagedBinding ManagedCursor ExecutionIdentity)
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Output Decision : Type}
  {worker : Worker UInt64 UInt64 String Output Decision}
  {journal : ManagedJournal UInt64 UInt64 String}
  {boundary : ManagedExecution UInt64 UInt64 String Output}
  {binding : ManagedBinding UInt64 UInt64 String}
  {h : DispatchHandle} {s t u v : Token} {release : DispatchHandle → IO Bool}

/-- A positive sweep row on the worker without a terminal failure policy.
The callback starts at the cache read's successor token under the lock.
The confirmation result itself need not establish whole-attempt closure. -/
public def Reconciled (worker : Worker UInt64 UInt64 String Output Decision)
    (release : DispatchHandle → IO Bool) (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output)
    (binding : ManagedBinding UInt64 UInt64 String) (h : DispatchHandle) (s t u v : Token) : Prop :=
  h = ⟨binding.key, binding.dispatch⟩ ∧ binding.occurrence = (boundary.identity h).occurrence ∧
  release h u = .ok true v ∧
  ∃ ready attached phase confirm verified rows,
    (journal.retireUnsettled h.key h.dispatch (boundary.identity h) s = .ok true ready ∨
      ∃ earlier recover,
        journal.retireUnsettled h.key h.dispatch (boundary.identity h) s = .ok false earlier ∧
        boundary.recoverJoinedFailure = some recover ∧
        recover (boundary.identity h) h earlier = .ok true ready) ∧
    worker.bind h ready = .ok .bound attached ∧
    worker.confirmQuiescence h attached = .ok phase confirm ∧
    worker.settle h confirm = .ok (.settled true) t ∧
    worker.SettlementEffect h true confirm t ∧
    worker.verify (worker.entries.mutex.lock confirm).state = .ok () verified ∧
    ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) verified = ⟨rows, u⟩

private theorem finish (policy : worker.terminalFailure = none) (rel : worker.release = release)
    (done : worker.finishRetirement h s = .ok (.settled true) t) :
    ∃ u v, release h u = .ok true v ∧ ∃ attached phase confirm verified rows,
      worker.bind h s = .ok .bound attached ∧
      worker.confirmQuiescence h attached = .ok phase confirm ∧
      worker.settle h confirm = .ok (.settled true) t ∧
      worker.SettlementEffect h true confirm t ∧
      worker.verify (worker.entries.mutex.lock confirm).state = .ok () verified ∧
      ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) verified = ⟨rows, u⟩ := by
  unfold finishRetirement at done
  obtain ⟨answer, a, boundAt, tail⟩ := eio_bind_ok done
  split at tail
  case isFalse => cases (eio_pure_ok tail).1
  rename_i yes
  subst answer
  obtain ⟨_, b, check, settled⟩ := eio_bind_ok tail
  obtain ⟨phase, c, observed, done⟩ := eio_bind_ok check
  obtain ⟨rfl, hc⟩ := eio_pure_ok done
  subst c
  have effect := settlement_effect settled
  obtain ⟨verified, rows, read, _, _, pin, get, _, cached | write⟩ := effect
  · cases cached.2.1
  obtain ⟨_, u, v, _, gate, call, _⟩ := write
  rcases gate with ⟨_, rfl⟩ | ⟨_, _, _, _, configured, _⟩
  · exact ⟨_, v, rel ▸ call, a, phase, b, verified, rows, boundAt, observed, settled,
      settlement_effect settled, pin, get⟩
  · simp [policy] at configured

private theorem reconcile_row (policy : worker.terminalFailure = none) (rel : worker.release = release)
    (run : worker.recoverBinding journal boundary binding true s = .ok (h, .ok (.settled true)) t) :
    ∃ u v, worker.Reconciled release journal boundary binding h s t u v := by
  unfold recoverBinding at run
  simp only [policy, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, _, action, done⟩ := eio_bind_ok run
  obtain ⟨heq, rfl⟩ := eio_pure_ok done
  cases heq
  clear run
  have run := EIO.lift_toBaseIO_ok action
  clear action
  split at run
  case isFalse => cases (eio_pure_ok run).1
  rename_i same
  obtain ⟨answer, x, retire, rest⟩ := eio_bind_ok run
  split at rest
  · rename_i yes
    subst answer
    obtain ⟨u, v, call, a, p, b, c, rows, tail⟩ := finish policy rel rest
    exact ⟨u, v, rfl, same, call, x, a, p, b, c, rows, .inl retire, tail⟩
  · rename_i no
    have refused : answer = false := by cases answer <;> simp_all
    subst answer
    cases configured : boundary.recoverJoinedFailure <;> rw [configured] at rest
    case none => cases (eio_pure_ok rest).1
    rename_i recover
    obtain ⟨recovered, y, joined, done⟩ := eio_bind_ok rest
    split at done
    case isFalse => cases (eio_pure_ok done).1
    rename_i yes
    subst recovered
    obtain ⟨u, v, call, a, p, b, c, rows, tail⟩ := finish policy rel done
    exact ⟨u, v, rfl, same, call, y, a, p, b, c, rows, .inr ⟨x, recover, retire, configured, joined⟩, tail⟩

/-- A row's position in this successful page. The scan consumes the inventory
in order, including the calls before and after the reported release. -/
public def PagePosition (worker : Worker UInt64 UInt64 String Output Decision)
    (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output)
    (bindings : Array (ManagedBinding UInt64 UInt64 String))
    (results : Array (DispatchHandle × Except IO.Error Settlement))
    (member : ManagedBinding UInt64 UInt64 String) (h : DispatchHandle)
    (read a b t : Token) : Prop :=
  let visit := fun row => worker.recoverBinding journal boundary row true
  visit member a = .ok (h, .ok (.settled true)) b ∧
    ∃ left right prior later,
      bindings.toList = left ++ member :: right ∧
      results.toList = prior ++ (h, .ok (.settled true)) :: later ∧
      left.mapM visit read = .ok prior a ∧ right.mapM visit b = .ok later t

/-- Invert the opened worker's sweep through the selected journal, exact
inventory member, matched occurrence and verified positive release callback. -/
public theorem reconciled_page {lineage execution launches check}
    {after next : Option ManagedCursor} {limit : Nat} {results} {initial openedAt : Token}
    (opened : openManagedWorkerAt lineage execution release launches boundary initial = .ok worker openedAt)
    (run : (worker.withLaunchCheck check).reconcileManagedPage after limit s = .ok (next, results) t)
    (settled : (h, .ok (.settled true)) ∈ results) :
    ∃ journal bindings read, launches.managed = some journal ∧
      journal.unsettled boundary.scope { after, limit := some limit } s = .ok bindings read ∧
      ∃ member ∈ bindings, ∃ a b u v,
        (worker.withLaunchCheck check).PagePosition journal boundary bindings results member h read a b t ∧
        (worker.withLaunchCheck check).Reconciled release journal boundary member h a b u v := by
  obtain ⟨journal, selected, bindings, read, managed, listed, member, mem, a, b, called⟩ :=
    page_binding run settled
  unfold openManagedWorkerAt at opened
  obtain ⟨_, _, _, rest⟩ := eio_bind_ok opened
  cases found : launches.managed <;> rw [found] at rest
  case none => exact False.elim (eio_throw_absurd rest)
  obtain ⟨_, _, _, post⟩ := eio_bind_ok rest
  obtain ⟨_, _, _, done⟩ := eio_bind_ok post
  obtain ⟨rfl, rfl⟩ := eio_pure_ok done
  cases managed
  obtain ⟨u, v, recovered⟩ := reconcile_row (release := release) rfl rfl called.1
  exact ⟨_, bindings, read, rfl, listed, member, mem, a, b, u, v, called, recovered⟩

open Hydra.Protocol.WorkerControl.Managed

private theorem retained_suffix {A O : Type} {owner : Binding A O}
    {required : Set O} {closed : Quiescence A O → Prop}
    {first last : State A O} {labels} {e : Quiescence A O}
    (tail : (session owner required closed).MTr first labels last)
    (settled : first.retained = .settled e) :
    last.retained = .settled e ∧ .settlement (.settled true) ∉ labels := by
  induction tail with
  | refl => exact ⟨settled, by simp⟩
  | @stepL before label middle _ _ step _ ih =>
    have one : middle.retained = .settled e ∧ label ≠ .settlement (.settled true) := by
      cases step <;> simp_all
    exact ⟨(ih one.1).1, by simp [(ih one.1).2, Ne.symm one.2]⟩

/-- Match the extracted callback to the receipt of this invocation in the
ordered recovery session. Every subsequent finite trace keeps its exact
evidence, even through attachment loss, and excludes a fresh start or release. -/
public theorem Reconciled.retained
    {epoch : Nat} {required : Set ExecutionIdentity} {closed : Quiescence DispatchHandle ExecutionIdentity → Prop}
    {before after last : State DispatchHandle ExecutionIdentity} {earlier later}
    (row : worker.Reconciled release journal boundary binding h s t u v)
    (history : (session ⟨h, boundary.identity h, epoch⟩ required closed).MTr .initial earlier before)
    (paired : ∀ released, release h u = .ok released v →
      (session ⟨h, boundary.identity h, epoch⟩ required closed).Tr
      before (.settlement (.settled released)) after)
    (suffix : (session ⟨h, boundary.identity h, epoch⟩ required closed).MTr after later last) :
    ∃ e : Quiescence DispatchHandle ExecutionIdentity,
      e.Exact ⟨h, boundary.identity h, epoch⟩ required (closed e) ∧
      last.retained = .settled e ∧ .settlement (.settled true) ∉ later ∧ .start .started ∉ later := by
  have actual := paired true row.2.2.1
  have through := Cslib.LTS.MTr.stepR _ history actual
  cases actual
  obtain ⟨e, found, eligible⟩ := settlement_requires_exact_evidence through
    (by simp [Retained.phase, Hydra.WorkerExecution.Phase.holds])
  cases Option.some.inj found
  obtain ⟨kept, once⟩ := retained_suffix suffix rfl
  exact ⟨_, eligible, kept, once, (consumed_never_rearms suffix).2⟩

end Hydra.Agent.ExecutionAuthority.Worker
