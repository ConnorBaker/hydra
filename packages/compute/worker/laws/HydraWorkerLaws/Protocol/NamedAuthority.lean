module

public import HydraWorker.NamedAuthority.Completion
public import HydraWorker.NamedAuthority.Worker
public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraSessions.AuthorityCall
public import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
import all HydraWorker.NamedAuthority.Worker
import all HydraWorker.NamedAuthority.Completion
import all HydraWorker.NamedAuthority
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Observation
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorkerLaws.ExecutionAuthority.Settlement
import all HydraSessions.AuthorityCall

/-!
Direct worker calls to the named reservation authority, replacement cache
rebinding, and unused-retirement histories. The projected endpoints describe
successful delivery at the typed interface; an IO error at the caller supplies
no evidence about whether the service acted.
-/

namespace Hydra.Agent.NamedAuthority
open Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP

variable {route : Route} {call : Call} {worker : Worker UInt64 UInt64 String Output}
  {h : DispatchHandle} {s t : World}

/-- Installing a local admission check preserves the configured claim source. -/
public theorem UsesJournal.withLaunchCheck {source : ClaimSource}
    (uses : UsesJournal worker route call source) (check : DispatchHandle → IO Bool) :
    UsesJournal (worker.withLaunchCheck check) route call source := uses

variable {execute : DispatchHandle → IO Output} {trust : Bool} {source : ClaimSource}

private theorem installed (opened : openWorker route call execute trust source s = .ok worker t) :
    UsesJournal worker route call source ∧ ∀ h, worker.UsesExecutionAt h (route.execution call h) := by
  obtain ⟨_, rfl⟩ := ExecutionAuthority.Worker.openDirectWorker_eq opened; exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩

/-- Opening the worker fixes the claim source in its launch journal. -/
public theorem openWorker_uses_journal (opened : openWorker route call execute trust source s = .ok worker t) :
    UsesJournal worker route call source := (installed opened).1

/-- The direct worker keeps the original handle when constructing the guard. -/
public theorem openWorker_uses_execution
    (opened : openWorker route call execute trust source s = .ok worker t) (h : DispatchHandle) :
    worker.UsesExecutionAt h (route.execution call h) := (installed opened).2 h

/-- Any returned guard receipt for this handle comes from the corresponding
typed resolve call, including the immutable operation and descriptor. The
transport must establish attribution to its configured server. -/
public theorem complete_resolve {classify : Except IO.Error Output → IO (Option Outcome)}
    {decision : Outcome} {receipt : Authorized.ResolveResult}
    (uses : worker.UsesExecutionAt h (route.execution call h))
    (completed : worker.complete h classify s = .ok (.proposed decision (.ok receipt)) t) :
    ∃ u, call route (.resolve h decision) u = .ok receipt t := by
  obtain ⟨_, _, _, u, _, _, _, _, guard⟩ := Worker.complete_proposed completed
  have called := guard.call_at uses
  simp only [Route.execution, and_self, ↓reduceIte] at called
  exact ⟨u, called⟩
end Hydra.Agent.NamedAuthority

namespace Hydra.Protocol.NamedAuthority
open Hydra.Agent Hydra.Agent.NamedAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase)
open Cslib Cslib.StatefulProcesses
open Hydra.WP Std.WP

/-- Both the audience and the complete command are retained across the exchange. -/
public abbrev Request := Route × Command

@[expose] public def answers (call : Call) (s t : World) (q : Request) (r : Response q.2) : Prop :=
  call q.1 q.2 s = .ok r t

variable {call : Call} {s t : World} {q : Request} {r : Response q.2}

/-- Both roles terminate and the worker sees this reply, independently of
the previous service cell. -/
public def Delivered (call : Call) (s t : World) (q : Request) (r : Response q.2) : Prop :=
  AuthorityCall.Delivered (answers call s t) q r

/-- A delivered answer is exactly a normal return of this operation with
the reply type determined by the submitted command. -/
public theorem exchange_iff : Delivered call s t q r ↔ call q.1 q.2 s = .ok r t :=
  AuthorityCall.delivered_iff

open Hydra.Agent.ExecutionAuthority Hydra.Completion

/-- A fresh Start acquired permission through the configured source
between the locked read and the handoff for this exact dispatch. -/
public theorem start_claim {route : Route} {source : ClaimSource} {handle : DispatchHandle}
    {worker : Worker UInt64 UInt64 String Output}
    (uses : UsesJournal worker route call source) (ok : worker.start handle s = .ok .started t) :
    ∃ u v, Delivered call u v (route, .claim handle source) .acquired ∧ worker.Handoff handle s u v t := by
  obtain ⟨journal, ordinary⟩ := uses
  obtain ⟨u, v, acquired, post⟩ := Worker.start_handoff ok (by simp [Worker.Journaled, journal])
  simp [Worker.Acquired, ordinary, journal] at acquired
  exact ⟨u, v, exchange_iff.mpr acquired, post⟩

section
set_option experimental.vcgen true

/-- A claim answered by the configured service passed the route and claimant
checks, then used the exact dispatch and any supplied instance. -/
public theorem served_claim {route submitted : Route} {observe : IO (String × Option String)}
    {ledger : ReservedStore} {direct : Agent.Recovery.DirectJournal}
    {handle : DispatchHandle} {result : Agent.Recovery.Claim} (source : ClaimSource)
    (delivered : Delivered (serve route observe ledger direct) s t (submitted, .claim handle source) result) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u, observe s = .ok (route.history, some route.scope) u ∧
      (match source with | .direct => direct.journal.claim handle | .bound i => direct.claimAt i handle) u = .ok result t := by
  cases source <;>
    { apply Triple.of_ok (exchange_iff.mp delivered); unfold serve Command.handle?; vcgen
      all_goals (simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at *; grind) }

variable {route submitted : Route} {observe : IO (String × Option String)}
  {ledger : ReservedStore} {direct : Agent.Recovery.DirectJournal} {handle : DispatchHandle}

/-- Even a stale decision receipt requires a claim for this full dispatch.
The ledger sees the original decision and assignment immediately after the read. -/
public theorem served_resolve {decision : Outcome} {result : Authorized.ResolveResult}
    (delivered : Delivered (serve route observe ledger direct) s t (submitted, .resolve handle decision) result) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u v p, observe s = .ok (route.history, some route.scope) u ∧
      direct.journal.read handle u = .ok p v ∧ (p = .claimed ∨ p = .retiredClaimed) ∧
      ledger.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision v = .ok result t := by
  apply Triple.of_ok (exchange_iff.mp delivered); unfold serve Command.handle? checkAttempt; vcgen
  all_goals simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, EIO.bind_ok_iff] at *
  all_goals try grind
  rename_i action
  obtain ⟨_, _, ⟨p, _, _, checked⟩, _⟩ := action
  cases p <;> first | exact (EIO.throw_ok_absurd checked).elim | (obtain ⟨_, rfl⟩ := EIO.pure_ok checked; grind)

end

section
variable {worker : Worker UInt64 UInt64 String Output} {h : DispatchHandle}
  {route : Route} {call : Call} {source : ClaimSource} {a b c : World}

/-- In contrast to a fresh worker, this worker already has the exact
dispatch in its cache at the locked read. -/
public def Cached (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle) (s : World) (phase : Phase) : Prop :=
  ∃ a rows b i row, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ findExact rows h = some (i, row) ∧ row.phase = phase

/-- A direct worker settles through this named authority without a managed
terminal sweep. Launch and completion credentials alone leave release unspecified. -/
public def UsesRelease (worker : Worker UInt64 UInt64 String Output) (route : Route) (call : Call) : Prop :=
  worker.release = (fun h => call route (.release h)) ∧ worker.terminalFailure = none

/-- The fresh launch check leaves settlement unchanged. -/
public theorem UsesRelease.withLaunchCheck (uses : UsesRelease worker route call) (check : DispatchHandle → IO Bool) :
    UsesRelease (worker.withLaunchCheck check) route call := uses

/-- A normal release on the locked exact entry installs a settled tombstone
before unlocking. Physical quiescence needs separate evidence. -/
public def SettlementWrite (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle) (s b c t : World) : Prop :=
  ∃ a rows i row written, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ findExact rows h = some (i, row) ∧ row.phase = .quiescent ∧
    let next := rows.replace i { row with phase := .settled }
    findExact next h = some (i, { row with phase := .settled }) ∧
    (set next : Std.AtomicT _ IO Unit) (Mutex.ref worker.entries) c = .ok () written ∧ (worker.entries.mutex.unlock written).state = t

/-- Every write followed a verified read of the quiescent phase for this handle. -/
public theorem SettlementWrite.quiescent {t} (write : SettlementWrite worker h s b c t) : Cached worker h s .quiescent := by
  obtain ⟨_, _, _, _, _, checked, read, found, phase, _⟩ := write
  exact ⟨_, _, _, _, _, checked, read, found, phase⟩

end
end Hydra.Protocol.NamedAuthority

