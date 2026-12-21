module

public import HydraWorker.NamedAuthority.Completion
public import HydraWorker.NamedAuthority.Worker
public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerLaws.ExecutionAuthority.Caches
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
import all HydraWorkerLaws.ExecutionAuthority.Caches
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
    ∃ u, call route (.resolve h decision) u = .ok (.resolve receipt) t := by
  obtain ⟨_, _, _, u, _, _, _, _, guard⟩ := Worker.complete_proposed completed
  have called := guard.call_at uses
  change id _; apply Triple.of_ok called; simp only [Route.execution, and_self, ↓reduceIte]
  set_option experimental.vcgen true in (vcgen; simp_all)
  exact ⟨_, ‹_›⟩
end Hydra.Agent.NamedAuthority

namespace Hydra.Protocol.NamedAuthority
open Hydra.Agent Hydra.Agent.NamedAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase)
open Cslib Cslib.StatefulProcesses
open Hydra.WP Std.WP

/-- Both the audience and the complete command are retained across the exchange. -/
public abbrev Request := Route × Command

/-- Values exchanged by the worker and capacity service. -/
public abbrev Value := AuthorityCall.Value Request Reply

/-- Synchronous communications of the two projected roles. -/
public abbrev Label := Cfg.TrLabel.{0} AuthorityCall.Role Empty

@[expose] public def answers (call : Call) (s t : World) (q : Request) (r : Reply) : Prop :=
  call q.1 q.2 s = .ok r t ∧ q.2.accepts r

/-- Project the shared request and reply choreography at one IO boundary. -/
public abbrev network : LTS (AuthorityCall.Configuration Request Reply) Label :=
  AuthorityCall.serviceLts

variable {call : Call} {s t : World} {q : Request} {r : Reply}

/-- Invert every terminated run. The worker received a matching answer and
the service cell holds the complete request, even on refusal. -/
public theorem completed_trace {events : List Label} {old : Value} {final}
    (run : network.MTr (AuthorityCall.initial (answers call s t) q old) events final)
    (done : ∀ role, final.net role = .nil) :
    ∃ r, events = [.com .client .service (.request q : Value), .com .service .client (.response q r : Value)] ∧
      final.store .client () = .response q r ∧ final.store .service () = .request q ∧
      call q.1 q.2 s = .ok r t ∧ q.2.accepts r :=
  AuthorityCall.service_completed_trace (answers := answers call s t) run done

/-- Both roles terminate and the worker sees this reply, independently of
the previous service cell. -/
public def Delivered (call : Call) (s t : World) (q : Request) (r : Reply) : Prop :=
  ∀ old : Value, ∃ events final, network.MTr (AuthorityCall.initial (answers call s t) q old) events final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response q r

/-- A delivered answer is exactly a normal return of this operation with
the matching reply constructor. -/
public theorem exchange_iff : Delivered call s t q r ↔ call q.1 q.2 s = .ok r t ∧ q.2.accepts r := by
  constructor
  · intro delivered; obtain ⟨_, _, run, done, heard⟩ := delivered (.request q)
    obtain ⟨_, _, stored, _, returned⟩ := completed_trace run done; cases stored.symm.trans heard; exact returned
  · intro returned old; obtain ⟨final, run, heard, done⟩ :=
      AuthorityCall.service_trace (answers := answers call s t) (request := q) (reply := r) returned old
    exact ⟨_, final, run, done, heard⟩

/-- The worker's launch journal returns each claim outcome exactly when
the corresponding response can be delivered for this dispatch and claim source. -/
public theorem claim_iff (route : Route) (handle : DispatchHandle) (result : Agent.Recovery.Claim)
    (source : ClaimSource := .direct) :
    (route.journal call source).claim handle.key handle.dispatch s = .ok result t ↔
      Delivered call s t (route, source.command handle) (.claim result) := by
  rw [exchange_iff]; simp only [Route.journal, EIO.bind_ok_iff]
  constructor
  · rintro ⟨reply, _, hcall, hres⟩
    cases reply
    case claim => obtain ⟨rfl, rfl⟩ := EIO.pure_ok hres; exact ⟨hcall, by cases source <;> rfl⟩
    all_goals exact (EIO.throw_ok_absurd hres).elim
  · rintro ⟨hcall, _⟩; exact ⟨.claim result, t, hcall, EIO.pure_eq _ _⟩

open Hydra.Agent.ExecutionAuthority Hydra.Completion

/-- A fresh Start acquired permission through the configured source
between the locked read and the handoff for this exact dispatch. -/
public theorem start_claim {route : Route} {source : ClaimSource} {handle : DispatchHandle}
    {worker : Worker UInt64 UInt64 String Output}
    (uses : UsesJournal worker route call source) (ok : worker.start handle s = .ok .started t) :
    ∃ u v, Delivered call u v (route, source.command handle) (.claim .acquired) ∧ worker.Handoff handle s u v t := by
  obtain ⟨journal, ordinary⟩ := uses
  obtain ⟨u, v, acquired, post⟩ := Worker.start_handoff ok (by simp [Worker.Journaled, journal])
  simp [Worker.Acquired, ordinary, journal] at acquired
  exact ⟨u, v, (claim_iff route handle _ source).mp acquired, post⟩

/-- A single held permission, with no competing changes. Only the claim
request for this example is submitted to the authority. -/
public def claimOnce (used : Bool) (_ : Request) : Reply × Bool :=
  (.claim (if used then .alreadyClaimed else .acquired), true)

/-- The first claim commits and its reply is lost. Retrying the exact
request returns no permission. A transport replaying the earlier reply
instead would make the worker's journal report acquisition. -/
public theorem lost_claim (route : Route) (handle : DispatchHandle) (s : World)
    (source : ClaimSource := .direct) :
    let q : Request := (route, source.command handle)
    let replay : Call := fun _ _ => pure (claimOnce false q).1
    let retry : Call := fun _ _ => pure (claimOnce true q).1
    (∃ events : List (Option (AuthorityCall.Event Request Reply)),
      events.filterMap id = [.call q, .cut q, .call q, .response q (.claim .alreadyClaimed)] ∧
      (AuthorityCall.network claimOnce q Eq).MTr (false, .ready) events (true, .answered (.claim .alreadyClaimed))) ∧
    (route.journal retry source).claim handle.key handle.dispatch s = .ok .alreadyClaimed s ∧
    (route.journal replay source).claim handle.key handle.dispatch s = .ok .acquired s :=
  ⟨AuthorityCall.recovered_reply_trace (perform := claimOnce) (request := (route, source.command handle))
      (advance := Eq) false true true (.claim .acquired) (.claim .alreadyClaimed) rfl rfl rfl,
    (claim_iff route handle _ source).mpr (exchange_iff.mpr ⟨EIO.pure_eq _ _, by cases source <;> rfl⟩),
    (claim_iff route handle _ source).mpr (exchange_iff.mpr ⟨EIO.pure_eq _ _, by cases source <;> rfl⟩)⟩

section
set_option experimental.vcgen true

/-- A claim answered by the configured service passed the route and claimant
checks, then used the exact dispatch and any supplied instance. -/
public theorem served_claim {route submitted : Route} {observe : IO (String × Option String)}
    {ledger : ReservedStore} {direct : Agent.Recovery.DirectJournal}
    {handle : DispatchHandle} {result : Agent.Recovery.Claim} (source : ClaimSource)
    (delivered : Delivered (serve route observe ledger direct) s t (submitted, source.command handle) (.claim result)) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u, observe s = .ok (route.history, some route.scope) u ∧
      (match source with | .direct => direct.journal.claim handle.key handle.dispatch | .bound i => direct.claimAt i handle.key handle.dispatch) u = .ok result t := by
  cases source <;>
    { apply Triple.of_ok (exchange_iff.mp delivered).1; unfold serve ClaimSource.command Command.handle?; vcgen
      all_goals (simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, Reply.claim.injEq] at *; grind) }

variable {route submitted : Route} {observe : IO (String × Option String)}
  {ledger : ReservedStore} {direct : Agent.Recovery.DirectJournal} {handle : DispatchHandle}

/-- Even a stale decision receipt requires a claim for this full dispatch.
The ledger sees the original decision and assignment immediately after the read. -/
public theorem served_resolve {decision : Outcome} {result : Authorized.ResolveResult}
    (delivered : Delivered (serve route observe ledger direct) s t (submitted, .resolve handle decision) (.resolve result)) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u v p, observe s = .ok (route.history, some route.scope) u ∧
      direct.journal.read handle.key handle.dispatch u = .ok p v ∧ (p = .claimed ∨ p = .retiredClaimed) ∧
      ledger.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision v = .ok result t := by
  apply Triple.of_ok (exchange_iff.mp delivered).1; unfold serve Command.handle? checkAttempt; vcgen
  all_goals (simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, Reply.resolve.injEq] at *; grind)

end

section
variable {worker : Worker UInt64 UInt64 String Output} {h : DispatchHandle}
  {route : Route} {call : Call} {source : ClaimSource} {a b c : World}
section
set_option experimental.vcgen true

/-- Verification succeeded under the mutex. The locked read had no
entry at this request generation and assignment. -/
public def Uncached (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle) (s b : World) : Prop :=
  ∃ a rows, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ findEntry rows h = none

/-- In contrast to a fresh worker, this worker already has the exact
dispatch in its cache at the locked read. -/
public def Cached (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle) (s : World) (phase : Phase) : Prop :=
  ∃ a rows b i row, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ findEntry rows h = some (i, row) ∧
    row.handle = h ∧ row.phase = phase

/-- A direct worker settles through this named authority without a managed
terminal sweep. Launch and completion credentials alone leave release unspecified. -/
public def UsesRelease (worker : Worker UInt64 UInt64 String Output) (route : Route) (call : Call) : Prop :=
  worker.release = route.release call ∧ worker.terminalFailure = none

/-- The fresh launch check leaves settlement unchanged. -/
public theorem UsesRelease.withLaunchCheck (uses : UsesRelease worker route call) (check : DispatchHandle → IO Bool) :
    UsesRelease (worker.withLaunchCheck check) route call := uses

/-- A normal release on the locked exact entry installs a settled tombstone
before unlocking. Physical quiescence needs separate evidence. -/
public def SettlementWrite (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle) (s b c t : World) : Prop :=
  ∃ a rows i row written, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ findExact rows h = some (i, row) ∧ row.phase = .quiescent ∧
    let next := rows.set! i { row with phase := .settled }
    findExact next h = some (i, { row with phase := .settled }) ∧
    (set next : Std.AtomicT _ IO Unit) (Mutex.ref worker.entries) c = .ok () written ∧ (worker.entries.mutex.unlock written).state = t

private theorem cached_exact {rows : Array (Entry UInt64 UInt64 String Output)} {i row phase}
    (checked : worker.verify (worker.entries.mutex.lock s).state = .ok () a)
    (read : ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩)
    (found : findExact rows h = some (i, row)) (observed : row.phase = phase) : Cached worker h s phase := by
  simp only [findExact, Option.filter_eq_some_iff, decide_eq_true_eq] at found; exact ⟨a, rows, b, i, row, checked, read, found.1, found.2, observed⟩

/-- Every write followed a verified read of the quiescent phase for this handle. -/
public theorem SettlementWrite.quiescent {t} (write : SettlementWrite worker h s b c t) : Cached worker h s .quiescent := by
  obtain ⟨_, _, _, _, _, checked, read, found, phase, _⟩ := write; exact cached_exact checked read found phase

end
end
end Hydra.Protocol.NamedAuthority

namespace Hydra.Protocol.NamedAuthority.Unused
open Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionAuthority.Caches
open Hydra.Agent.Recovery (Permission)
open Hydra.Agent.NamedAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase StartResult)
open Hydra.WP

variable {Output Decision ι : Type} {workers : ι → Worker UInt64 UInt64 String Output Decision}
  {events : ι → Event} {o : WorkerControl.Scoped.Origin} {n : Nat}

/-- The second retention law. A retirement of an unused permission
survives every subsequent effect, including the release of the hold. -/
public def RetainsUnused (permission : Nat → Permission) : Prop :=
  ∀ k, permission k = .retiredUnused → permission (k + 1) = .retiredUnused

end Hydra.Protocol.NamedAuthority.Unused

