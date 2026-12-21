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

/-- An error cannot justify any completed answer at any output token.
The worker can still observe a cut while waiting. -/
public theorem error_cut {e : IO.Error} (failed : call q.1 q.2 s = .error e t) :
    (∀ u r, ¬ Delivered call s u q r) ∧
    (AuthorityCall.caller q (fun r => ∃ u, Delivered call s u q r)).MTr .ready [.call q, .cut q] .uncertain :=
  ⟨fun _ _ d => (by cases failed.symm.trans (exchange_iff.mp d).1), .stepL ⟨.request, rfl⟩ (.stepL ⟨.transportCut, rfl⟩ .refl)⟩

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

/-- The typed reply alone cannot attest the instance. A call ignoring the
request reports acquisition even to two distinct worker instances. -/
public theorem blind_claim (route : Route) (h : DispatchHandle) (s : World)
    {i j : Agent.WorkerInstance} (different : i ≠ j) :
    let blind : Call := fun _ _ => pure (.claim .acquired)
    Command.claimAt h i ≠ Command.claimAt h j ∧
    (route.journal blind (.bound i)).claim h.key h.dispatch s = .ok .acquired s ∧
    (route.journal blind (.bound j)).claim h.key h.dispatch s = .ok .acquired s :=
  ⟨by simp [different], (claim_iff route h _ (.bound i)).mpr (exchange_iff.mpr ⟨EIO.pure_eq _ _, rfl⟩),
    (claim_iff route h _ (.bound j)).mpr (exchange_iff.mpr ⟨EIO.pure_eq _ _, rfl⟩)⟩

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

/-- A release can also follow unused retirement. For a used permission,
whole-attempt quiescence remains the caller's responsibility. -/
public theorem served_release {result : Bool}
    (delivered : Delivered (serve route observe ledger direct) s t (submitted, .release handle) (.release result)) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u v p, observe s = .ok (route.history, some route.scope) u ∧
      direct.journal.read handle.key handle.dispatch u = .ok p v ∧ (p = .claimed ∨ p = .retiredClaimed ∨ p = .retiredUnused) ∧
      ledger.release handle.key handle.dispatch.assignment v = .ok result t := by
  apply Triple.of_ok (exchange_iff.mp delivered).1; unfold serve Command.handle? checkAttempt; vcgen
  all_goals (simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, Reply.release.injEq] at *; grind)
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

private theorem permission_read {p : Recovery.Permission}
    (reply : Delivered call b c (route, .permission h) (.permission p)) (source : ClaimSource) :
    (route.journal call source).read h.key h.dispatch b = .ok p c := by
  simp only [Route.journal, EIO.bind_of_ok _ (exchange_iff.mp reply).1]; exact EIO.pure_eq _ _

private theorem current_read {current : Bool} (reply : Delivered call b c (route, .current h) (.current current)) :
    (route.execution call h).dispatch h.key b = .ok (if current then some h.dispatch else none) c := by
  simp only [Route.execution, ↓reduceIte, EIO.bind_of_ok _ (exchange_iff.mp reply).1]; exact EIO.pure_eq _ _

/-- On a cache miss, replay the direct worker's Bind from the permission
reply. Only the unrecorded case requires a separate current-dispatch reply. -/
public theorem bind_uncached {p : Recovery.Permission}
    (uses : UsesJournal worker route call source)
    (authority : worker.UsesExecutionAt h (route.execution call h))
    (fresh : Uncached worker h s b)
    (reply : Delivered call b c (route, .permission h) (.permission p)) :
    match p with
    | .unrecorded =>
      ∀ (current : Bool) d, Delivered call c d (route, .current h) (.current current) →
        if current then ∃ t, worker.bind h s = .ok .bound t ∧ worker.Attachment h s t true .pending
        else ∃ t, worker.bind h s = .ok .unavailable t
    | .retiredUnused => ∃ t, worker.bind h s = .ok .bound t ∧ worker.Attachment h s t true .quiescent
    | .claimed | .retiredClaimed | .unknown => ∃ t, worker.bind h s = .ok .unavailable t := by
  obtain ⟨journal, ordinary⟩ := uses; obtain ⟨a, rows, checked, read, miss⟩ := fresh
  unfold Worker.UsesExecutionAt at authority
  have verified : (liftM worker.verify : Std.AtomicT _ IO Unit) (Mutex.ref worker.entries)
      (worker.entries.mutex.lock s).state = .ok () a := by rw [AtomicT.lift_EIO_eq]; exact checked
  have perm : (Option.mapM (fun j => liftM (j.read h.key h.dispatch)) (some (route.journal call source)) :
      Std.AtomicT _ IO (Option Recovery.Permission)) (Mutex.ref worker.entries) b = .ok (some p) c :=
    AtomicT.some_mapM_lift_EIO_of_ok (permission_read reply source)
  simp only [Worker.bind, Mutex.atomically_eq, AtomicT.bind_of_ok _ verified,
    AtomicT.bind_of_ok _ (AtomicT.get_EIO_of_mk read), miss, journal, ordinary, authority,
    AtomicT.bind_of_ok _ perm]
  have attach : ∀ {u p'} (hp : p' = .pending ∨ p' = .active ∨ p' = .quiescent),
      worker.Attachment h s (worker.entries.mutex.unlock
        (ST.Ref.set (m := BaseIO) (Mutex.ref worker.entries) (rows.push ⟨h, p', none⟩) u).state).state true p' :=
    fun hp => ⟨a, rows, b, _, checked, read, rfl, by rw [miss]; exact ⟨rfl, hp, _, AtomicT.set_EIO_eq _ _ _⟩⟩
  cases p with
  | unknown | claimed | retiredClaimed => simp only [AtomicT.pure_bind_eq]; exact ⟨_, by rw [AtomicT.pure_eq]⟩
  | retiredUnused =>
    simp only [AtomicT.pure_bind_eq, AtomicT.bind_of_ok _ (AtomicT.set_EIO_eq _ _ _)]
    exact ⟨_, by rw [AtomicT.pure_eq], attach (.inr (.inr rfl))⟩
  | unrecorded =>
    intro current d heard
    have result : (liftM ((route.execution call h).dispatch h.key) : Std.AtomicT _ IO _)
        (Mutex.ref worker.entries) c = .ok (if current then some h.dispatch else none) d := by
      rw [AtomicT.lift_EIO_eq]; exact current_read heard
    cases current <;> simp only [AtomicT.bind_of_ok _ result, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, AtomicT.pure_bind_eq]
    · exact ⟨_, by rw [AtomicT.pure_eq]⟩
    · simp only [AtomicT.bind_of_ok _ (AtomicT.set_EIO_eq _ _ _)]; exact ⟨_, by rw [AtomicT.pure_eq], attach (.inl rfl)⟩

/-- In contrast to a fresh worker, this worker already has the exact
dispatch in its cache at the locked read. -/
public def Cached (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle) (s : World) (phase : Phase) : Prop :=
  ∃ a rows b i row, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ findEntry rows h = some (i, row) ∧
    row.handle = h ∧ row.phase = phase

/-- An exact cache hit binds the existing phase without needing either a
permission read or a current-dispatch observation. -/
public theorem bind_cached {phase : Phase} (cached : Cached worker h s phase) :
    ∃ t, worker.bind h s = .ok .bound t ∧ worker.Attachment h s t false phase := by
  obtain ⟨a, rows, b, i, row, checked, read, found, same, phase⟩ := cached
  refine ⟨(worker.entries.mutex.unlock b).state, ?_, a, rows, b, b, checked, read, rfl, by rw [found]; exact ⟨rfl, same, phase, rfl⟩⟩
  apply Triple.ok_of; unfold Worker.bind; vcgen
  all_goals cases checked.symm.trans (‹worker.verify _ = .ok () _›); cases read.symm.trans (‹((Mutex.ref worker.entries).get : BaseIO _) _ = _›); simp_all

/-- A direct worker settles through this named authority without a managed
terminal sweep. Launch and completion credentials alone leave release unspecified. -/
public def UsesRelease (worker : Worker UInt64 UInt64 String Output) (route : Route) (call : Call) : Prop :=
  worker.release = route.release call ∧ worker.terminalFailure = none

/-- Opening the direct worker installs the full dispatch release adapter. -/
public theorem openWorker_uses_release {execute trust}
    (opened : Agent.NamedAuthority.openWorker route call execute trust source s = .ok worker a) :
    UsesRelease worker route call := by
  obtain ⟨_, rfl⟩ := Agent.ExecutionAuthority.Worker.openDirectWorker_eq opened; exact ⟨rfl, rfl⟩

/-- The fresh launch check leaves settlement unchanged. -/
public theorem UsesRelease.withLaunchCheck (uses : UsesRelease worker route call) (check : DispatchHandle → IO Bool) :
    UsesRelease (worker.withLaunchCheck check) route call := uses

/-- A retry reading the settled tombstone finishes after the verified cache read. -/
public theorem settle_cached (cached : Cached worker h s .settled) : ∃ t, worker.settle h s = .ok (.settled false) t := by
  obtain ⟨a, rows, b, i, row, checked, read, found, _, phase⟩ := cached
  refine ⟨(worker.entries.mutex.unlock b).state, ?_⟩; apply Triple.ok_of; unfold Worker.settle; vcgen
  all_goals cases checked.symm.trans (‹worker.verify _ = .ok () _›); cases read.symm.trans (‹((Mutex.ref worker.entries).get : BaseIO _) _ = _›); simp_all [findExact, Option.filter_some]
  grind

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

/-- Even a negative release reply installs a tombstone. A negative settlement
can also arise from a tombstone already present at the locked read. -/
public theorem settle_cases {t result} (uses : UsesRelease worker route call) (ok : worker.settle h s = .ok (.settled result) t) :
    (result = false ∧ Cached worker h s .settled) ∨ ∃ b c, Delivered call b c (route, .release h) (.release result) ∧
      SettlementWrite worker h s b c t := by
  obtain ⟨a, rows, b, i, row, checked, read, found, ⟨phase, rfl, unlock, _⟩ | ⟨phase, u, v, written, gate, rel, post, setEq, unlock, _⟩⟩ :=
    Worker.settlement_effect ok
  · exact .inl ⟨rfl, cached_exact checked read found phase⟩
  · rcases gate with ⟨_, rfl⟩ | ⟨_, _, _, _, cfg, _⟩
    · rw [uses.1] at rel; obtain ⟨reply, _, ran, ret⟩ := EIO.bind_ok rel
      cases reply <;> try exact (EIO.throw_ok_absurd ret).elim
      obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok ret
      exact .inr ⟨b, _, exchange_iff.mpr ⟨ran, rfl⟩, a, rows, i, row, written, checked, read, found, phase, post, setEq, unlock⟩
    · simp [uses.2] at cfg

end
/-- Only a delivered positive release for this exact dispatch can produce a
positive settlement. The worker writes the settled phase before returning. -/
public theorem settle_release {t} (uses : UsesRelease worker route call)
    (ok : worker.settle h s = .ok (.settled true) t) :
    ∃ b c, Delivered call b c (route, .release h) (.release true) ∧ SettlementWrite worker h s b c t :=
  (settle_cases uses ok).resolve_left (by simp)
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

/-- Even a hidden acquisition would still be accounted for at retirement.
Only retention of consumption is needed in this direction. -/
public theorem excludes_earlier (history : Shared workers o events)
    (unused : history.permission n = .retiredUnused) {k : Nat} (earlier : k ≤ n) :
    ¬ consumed (history.permission k) := by
  intro used
  have retained : consumed (history.permission n) := by
    clear unused; induction earlier with | refl => exact used | step _ ih => exact history.retains _ ih
  simp [unused, consumed] at retained

/-- The second retention law. A retirement of an unused permission
survives every subsequent effect, including the release of the hold. -/
public def RetainsUnused (permission : Nat → Permission) : Prop :=
  ∀ k, permission k = .retiredUnused → permission (k + 1) = .retiredUnused

/-- At a recorded launch row, unused retirement is equivalent to the
absence of a consumed permission anywhere in this history. An absent
row or an unrecorded grant cannot supply this evidence. -/
public theorem recorded_iff (history : Shared workers o events) (kept : RetainsUnused history.permission)
    (recorded : consumed (history.permission n) ∨ history.permission n = .retiredUnused) :
    history.permission n = .retiredUnused ↔ ∀ k, ¬ consumed (history.permission k) := by
  constructor
  · intro unused k; rcases le_total k n with earlier | later
    · exact excludes_earlier history unused earlier
    · have retired : history.permission k = .retiredUnused := by
        induction later with | refl => exact unused | step _ ih => exact kept _ ih
      simp [retired, consumed]
  · intro never; exact recorded.resolve_left (never n)

/-- A controller settling against this exact record rules out acquisition
even in an invocation whose handler or reply was lost. -/
public theorem settlement_excludes_claim (history : Shared workers o events)
    (kept : RetainsUnused history.permission) (unused : history.permission n = .retiredUnused) (k : Nat) :
    history.permission k ≠ .claimed ∧ history.permission k ≠ .retiredClaimed :=
  not_or.mp ((recorded_iff history kept (.inr unused)).mp unused k)

/-- A fresh launch by any of these handlers would exhibit a matching
acquisition. No order between that handler and retirement is assumed. -/
public theorem settlement_excludes_start (history : Shared workers o events)
    (kept : RetainsUnused history.permission) (unused : history.permission n = .retiredUnused)
    {i : ι} (ran : (events i).Ran (workers i) o) (p : Phase) : (events i).action ≠ .start p .started := by
  intro fresh; obtain ⟨u, v, acquired, posted⟩ := Event.handoff ran fresh
  exact (settlement_excludes_claim history kept unused _).1 (history.reflects i p u v fresh ran acquired posted).2

/-- Even if a cache still reads pending while capacity remains charged,
its completed Start cannot report either a fresh or an existing launch. -/
public theorem pending_unavailable (history : Shared workers o events)
    (kept : RetainsUnused history.permission) (unused : history.permission n = .retiredUnused)
    {i : ι} (ran : (events i).Ran (workers i) o) {reply : StartResult}
    (pending : (events i).action = .start .pending reply) : reply = .unavailable := by
  cases reply with
  | unavailable => rfl
  | started => exact (settlement_excludes_start history kept unused ran _ pending).elim
  | existing => obtain ⟨_, _, result⟩ := ran; rw [pending] at result; exact (Worker.pending_not_existing result.2 _ result.1).elim

/-- Classify the launch record read by the named worker service for a release, including
a replay. Controller-local SQLite settlement needs its own correspondence.
The adapter must place this read on the protected history for
the configured origin. A consumed record still requires separate physical
evidence. The release Boolean cannot select the unused branch. -/
public theorem release_cases {route submitted : Route} {handle : DispatchHandle}
    {observe : IO (String × Option String)} {ledger : Completion.ReservedStore}
    {direct : Agent.Recovery.DirectJournal} {s t : World} {released : Bool}
    (history : Shared workers (route.history, handle) events) (kept : RetainsUnused history.permission)
    (delivered : Delivered (serve route observe ledger direct) s t (submitted, .release handle) (.release released))
    (reflects : ∀ u v p, observe s = .ok (route.history, some route.scope) u →
      direct.journal.read handle.key handle.dispatch u = .ok p v → ∃ k, history.permission k = p) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u v k, observe s = .ok (route.history, some route.scope) u ∧
      direct.journal.read handle.key handle.dispatch u = .ok (history.permission k) v ∧
      ledger.release handle.key handle.dispatch.assignment v = .ok released t ∧
      (consumed (history.permission k) ∨ (history.permission k = .retiredUnused ∧ ∀ j, ¬ consumed (history.permission j))) := by
  obtain ⟨matched, scope, claimant, u, v, p, observed, read, allowed, release⟩ := served_release delivered
  obtain ⟨k, rfl⟩ := reflects u v p observed read
  refine ⟨matched, scope, claimant, u, v, k, observed, read, release, ?_⟩
  rcases allowed with used | retired | unused
  · exact .inl (.inl used)
  · exact .inl (.inr retired)
  · exact .inr ⟨unused, (recorded_iff history kept (.inr unused)).mp unused⟩

/-- A journal retaining all consumption can still forget unused retirement.
Reading the original row and acquiring on a replacement history violates
the second law even if every subsequent read retains that acquisition. -/
public theorem split_history :
    ∃ p : Nat → Permission, (∀ k, consumed (p k) → consumed (p (k + 1))) ∧
      p 0 = .retiredUnused ∧ p 1 = .unrecorded ∧ p 2 = .claimed ∧ ¬ RetainsUnused p :=
  ⟨fun | 0 => .retiredUnused | 1 => .unrecorded | _ => .claimed,
    fun | 0 | 1 => by simp [consumed] | _ + 2 => fun _ => .inl rfl, rfl, rfl, rfl, fun kept => by cases kept 0 rfl⟩

/-- Keeping every unused retirement cannot repair a forgotten claim.
A worker may still hold a fresh reply from before that retirement. -/
public theorem forgotten_claim :
    ∃ p : Nat → Permission, RetainsUnused p ∧
      p 0 = .unrecorded ∧ p 1 = .claimed ∧ p 2 = .retiredUnused ∧
      ¬ (∀ k, consumed (p k) → consumed (p (k + 1))) :=
  ⟨fun | 0 => .unrecorded | 1 => .claimed | _ => .retiredUnused,
    fun | 0 | 1 => by simp | _ + 2 => fun _ => rfl, rfl, rfl, rfl,
    fun keeps => by have used := keeps 1 (.inl rfl); simp [consumed] at used⟩
end Hydra.Protocol.NamedAuthority.Unused

