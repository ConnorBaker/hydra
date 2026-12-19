module

public import HydraWorkerLaws.Protocol.NamedAuthority
import all HydraWorker.NamedAuthority.Completion
import all HydraWorker.NamedAuthority.Worker
import all HydraWorker.NamedAuthority
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Core
import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
public import HydraWorkerLaws.ExecutionAuthority.Completion
public import HydraWorkerLaws.NamedAuthority.Completion

/-! A replacement direct worker checks the journal only after a cache miss.
An insertion is a local attachment. A fresh claim still guards Start.
Settlement records a tombstone that answers later exact cache hits. -/

namespace Hydra.Protocol.NamedAuthority

open Hydra.Agent Hydra.Agent.NamedAuthority Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase)
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {worker : Worker UInt64 UInt64 String Output} {h : DispatchHandle}
  {route : Route} {call : Call} {source : ClaimSource} {s a b c : Token}

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t :=
  EIO.bind_ok ok

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  EIO.pure_ok ok

private theorem eio_pure {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s :=
  EIO.pure_eq a s

private theorem atomic_pure {α β : Type} (a : β) (r : IO.Ref α) (s : Token) :
    (pure a : Std.AtomicT α IO β) r s = .ok a s :=
  AtomicT.pure_eq a r s

private theorem atomic_run {α β} (m : Std.Mutex α) (body : Std.AtomicT α IO β) (s : Token) :
    m.atomically body s =
      match body (Mutex.ref m) (m.mutex.lock s).state with
      | .ok x u => .ok x (m.mutex.unlock u).state
      | .error e u => .error e (m.mutex.unlock u).state := by
  rw [Mutex.atomically_eq]
  cases body (Mutex.ref m) (m.mutex.lock s).state <;> rfl

private theorem atomic_step {α β γ} {r : IO.Ref α}
    {x : Std.AtomicT α IO β} {v : β} (f : β → Std.AtomicT α IO γ)
    (ok : x r s = .ok v a) : (x >>= f) r s = f v r a :=
  AtomicT.bind_of_ok f ok

private theorem locked_read {rows : Array (Entry UInt64 UInt64 String Output)}
    (read : ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩) :
    (get : Std.AtomicT _ IO _) (Mutex.ref worker.entries) a = .ok rows b :=
  AtomicT.get_EIO_of_mk read

private theorem set_ok {α} (v : α) (r : IO.Ref α) (s : Token) :
    (set v : Std.AtomicT α IO Unit) r s = .ok () ((r.set v : BaseIO Unit) s).state :=
  AtomicT.set_EIO_eq v r s

private theorem atomic_lift_io_of_ok {α β} {x : IO β} {r : IO.Ref α} {b : β} {s t : Token}
    (h : x s = .ok b t) : (liftM x : Std.AtomicT α IO β) r s = .ok b t := by
  rw [AtomicT.lift_EIO_eq]
  exact h

private theorem atomic_some_lift_io_of_ok {α β} {x : IO β} {r : IO.Ref α} {b : β} {s t : Token}
    (h : x s = .ok b t) :
    (Option.mapM (fun x' => liftM x') (some x) : Std.AtomicT α IO (Option β)) r s = .ok (some b) t :=
  AtomicT.some_mapM_lift_EIO_of_ok h

private theorem verified
    (checked : worker.verify (worker.entries.mutex.lock s).state = .ok () a) :
    (liftM worker.verify : Std.AtomicT _ IO Unit) (Mutex.ref worker.entries)
      (worker.entries.mutex.lock s).state = .ok () a :=
  atomic_lift_io_of_ok checked

/-- Verification succeeded under the mutex. The locked read had no
entry at this request generation and assignment. -/
public def Uncached (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle)
    (s b : Token) : Prop :=
  ∃ a rows, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ findEntry rows h = none

private theorem permission_read {p : Recovery.Permission}
    (reply : Delivered call b c (route, .permission h) (.permission p)) (source : ClaimSource) :
    (route.journal call source).read h.key h.dispatch b = .ok p c := by
  simp only [Route.journal]
  rw [EIO.bind_of_ok _ (exchange_iff.mp reply).1]
  exact eio_pure _ _

private theorem current_read {current : Bool}
    (reply : Delivered call b c (route, .current h) (.current current)) :
    (route.execution call h).dispatch h.key b =
      .ok (if current then some h.dispatch else none) c := by
  simp only [Route.execution, ↓reduceIte]
  rw [EIO.bind_of_ok _ (exchange_iff.mp reply).1]
  exact eio_pure _ _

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
  obtain ⟨journal, ordinary⟩ := uses
  obtain ⟨a, rows, checked, read, miss⟩ := fresh
  unfold Worker.UsesExecutionAt at authority
  have permission :
      (Option.mapM (fun j => liftM (j.read h.key h.dispatch)) (some (route.journal call source)) :
        Std.AtomicT _ IO (Option Recovery.Permission)) (Mutex.ref worker.entries) b = .ok (some p) c :=
    atomic_some_lift_io_of_ok (permission_read reply source)
  simp only [Worker.bind, atomic_run, atomic_step _ (verified checked), atomic_step _ (locked_read read),
    miss, journal, ordinary, authority, atomic_step _ permission]
  cases p with
  | unknown | claimed | retiredClaimed =>
    simp only [Worker.atomic_pure_bind]
    exact ⟨_, by rw [atomic_pure]⟩
  | retiredUnused =>
    simp only [Worker.atomic_pure_bind, atomic_step _ (set_ok _ _ _)]
    refine ⟨_, by rw [atomic_pure], a, rows, b, _, checked, read, rfl, ?_⟩
    rw [miss]
    exact ⟨rfl, .inr (.inr rfl), c, set_ok _ _ _⟩
  | unrecorded =>
    intro current d heard
    have result : (liftM ((route.execution call h).dispatch h.key) : Std.AtomicT _ IO _)
        (Mutex.ref worker.entries) c = .ok (if current then some h.dispatch else none) d :=
      atomic_lift_io_of_ok (current_read heard)
    cases current <;> simp only [atomic_step _ result, Bool.false_eq_true,
      ↓reduceIte, reduceCtorEq, Worker.atomic_pure_bind]
    · exact ⟨_, by rw [atomic_pure]⟩
    · simp only [atomic_step _ (set_ok _ _ _)]
      refine ⟨_, by rw [atomic_pure], a, rows, b, _, checked, read, rfl, ?_⟩
      rw [miss]
      exact ⟨rfl, .inl rfl, d, set_ok _ _ _⟩

/-- In contrast to a fresh worker, this worker already has the exact
dispatch in its cache at the locked read. -/
public def Cached (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle)
    (s : Token) (phase : Phase) : Prop :=
  ∃ a rows b i row, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ findEntry rows h = some (i, row) ∧
    row.handle = h ∧ row.phase = phase

/-- An exact cache hit binds the existing phase without needing either a
permission read or a current-dispatch observation. -/
public theorem bind_cached {phase : Phase} (cached : Cached worker h s phase) :
    ∃ t, worker.bind h s = .ok .bound t ∧ worker.Attachment h s t false phase := by
  obtain ⟨a, rows, b, i, row, checked, read, found, same, phase⟩ := cached
  refine ⟨(worker.entries.mutex.unlock b).state, ?_, a, rows, b, b, checked, read, rfl, ?_⟩
  · simp only [Worker.bind, atomic_run, atomic_step _ (verified checked), atomic_step _ (locked_read read),
      found, same, ↓reduceIte]
    rw [atomic_pure]
  · rw [found]
    exact ⟨rfl, same, phase, rfl⟩

/-- A direct worker settles through this named authority without a managed
terminal sweep. Launch and completion credentials alone leave release unspecified. -/
public def UsesRelease (worker : Worker UInt64 UInt64 String Output)
    (route : Route) (call : Call) : Prop :=
  worker.release = route.release call ∧ worker.terminalFailure = none

/-- Opening the direct worker installs the full dispatch release adapter. -/
public theorem openWorker_uses_release {execute trust}
    (opened : Agent.NamedAuthority.openWorker route call execute trust source s = .ok worker a) :
    UsesRelease worker route call := by
  unfold Agent.NamedAuthority.openWorker openDirectWorker at opened
  obtain ⟨_, _, _, rest⟩ := eio_bind_ok opened
  obtain ⟨_, _, _, ret⟩ := eio_bind_ok rest
  obtain ⟨rfl, rfl⟩ := eio_pure_ok ret
  exact ⟨rfl, rfl⟩

/-- The fresh launch check leaves settlement unchanged. -/
public theorem UsesRelease.withLaunchCheck (uses : UsesRelease worker route call)
    (check : DispatchHandle → IO Bool) :
    UsesRelease (worker.withLaunchCheck check) route call := uses

/-- A retry reading the settled tombstone finishes after the verified cache read. -/
public theorem settle_cached (cached : Cached worker h s .settled) :
    ∃ t, worker.settle h s = .ok (.settled false) t := by
  obtain ⟨a, rows, b, i, row, checked, read, found, same, phase⟩ := cached
  refine ⟨(worker.entries.mutex.unlock b).state, ?_⟩
  simp only [Worker.settle, atomic_run, atomic_step _ (verified checked),
    atomic_step _ (locked_read read), findExact, found, same, Option.filter,
    decide_true, ↓reduceIte, phase]
  rw [atomic_pure]

/-- A normal release on the locked exact entry installs a settled tombstone
before unlocking. Physical quiescence needs separate evidence. -/
public def SettlementWrite (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle)
    (s b c t : Token) : Prop :=
  ∃ a rows i row written, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧
    findExact rows h = some (i, row) ∧ row.phase = .quiescent ∧
    let next := rows.set! i { row with phase := .settled }
    findExact next h = some (i, { row with phase := .settled }) ∧
    (set next : Std.AtomicT _ IO Unit) (Mutex.ref worker.entries) c = .ok () written ∧
    (worker.entries.mutex.unlock written).state = t

private theorem cached_exact {rows : Array (Entry UInt64 UInt64 String Output)}
    {i row phase}
    (checked : worker.verify (worker.entries.mutex.lock s).state = .ok () a)
    (read : ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩)
    (found : findExact rows h = some (i, row)) (observed : row.phase = phase) :
    Cached worker h s phase := by
  simp only [findExact, Option.filter_eq_some_iff, decide_eq_true_eq] at found
  exact ⟨a, rows, b, i, row, checked, read, found.1, found.2, observed⟩

/-- Every write followed a verified read of the quiescent phase for this handle. -/
public theorem SettlementWrite.quiescent {t} (write : SettlementWrite worker h s b c t) :
    Cached worker h s .quiescent := by
  obtain ⟨_, _, _, _, _, checked, read, found, phase, _⟩ := write
  exact cached_exact checked read found phase

/-- Even a negative release reply installs a tombstone. A negative settlement
can also arise from a tombstone already present at the locked read. -/
public theorem settle_cases {t result}
    (uses : UsesRelease worker route call)
    (ok : worker.settle h s = .ok (.settled result) t) :
    (result = false ∧ Cached worker h s .settled) ∨
    ∃ b c, Delivered call b c (route, .release h) (.release result) ∧
      SettlementWrite worker h s b c t := by
  unfold Worker.settle at ok
  obtain ⟨written, locked, unlocked⟩ := Worker.atomic_ok ok
  obtain ⟨⟨⟩, a, checked, rest⟩ := Worker.atomic_bind locked
  obtain ⟨rows, b, got, branch⟩ := Worker.atomic_bind rest
  split at branch
  case h_2 => cases (Worker.atomic_pure_ok branch).1
  rename_i i row found
  split at branch
  case h_3 => cases (Worker.atomic_pure_ok branch).1
  case h_1 phase =>
    obtain ⟨heq, rfl⟩ := Worker.atomic_pure_ok branch
    cases heq
    exact .inl ⟨rfl, cached_exact (Worker.atomic_lift_io_ok checked) (Worker.read_ok got) found phase⟩
  right
  rename_i phase
  simp only [uses.1, uses.2, phase] at branch
  obtain ⟨released, c, invoked, rest⟩ := Worker.atomic_bind branch
  obtain ⟨⟨⟩, endWrite, put, done⟩ := Worker.atomic_bind rest
  obtain ⟨heq, rfl⟩ := Worker.atomic_pure_ok done
  cases heq
  refine ⟨b, c, ?_, a, rows, i, row, _, Worker.atomic_lift_io_ok checked, Worker.read_ok got, found, phase,
    Worker.post_exact found _ rfl, put, unlocked⟩
  have invokedIO := Worker.atomic_lift_io_ok invoked
  unfold Route.release at invokedIO
  obtain ⟨reply, _, ran, ret⟩ := eio_bind_ok invokedIO
  cases reply with
  | release released =>
    dsimp only at ret
    obtain ⟨heq, rfl⟩ := eio_pure_ok ret
    cases heq
    exact exchange_iff.mpr ⟨ran, rfl⟩
  | _ =>
    dsimp only at ret
    exact False.elim (Triple.of_ok ret (Triple.intro fun u _ =>
      (Spec.throw_EIO (ε := IO.Error) _
        (fun r u' => r = result → u' = c → False) (fun _ _ => True)).le_wp u trivial))

/-- Only a delivered positive release for this exact dispatch can produce a
positive settlement. The worker writes the settled phase before returning. -/
public theorem settle_release {t}
    (uses : UsesRelease worker route call)
    (ok : worker.settle h s = .ok (.settled true) t) :
    ∃ b c, Delivered call b c (route, .release h) (.release true) ∧
      SettlementWrite worker h s b c t :=
  (settle_cases uses ok).resolve_left (by simp)

end Hydra.Protocol.NamedAuthority
