module

public import HydraWorkerLaws.Protocol.NamedAuthority
import all HydraWorkerRpc.NamedAuthority.Completion
import all HydraWorkerRpc.NamedAuthority.Worker
import all HydraWorkerRpc.NamedAuthority
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Core
import all Init.System.IO
import all Init.System.ST
import all Init.Control.StateRef
import all Std.Sync.Mutex
import HydraFoundation.EST

/-! A replacement direct worker checks the journal only after a cache miss.
An insertion is a local attachment. A fresh claim still guards Start. -/

namespace Hydra.Protocol.NamedAuthority

open Hydra.Agent Hydra.Agent.NamedAuthority Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase)
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {worker : Worker UInt64 UInt64 String Output} {h : DispatchHandle}
  {route : Route} {call : Call} {source : ClaimSource} {s a b c : Token}

private theorem atomic_run {α β} (m : Std.Mutex α) (body : Std.AtomicT α IO β) (s : Token) :
    m.atomically body s =
      match body m.ref (m.mutex.lock s).state with
      | .ok x u => .ok x (m.mutex.unlock u).state
      | .error e u => .error e (m.mutex.unlock u).state := by
  change tryFinally (show IO β from fun _ => body m.ref (m.mutex.lock s).state) m.mutex.unlock.toIO s = _
  cases body m.ref (m.mutex.lock s).state <;> rfl

private theorem atomic_step {α β γ} {r : IO.Ref α}
    {x : Std.AtomicT α IO β} {v : β} (f : β → Std.AtomicT α IO γ)
    (ok : x r s = .ok v a) : (x >>= f) r s = f v r a :=
  EST.bind_of_ok (fun i => f i r) ok

private theorem locked_read {rows : Array (Entry UInt64 UInt64 String Output)}
    (read : (worker.entries.ref.get : BaseIO _) a = ⟨rows, b⟩) :
    (get : Std.AtomicT _ IO _) worker.entries.ref a = .ok rows b := by
  change EST.Out.ok ((worker.entries.ref.get : BaseIO _) a).val
    ((worker.entries.ref.get : BaseIO _) a).state = _
  rw [read]

private theorem verified
    (checked : worker.verify (worker.entries.mutex.lock s).state = .ok () a) :
    (liftM worker.verify : Std.AtomicT _ IO Unit) worker.entries.ref
      (worker.entries.mutex.lock s).state = .ok () a := checked

/-- Verification succeeded under the mutex. The locked read had no
entry at this request generation and assignment. -/
public def Uncached (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle)
    (s b : Token) : Prop :=
  ∃ a rows, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    (worker.entries.ref.get : BaseIO _) a = ⟨rows, b⟩ ∧ findEntry rows h = none

private theorem permission_read {p : Recovery.Permission}
    (reply : Delivered call b c (route, .permission h) (.permission p)) (source : ClaimSource) :
    (route.journal call source).read h.key h.dispatch b = .ok p c := by
  simp only [Route.journal]
  erw [EST.bind_of_ok _ (exchange_iff.mp reply).1]
  rfl

private theorem current_read {current : Bool}
    (reply : Delivered call b c (route, .current h) (.current current)) :
    (route.execution call h).dispatch h.key b =
      .ok (if current then some h.dispatch else none) c := by
  simp only [Route.execution, ↓reduceIte]
  erw [EST.bind_of_ok _ (exchange_iff.mp reply).1]
  rfl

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
        Std.AtomicT _ IO (Option Recovery.Permission)) worker.entries.ref b = .ok (some p) c := by
    let act := (route.journal call source).read h.key h.dispatch
    change (some <$> act : IO _) b = _
    have hv : act b = .ok p c := permission_read reply source
    change (act >>= fun v => pure (some v) : IO _) b = _
    erw [EST.bind_of_ok _ hv]
    rfl
  simp only [Worker.bind, atomic_run, atomic_step _ (verified checked), atomic_step _ (locked_read read),
    miss, journal, ordinary, authority, atomic_step _ permission, Worker.atomic_pure_bind]
  cases p with
  | unknown | claimed | retiredClaimed => exact ⟨_, rfl⟩
  | retiredUnused =>
    refine ⟨_, rfl, a, rows, b, _, checked, read, rfl, ?_⟩
    rw [miss]
    exact ⟨rfl, .inr (.inr rfl), c, rfl⟩
  | unrecorded =>
    intro current d heard
    have result : (liftM ((route.execution call h).dispatch h.key) : Std.AtomicT _ IO _)
        worker.entries.ref c = .ok (if current then some h.dispatch else none) d := current_read heard
    cases current <;> simp only [atomic_step _ result, Bool.false_eq_true,
      ↓reduceIte, reduceCtorEq]
    · exact ⟨_, rfl⟩
    · refine ⟨_, rfl, a, rows, b, _, checked, read, rfl, ?_⟩
      rw [miss]
      exact ⟨rfl, .inl rfl, d, rfl⟩

/-- In contrast to a fresh worker, this worker already has the exact
dispatch in its cache at the locked read. -/
public def Cached (worker : Worker UInt64 UInt64 String Output) (h : DispatchHandle)
    (s : Token) (phase : Phase) : Prop :=
  ∃ a rows b i row, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    (worker.entries.ref.get : BaseIO _) a = ⟨rows, b⟩ ∧ findEntry rows h = some (i, row) ∧
    row.handle = h ∧ row.phase = phase

/-- An exact cache hit binds the existing phase without needing either a
permission read or a current-dispatch observation. -/
public theorem bind_cached {phase : Phase} (cached : Cached worker h s phase) :
    ∃ t, worker.bind h s = .ok .bound t ∧ worker.Attachment h s t false phase := by
  obtain ⟨a, rows, b, i, row, checked, read, found, same, phase⟩ := cached
  refine ⟨(worker.entries.mutex.unlock b).state, ?_, a, rows, b, b, checked, read, rfl, ?_⟩
  · simp only [Worker.bind, atomic_run, atomic_step _ (verified checked), atomic_step _ (locked_read read),
      found, same, ↓reduceIte]
    rfl
  · rw [found]
    exact ⟨rfl, same, phase, rfl⟩

end Hydra.Protocol.NamedAuthority
