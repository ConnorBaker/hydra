module

public import Hydra.Agent.ExecutionAuthority
import all Hydra.Agent.ExecutionAuthority
import all Init.System.ST
import all Init.System.IO
import all Init.Control.StateRef
import all Std.Sync.Mutex

/-! The phase of a positive observation is the one read from the locked
cache for this exact handle. Managed result recovery can change the reply.
The cache may advance as soon as the lock is released. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.WorkerExecution (Phase)
open Hydra.Agent.Control (DispatchHandle)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {handle : DispatchHandle} {s t : Token}

private theorem locked {α β} (m : Std.Mutex α) (body : Std.AtomicT α BaseIO β) (s : Token) :
    (m.atomically body s).val = (body m.ref (m.mutex.lock s).state).val := by
  rfl

private theorem st_bind {α β} (x : BaseIO α) (f : α → BaseIO β) (s : Token) :
    (x >>= f) s = f (x s).val (x s).state := rfl

private theorem read_bind {α β} (f : α → Std.AtomicT α BaseIO β) (r : IO.Ref α) (s : Token) :
    (get >>= f) r s = f ((r.get : BaseIO α) s).val r ((r.get : BaseIO α) s).state := rfl

private theorem phase_eq (row : Entry UInt64 UInt64 String Output) (s : Token) :
    (row.observe s).val.phase = row.phase := by
  unfold Entry.observe
  cases row.action with
  | none => rfl
  | some task =>
    simp only [st_bind]
    cases IO.hasFinished task s with
    | mk done u => cases done <;> rfl

private theorem local_read {value : Observation Output}
    (h : (worker.observeLocal handle s).val = some value) :
    ∃ entries i row, ((worker.entries.ref.get : BaseIO _) (worker.entries.mutex.lock s).state).val = entries ∧
      findExact entries handle = some (i,row) ∧ row.phase = value.phase := by
  unfold observeLocal at h
  rw [locked] at h
  rw [read_bind] at h
  cases found : findExact ((worker.entries.ref.get : BaseIO _) (worker.entries.mutex.lock s).state).val handle with
  | some pair =>
    obtain ⟨i,row⟩ := pair
    rw [found] at h
    change some (row.observe _).val = some value at h
    exact ⟨_, _, _, rfl, found, (phase_eq row _).symm.trans (congrArg Observation.phase (Option.some.inj h))⟩
  | none =>
    rw [found] at h
    contradiction

private theorem member {rows : Array (Entry UInt64 UInt64 String Output)} {i row}
    (found : findExact rows handle = some (i, row)) :
    row ∈ rows ∧ row.handle = handle := by
  unfold findExact findEntry at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at found
  obtain ⟨⟨_, _, _, got, rfl, rfl⟩, rfl⟩ := found
  exact ⟨Array.mem_of_getElem? got, rfl⟩

private abbrev Returns {α} (act : IO α) (a : α) (s t : Token) := act s = .ok a t

private theorem bind_ok {α β} {x : IO α} {f : α → IO β} {v : β}
    (h : Returns (x >>= f) v s t) : ∃ a u, Returns x a s u ∧ Returns (f a) v u t := by
  change EST.bind x f s = _ at h
  unfold EST.bind at h
  cases hx : x s with
  | ok a u => exact ⟨a, u, hx, by rw [hx] at h; exact h⟩
  | error => simp [hx] at h

private theorem pure_phase {x y : Observation Output}
    (h : Returns (pure (some x)) (some y) s t) : x.phase = y.phase := by
  change EST.Out.ok (some x) s = EST.Out.ok (some y) t at h
  simp_all

private theorem local_phase {value : Observation Output}
    (h : worker.observe handle s = .ok (some value) t) :
    ∃ u row, worker.verify s = .ok () u ∧ (worker.observeLocal handle u).val = some row ∧
      row.phase = value.phase := by
  unfold observe at h
  obtain ⟨_, u, check, rest⟩ := bind_ok h
  obtain ⟨seen, v, localIO, ret⟩ := bind_ok rest
  cases seen with
  | none =>
    change EST.Out.ok none v = EST.Out.ok (some value) t at ret
    simp at ret
  | some row =>
    refine ⟨u, row, check, ?_, ?_⟩
    · change EST.Out.ok (worker.observeLocal handle u).val _ = EST.Out.ok (some row) v at localIO
      exact (EST.Out.ok.inj localIO).1
    · simp only at ret
      split at ret
      · exact pure_phase ret
      · split at ret
        · split at ret
          · obtain ⟨_, _, _, reply⟩ := bind_ok ret
            split at reply <;> (have eq := pure_phase reply; exact eq)
          · exact pure_phase ret
        · exact pure_phase ret

/-- The verification call succeeds and the worker then takes its cache
lock. Project the actual entry array read under that lock to handles and
phases. This proposition describes an internal IO boundary, not a second
read of the worker at reply time. -/
public def CacheRead (worker : Worker UInt64 UInt64 String Output Decision)
    (s : Token) (rows : Array (DispatchHandle × Phase)) : Prop :=
  ∃ u, worker.verify s = .ok () u ∧
    rows = ((worker.entries.ref.get : BaseIO _) (worker.entries.mutex.lock u).state).val.map
      fun row => (row.handle, row.phase)

/-- Every positive observation comes from a cache read for the full handle.
Even when managed recovery supplies a new result, the phase still belongs
to that read. The caller supplies the worker, not an authenticated route. -/
public theorem observe_cache {value : Observation Output}
    (h : worker.observe handle s = .ok (some value) t) :
    ∃ rows, worker.CacheRead s rows ∧ (handle, value.phase) ∈ rows := by
  obtain ⟨u, row, verified, seen, phase⟩ := local_phase h
  obtain ⟨rows, i, entry, eq, found, same⟩ := local_read seen
  obtain ⟨present, owner⟩ := member found
  refine ⟨_, ⟨u, verified, rfl⟩, Array.mem_map.mpr ⟨entry, ?_, ?_⟩⟩
  · rw [eq]
    exact present
  · exact Prod.ext owner (same.trans phase)

end Hydra.Agent.ExecutionAuthority.Worker
