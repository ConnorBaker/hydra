module

public import HydraWorker.ExecutionAuthority.Core
import HydraFoundation.EST
import all HydraWorker.ExecutionAuthority.Core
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

private theorem pure_phase {x y : Observation Output}
    (h : Returns (pure (some x)) (some y) s t) : x.phase = y.phase := by
  change EST.Out.ok (some x) s = EST.Out.ok (some y) t at h
  simp_all

private theorem local_phase {value : Observation Output}
    (h : worker.observe handle s = .ok (some value) t) :
    ∃ u row, worker.verify s = .ok () u ∧ (worker.observeLocal handle u).val = some row ∧
      row.phase = value.phase := by
  unfold observe at h
  obtain ⟨_, u, check, rest⟩ := EST.bind_ok.mp h
  obtain ⟨seen, v, localIO, ret⟩ := EST.bind_ok.mp rest
  cases seen with
  | none =>
    change EST.Out.ok none v = EST.Out.ok (some value) t at ret
    simp at ret
  | some row =>
    refine ⟨u, row, check, ?_, ?_⟩
    · change EST.Out.ok (worker.observeLocal handle u).val _ = EST.Out.ok (some row) v at localIO
      exact (EST.Out.ok.inj localIO).1
    · change Returns _ (some value) v t at ret
      simp only at ret
      split at ret
      · exact pure_phase ret
      · split at ret
        · split at ret
          · obtain ⟨_, _, _, reply⟩ := EST.bind_ok.mp ret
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

/-- Source of a recovered result, including the exact winning dispatch
and the two protected reads made before opening a private attachment.
The authority supplies one retained history for these separate reads. -/
public def RetiredRead (worker : Worker UInt64 UInt64 String Output Decision)
    (winner : Hydra.Completion.Key → IO (Option (Hydra.Completion.GrantRecovery.Dispatch UInt64 UInt64 String)))
    (handle : DispatchHandle) (value : Observation Output) (s t : Token) : Prop :=
  ∃ journal boundary launches a b c d claim entries u,
    worker.managed = some (journal, boundary) ∧ worker.launches = some launches ∧
    worker.verify s = .ok () a ∧ winner handle.key a = .ok (some handle.dispatch) b ∧
    launches.read handle.key handle.dispatch b = .ok .retiredClaimed c ∧
    journal.read handle.key handle.dispatch c = .ok (some claim) d ∧
    claim.identity = boundary.identity handle ∧
    claim.quiescence.isSome ∧
    (Std.Mutex.new #[⟨handle, Phase.quiescent, none⟩] : IO _) d = .ok entries u ∧
    ({ worker with entries } : Worker UInt64 UInt64 String Output Decision).observe handle u =
      .ok (some value) t

/-- An unavailable winner, launch record, or quiescence receipt cannot
supply historical evidence. No release or current path check is implied. -/
public theorem observeRetired_source
    {winner : Hydra.Completion.Key → IO (Option (Hydra.Completion.GrantRecovery.Dispatch UInt64 UInt64 String))}
    {value : Observation Output} (h : worker.observeRetired winner handle s = .ok (some value) t) :
    worker.RetiredRead winner handle value s t ∧ ∃ output, value.reply = some (.ok output) := by
  unfold observeRetired at h
  cases managed : worker.managed with
  | none => rw [managed] at h; cases h
  | some pair =>
    obtain ⟨journal, boundary⟩ := pair
    rw [managed] at h
    cases launch : worker.launches with
    | none => rw [launch] at h; cases h
    | some launches =>
      rw [launch] at h
      obtain ⟨_, a, verify, h⟩ := EST.bind_ok.mp h
      obtain ⟨win, b, chosen, h⟩ := EST.bind_ok.mp h
      split at h
      case isFalse => cases h
      rename_i same
      subst win
      obtain ⟨perm, c, retired, h⟩ := EST.bind_ok.mp h
      split at h
      case isFalse => cases h
      rename_i eq
      subst perm
      obtain ⟨seen, d, found, h⟩ := EST.bind_ok.mp h
      cases seen with
      | none => cases h
      | some claim =>
        unfold managedPermission at found
        obtain ⟨read, u, actual, checked⟩ := EST.bind_ok.mp found
        change EST.Out.ok (read.filter _) u = EST.Out.ok (some claim) d at checked
        obtain ⟨ok, rfl⟩ := EST.Out.ok.inj checked
        obtain ⟨rfl, identity⟩ := Option.filter_eq_some_iff.mp ok
        simp only at h
        split at h
        case isFalse => cases h
        rename_i quiet
        obtain ⟨entries, u, created, h⟩ := EST.bind_ok.mp h
        obtain ⟨seen, v, result, h⟩ := EST.bind_ok.mp h
        cases seen with
        | none => cases h
        | some row =>
          simp only at h
          split at h
          case isFalse => cases h
          rename_i success
          cases h
          refine ⟨⟨journal, boundary, launches, a, b, c, _, claim, entries, u, managed, launch,
            verify, chosen, retired, actual, of_decide_eq_true identity, quiet, created, ?_⟩, ?_⟩
          · simp only [managed, launch]
            exact result
          · cases val : value.reply with
            | none => simp [val] at success
            | some x =>
              rw [val] at success
              cases x with
              | error => cases success
              | ok output => exact ⟨output, rfl⟩
end Hydra.Agent.ExecutionAuthority.Worker
