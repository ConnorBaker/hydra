module

public import HydraWorker.ExecutionAuthority.Observation
public import HydraWorker.ExecutionAuthority.Core
import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Observation

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.WorkerExecution (Phase)

open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private abbrev Returns {α} (act : IO α) (a : α) (s t : Token) := act s = .ok a t

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {handle : DispatchHandle} {s t : Token}

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t :=
  EIO.bind_ok ok

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  EIO.pure_ok ok

private theorem locked {α β} (m : Std.Mutex α) (body : Std.AtomicT α BaseIO β) (s : Token) :
    (m.atomically body s).val = (body (Mutex.ref m) (m.mutex.lock s).state).val :=
  Mutex.atomically_BaseIO_val m body s

private theorem st_bind {α β} (x : BaseIO α) (f : α → BaseIO β) (s : Token) :
    (x >>= f) s = f (x s).val (x s).state :=
  BaseIO.bind_eq x f s

private theorem read_bind {α β} (f : α → Std.AtomicT α BaseIO β) (r : IO.Ref α) (s : Token) :
    (get >>= f) r s = f ((r.get : BaseIO α) s).val r ((r.get : BaseIO α) s).state := by
  rw [AtomicT.bind_apply, AtomicT.get_apply, BaseIO.bind_eq]

private theorem st_pure {α} (a : α) (s : Token) :
    (pure a : BaseIO α) s = .mk a s :=
  BaseIO.pure_eq a s

private theorem atomic_pure_none {α β} (r : IO.Ref α) (s : Token) :
    ((pure none : Std.AtomicT α BaseIO (Option β)) r s).val = none := by
  rw [AtomicT.pure_BaseIO_eq]

private theorem atomic_map_lift {α β γ} (f : β → γ) (x : BaseIO β) (r : IO.Ref α) (s : Token) :
    ((f <$> (liftM x : Std.AtomicT α BaseIO β)) r s).val = f (x s).val :=
  AtomicT.map_lift_BaseIO_val f x r s

private theorem lift_base_toIO {α : Type} {x : BaseIO α} {a : α} {s t : Token}
    (h : (liftM x : IO α) s = .ok a t) : x s = .mk a t :=
  EIO.lift_BaseIO_ok h

private theorem phase_eq (row : Entry UInt64 UInt64 String Output) (s : Token) :
    (row.observe s).val.phase = row.phase := by
  unfold Entry.observe
  cases row.action with
  | none => simp only [st_bind, st_pure]
  | some task =>
    simp only [st_bind]
    cases IO.hasFinished task s with
    | mk done u =>
      cases done
      · simp only [Bool.false_eq_true, ↓reduceIte, st_bind, st_pure]
      · simp only [↓reduceIte, st_bind, st_pure]

private theorem local_read {value : Observation Output}
    (h : (worker.observeLocal handle s).val = some value) :
    ∃ entries i row,
      (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock s).state).val = entries ∧
      findExact entries handle = some (i,row) ∧ row.phase = value.phase := by
  unfold observeLocal at h
  rw [locked] at h
  rw [read_bind] at h
  cases found :
      findExact (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock s).state).val
        handle with
  | some pair =>
    obtain ⟨i,row⟩ := pair
    rw [found] at h
    dsimp only at h
    rw [atomic_map_lift] at h
    exact ⟨_, _, _, rfl, found, (phase_eq row _).symm.trans (congrArg Observation.phase (Option.some.inj h))⟩
  | none =>
    rw [found] at h
    dsimp only at h
    rw [atomic_pure_none] at h
    contradiction

private theorem member {rows : Array (Entry UInt64 UInt64 String Output)} {i row}
    (found : findExact rows handle = some (i, row)) :
    row ∈ rows ∧ row.handle = handle := by
  unfold findExact findEntry at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at found
  obtain ⟨⟨_, _, _, got, rfl, rfl⟩, rfl⟩ := found
  exact ⟨Array.mem_of_getElem? got, rfl⟩

private theorem pure_phase {x y : Observation Output}
    (h : Returns (pure (some x)) (some y) s t) : x.phase = y.phase := by
  obtain ⟨heq, _⟩ := eio_pure_ok h
  exact congrArg Observation.phase (Option.some.inj heq)

private theorem local_phase {value : Observation Output}
    (h : worker.observe handle s = .ok (some value) t) :
    ∃ u row, worker.verify s = .ok () u ∧ (worker.observeLocal handle u).val = some row ∧
      row.phase = value.phase := by
  unfold observe at h
  obtain ⟨_, u, check, rest⟩ := eio_bind_ok h
  obtain ⟨seen, v, localIO, ret⟩ := eio_bind_ok rest
  cases seen with
  | none => cases (eio_pure_ok ret).1
  | some row =>
    refine ⟨u, row, check, ?_, ?_⟩
    · exact congrArg ST.Out.val (lift_base_toIO localIO)
    · change Returns _ (some value) v t at ret
      simp only at ret
      split at ret
      · exact pure_phase ret
      · split at ret
        · split at ret
          · obtain ⟨_, _, _, reply⟩ := eio_bind_ok ret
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
    rows = (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock u).state).val.map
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

private theorem optionT_bind_some {α β : Type} {x : OptionT IO α} {k : α → OptionT IO β}
    {v : β} {s t : Token}
    (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t :=
  OptionT.bind_some ok

private theorem optionT_lift_some {α : Type} {x : IO α} {a : α} {s t : Token}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t :=
  OptionT.lift_some ok

private theorem optionT_guard_some {p : Prop} [Decidable p] {s t : Token}
    (ok : (guard p : OptionT IO Unit).run s = .ok (some ()) t) : p ∧ s = t :=
  OptionT.guard_some ok

private theorem optionT_pure_some {α : Type} {o : Option α} {a : α} {s t : Token}
    (ok : (OptionT.mk (pure o) : OptionT IO α).run s = .ok (some a) t) :
    o = some a ∧ s = t :=
  OptionT.pure_some ok

/-- An unavailable winner, launch record, or quiescence receipt cannot
supply historical evidence. No release or current path check is implied. -/
public theorem observeRetired_source
    {winner : Hydra.Completion.Key → IO (Option (Hydra.Completion.GrantRecovery.Dispatch UInt64 UInt64 String))}
    {value : Observation Output} (h : worker.observeRetired winner handle s = .ok (some value) t) :
    worker.RetiredRead winner handle value s t ∧ ∃ output, value.reply = some (.ok output) := by
  unfold observeRetired at h
  obtain ⟨pair, s1, hMan, h⟩ := optionT_bind_some h
  obtain ⟨managed, rfl⟩ := optionT_pure_some hMan
  obtain ⟨journal, boundary⟩ := pair
  obtain ⟨launches, s2, hLaunch, h⟩ := optionT_bind_some h
  obtain ⟨launch, rfl⟩ := optionT_pure_some hLaunch
  obtain ⟨_, a, hVer, h⟩ := optionT_bind_some h
  have verify := optionT_lift_some hVer
  obtain ⟨win, b, hWin, h⟩ := optionT_bind_some h
  have chosen := optionT_lift_some hWin
  obtain ⟨_, b', g1, h⟩ := optionT_bind_some h
  obtain ⟨same, rfl⟩ := optionT_guard_some g1
  rw [same] at chosen
  obtain ⟨perm, c, hPerm, h⟩ := optionT_bind_some h
  have retired := optionT_lift_some hPerm
  obtain ⟨_, c', g2, h⟩ := optionT_bind_some h
  obtain ⟨eq, rfl⟩ := optionT_guard_some g2
  rw [eq] at retired
  obtain ⟨claim, d, found, h⟩ := optionT_bind_some h
  unfold managedPermission at found
  obtain ⟨read, u, actual, checked⟩ := eio_bind_ok found
  obtain ⟨ok, rfl⟩ := eio_pure_ok checked
  obtain ⟨rfl, identity⟩ := Option.filter_eq_some_iff.mp ok
  obtain ⟨_, d', g3, h⟩ := optionT_bind_some h
  obtain ⟨quiet, rfl⟩ := optionT_guard_some g3
  obtain ⟨entries, u', hNew, h⟩ := optionT_bind_some h
  have created := optionT_lift_some hNew
  obtain ⟨seen, v, result, h⟩ := optionT_bind_some h
  obtain ⟨_, v', g4, h⟩ := optionT_bind_some h
  obtain ⟨success, rfl⟩ := optionT_guard_some g4
  obtain ⟨heq, rfl⟩ := eio_pure_ok h
  cases Option.some.inj heq
  refine ⟨⟨journal, boundary, launches, a, b, c, _, claim, entries, u', managed, launch,
    verify, chosen, retired, actual, of_decide_eq_true identity, quiet, created, ?_⟩, ?_⟩
  · dsimp only [OptionT.mk, OptionT.run] at result
    exact result
  · cases val : value.reply with
    | none => simp [val] at success
    | some x =>
      rw [val] at success
      cases x with
      | error => cases success
      | ok output => exact ⟨output, rfl⟩

end Hydra.Agent.ExecutionAuthority.Worker
