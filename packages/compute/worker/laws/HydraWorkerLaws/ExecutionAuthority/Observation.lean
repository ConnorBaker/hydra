module

public import HydraWorker.ExecutionAuthority.Observation
public import HydraWorker.ExecutionAuthority.Core
public import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Observation

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.WorkerExecution (Phase)

open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {handle : DispatchHandle} {s t : World}

section
set_option experimental.vcgen true

private theorem phase_eq (row : Entry UInt64 UInt64 String Output) (s : World) :
    (row.observe s).val.phase = row.phase := by
  unfold Entry.observe
  cases row.action with
  | none => simp only [BaseIO.bind_eq, BaseIO.pure_eq]
  | some task =>
    simp only [BaseIO.bind_eq]
    cases IO.hasFinished task s with
    | mk done u => cases done <;> simp only [Bool.false_eq_true, ↓reduceIte, BaseIO.bind_eq, BaseIO.pure_eq]

private theorem local_read {value : Observation Output}
    (h : (worker.observeLocal handle s).val = some value) :
    ∃ entries i row,
      (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock s).state).val = entries ∧
      findExact entries handle = some (i,row) ∧ row.phase = value.phase := by
  unfold observeLocal at h
  rw [Mutex.atomically_BaseIO_val, AtomicT.bind_apply, AtomicT.get_apply, BaseIO.bind_eq] at h
  cases found :
      findExact (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock s).state).val
        handle with
  | none =>
    rw [found] at h
    dsimp only at h
    rw [AtomicT.pure_BaseIO_eq] at h
    contradiction
  | some pair =>
    rw [found] at h
    dsimp only at h
    rw [AtomicT.map_lift_BaseIO_val] at h
    exact ⟨_, _, _, rfl, found, (phase_eq _ _).symm.trans (congrArg Observation.phase (Option.some.inj h))⟩

private theorem member {rows : Array (Entry UInt64 UInt64 String Output)} {i row}
    (found : findExact rows handle = some (i, row)) :
    row ∈ rows ∧ row.handle = handle := by
  unfold findExact findEntry at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at found
  obtain ⟨⟨_, _, _, got, rfl, rfl⟩, rfl⟩ := found
  exact ⟨Array.mem_of_getElem? got, rfl⟩

private theorem openDirectWorker_eq {lineage execution release execute attest launches}
    (opened : openDirectWorker (Output := Output) (Decision := Decision)
      lineage execution release execute attest launches s = .ok worker t) :
    ∃ entries, worker = ⟨lineage, execution, release, execute, attest, launches, none, entries, none, none⟩ := by
  unfold openDirectWorker at opened
  obtain ⟨_, _, _, rest⟩ := EIO.bind_ok opened
  obtain ⟨entries, _, _, done⟩ := EIO.bind_ok rest
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  exact ⟨entries, rfl⟩

private theorem openManagedWorkerAt_eq {lineage execution release launches boundary}
    (opened : openManagedWorkerAt (Output := Output) (Decision := Decision)
      lineage execution release launches boundary s = .ok worker t) :
    ∃ j entries, launches.managed = some j ∧
      worker = ⟨lineage, execution, release, (fun h => boundary.execute (boundary.identity h) h),
        (fun _ _ => pure false), some launches, some (j, boundary), entries, none, none⟩ := by
  unfold openManagedWorkerAt at opened
  obtain ⟨_, _, _, rest⟩ := EIO.bind_ok opened
  cases found : launches.managed <;> simp only [found] at rest
  · exact absurd (EIO.throw_ok_absurd rest) False.elim
  · rename_i j
    obtain ⟨_, _, _, post⟩ := EIO.bind_ok rest
    obtain ⟨entries, _, _, done⟩ := EIO.bind_ok post
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
    exact ⟨j, entries, rfl, rfl⟩

private theorem observe_cases {value : Observation Output}
    (h : worker.observe handle s = .ok (some value) t) :
    ∃ u y row, worker.verify s = .ok () u ∧ worker.observeLocal handle u = ⟨some row, y⟩ ∧
      row.phase = value.phase ∧ ((row = value ∧ (y = t ∨ row.reply.any (·.isOk) = false)) ∨
        (row.reply.any (·.isOk) = false ∧ row.phase ≠ .pending ∧ row.phase ≠ .held ∧
          ∃ j boundary recover permission w output,
            worker.managed = some (j, boundary) ∧ boundary.recoverResult = some recover ∧
            j.read handle.key handle.dispatch y = .ok (some permission) w ∧
            permission.identity = boundary.identity handle ∧
            recover (boundary.identity handle) handle w = .ok (some output) t ∧
            value = ⟨row.phase, some (.ok output)⟩)) := by
  unfold observe at h
  obtain ⟨_, u, check, rest⟩ := EIO.bind_ok h
  obtain ⟨_ | row, y, localIO, ret⟩ := EIO.bind_ok rest
  · cases (EIO.pure_ok ret).1
  refine ⟨u, y, row, check, EIO.lift_BaseIO_ok localIO, ?_⟩
  simp only at ret
  split at ret
  · obtain ⟨heq, rfl⟩ := EIO.pure_ok ret; cases Option.some.inj heq; exact ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩
  · rename_i need
    cases hm : worker.managed <;> simp only [hm] at ret
    · obtain ⟨heq, rfl⟩ := EIO.pure_ok ret; cases Option.some.inj heq; exact ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩
    · rename_i jb
      cases hr : jb.2.recoverResult <;> simp only [hr] at ret
      · obtain ⟨heq, rfl⟩ := EIO.pure_ok ret; cases Option.some.inj heq; exact ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩
      · obtain ⟨attempt, z, action, reply⟩ := EIO.bind_ok ret
        simp only [Bool.or_eq_true, beq_iff_eq] at need
        have noOk : row.reply.any (·.isOk) = false := Bool.eq_false_iff.mpr (fun h => need (.inl (.inl h)))
        split at reply <;> (obtain ⟨heq, rfl⟩ := EIO.pure_ok reply; cases Option.some.inj heq)
        · obtain ⟨claim, w, seen, got⟩ := OptionT.bind_some (EIO.lift_toBaseIO_ok action)
          unfold managedPermission at seen
          obtain ⟨_ | p, v, read, done⟩ := EIO.bind_ok seen
          · cases (EIO.pure_ok done).1
          obtain ⟨eq, rfl⟩ := EIO.pure_ok done
          obtain ⟨hp, same⟩ := Option.filter_eq_some_iff.mp eq
          cases hp
          have same := of_decide_eq_true same
          exact ⟨rfl, .inr ⟨noOk, fun h => need (.inl (.inr h)), fun h => need (.inr h),
            jb.1, jb.2, _, claim, v, _, rfl, hr, read, same, same ▸ got, rfl⟩⟩
        · exact ⟨rfl, .inl ⟨rfl, .inr noOk⟩⟩

private theorem local_phase {value : Observation Output}
    (h : worker.observe handle s = .ok (some value) t) :
    ∃ u row, worker.verify s = .ok () u ∧ (worker.observeLocal handle u).val = some row ∧
      row.phase = value.phase :=
  let ⟨u, _, row, v, seen, hp, _⟩ := observe_cases h
  ⟨u, row, v, congrArg ST.Out.val seen, hp⟩

end

/-- The verification call succeeds and the worker then takes its cache
lock. Project the actual entry array read under that lock to handles and
phases. This proposition describes an internal IO boundary, not a second
read of the worker at reply time. -/
public def CacheRead (worker : Worker UInt64 UInt64 String Output Decision)
    (s : World) (rows : Array (DispatchHandle × Phase)) : Prop :=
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
    (handle : DispatchHandle) (value : Observation Output) (s t : World) : Prop :=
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
  have guard_unit : ∀ {ε} {p : Prop} [Decidable p] {a : Unit} {u v : World},
      (guard p : OptionT (EIO ε) Unit).run u = .ok (some a) v ↔ p ∧ u = v := by
    intro ε p _ a u v; cases a; exact OptionT.guard_some_iff
  simp only [observeRetired, OptionT.bind_some_iff, OptionT.lift_some_iff,
    OptionT.pure_some_iff, guard_unit] at h
  obtain ⟨⟨journal, boundary⟩, _, ⟨managed, rfl⟩, launches, _, ⟨launch, rfl⟩,
    _, a, verify, win, b, hWin, _, _, ⟨chosen, rfl⟩,
    perm, c, hPerm, _, _, ⟨retired, rfl⟩,
    claim, d, found, _, _, ⟨quiet, rfl⟩,
    entries, u', created, seen, v, result, _, _, ⟨success, rfl⟩, last⟩ := h
  obtain ⟨heq, rfl⟩ := EIO.pure_ok last
  cases Option.some.inj heq
  unfold managedPermission at found
  obtain ⟨read, u, actual, checked⟩ := EIO.bind_ok found
  obtain ⟨ok, rfl⟩ := EIO.pure_ok checked
  obtain ⟨rfl, identity⟩ := Option.filter_eq_some_iff.mp ok
  rw [chosen] at hWin; rw [retired] at hPerm
  refine ⟨⟨journal, boundary, launches, a, b, c, _, claim, entries, u', managed, launch,
    verify, hWin, hPerm, actual, of_decide_eq_true identity, quiet, created, result⟩, ?_⟩
  cases hrep : value.reply with
  | none => simp [hrep] at success
  | some r => rw [hrep] at success; cases r with | error => cases success | ok out => exact ⟨out, rfl⟩

end Hydra.Agent.ExecutionAuthority.Worker
