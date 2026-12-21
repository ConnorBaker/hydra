module

public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorker.ExecutionAuthority.Observation
public import HydraWorker.ExecutionAuthority.Core
public import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Observation
import all HydraWorker.ExecutionAuthority.Completion

namespace Hydra.Agent.ExecutionAuthority.Worker
open Hydra.Completion
open Hydra.WorkerExecution (Phase)
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP

variable {Output Decision : Type} {worker : Worker UInt64 UInt64 String Output Decision}
  {handle : DispatchHandle} {s t : World}

section
set_option experimental.vcgen true

private theorem phase_eq (row : Entry UInt64 UInt64 String Output) (s : World) :
    (row.observe s).val.phase = row.phase := by
  refine Triple.of_BaseIO (x := row.observe) (s := s) (a := (row.observe s).val) (t := (row.observe s).state) rfl ?_
  unfold Entry.observe; vcgen; all_goals rename_i _ heq _; rw [← heq]

private theorem local_read {value : Observation Output}
    (h : (worker.observeLocal handle s).val = some value) :
    ∃ entries i row,
      (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock s).state).val = entries ∧
      findExact entries handle = some (i, row) ∧ row.phase = value.phase := by
  unfold observeLocal at h
  rw [Mutex.atomically_BaseIO_val, AtomicT.bind_apply, AtomicT.get_apply, BaseIO.bind_eq] at h
  cases found : findExact (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock s).state).val handle with
  | none => simp [found, AtomicT.pure_BaseIO_eq] at h
  | some _ =>
    simp only [found, AtomicT.map_lift_BaseIO_val] at h
    exact ⟨_, _, _, rfl, found, (phase_eq _ _).symm.trans (congrArg Observation.phase (Option.some.inj h))⟩

private theorem member {rows : Array (Entry UInt64 UInt64 String Output)} {i row}
    (found : findExact rows handle = some (i, row)) : row ∈ rows ∧ row.handle = handle := by
  simp only [findExact, findEntry, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.filter_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at found
  obtain ⟨⟨_, _, _, got, rfl, rfl⟩, rfl⟩ := found; exact ⟨Array.mem_of_getElem? got, rfl⟩

private theorem openDirectWorker_eq {lineage execution release execute attest launches}
    (opened : openDirectWorker (Output := Output) (Decision := Decision)
      lineage execution release execute attest launches s = .ok worker t) :
    ∃ entries, worker = ⟨lineage, execution, release, execute, attest, launches, none, entries, none, none⟩ := by
  change id _; apply Triple.of_ok opened; unfold openDirectWorker; vcgen; subst_vars; exact ⟨_, rfl⟩

private theorem openManagedWorkerAt_eq {lineage execution release launches boundary}
    (opened : openManagedWorkerAt (Output := Output) (Decision := Decision)
      lineage execution release launches boundary s = .ok worker t) :
    ∃ j entries, launches.managed = some j ∧
      worker = ⟨lineage, execution, release, (fun h => boundary.execute (boundary.identity h) h),
        (fun _ _ => pure false), some launches, some (j, boundary), entries, none, none⟩ := by
  change id _; apply Triple.of_ok opened; unfold openManagedWorkerAt; (vcgen; simp_all)
  exact ⟨_, ‹_ = worker›.symm⟩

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
  unfold observe at h; obtain ⟨_, u, check, rest⟩ := EIO.bind_ok h
  obtain ⟨_ | row, y, localIO, ret⟩ := EIO.bind_ok rest; · cases (EIO.pure_ok ret).1
  refine ⟨u, y, row, check, EIO.lift_BaseIO_ok localIO, ?_⟩
  have ret_eq : ∀ {v z}, (pure v : EIO IO.Error _) z = .ok (some value) t → v = some value ∧ z = t :=
    fun h => EIO.pure_ok h
  simp only at ret; split at ret
  · obtain ⟨⟨⟩, rfl⟩ := ret_eq ret; exact ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩
  · rename_i need
    cases hm : worker.managed <;> simp only [hm] at ret
    · obtain ⟨⟨⟩, rfl⟩ := ret_eq ret; exact ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩
    · rename_i jb; cases hr : jb.2.recoverResult <;> simp only [hr] at ret
      · obtain ⟨⟨⟩, rfl⟩ := ret_eq ret; exact ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩
      · obtain ⟨_, z, action, reply⟩ := EIO.bind_ok ret
        simp only [Bool.or_eq_true, beq_iff_eq] at need
        have noOk : row.reply.any (·.isOk) = false := Bool.eq_false_iff.mpr fun h => need (.inl (.inl h))
        split at reply <;> (obtain ⟨⟨⟩, rfl⟩ := ret_eq reply)
        · obtain ⟨claim, w, seen, got⟩ := OptionT.bind_some (EIO.lift_toBaseIO_ok action)
          unfold managedPermission at seen
          obtain ⟨_ | p, v, read, done⟩ := EIO.bind_ok seen; · cases (EIO.pure_ok done).1
          obtain ⟨eq, rfl⟩ := EIO.pure_ok done; obtain ⟨⟨⟩, same⟩ := Option.filter_eq_some_iff.mp eq
          have same := of_decide_eq_true same
          exact ⟨rfl, .inr ⟨noOk, fun h => need (.inl (.inr h)), fun h => need (.inr h),
            jb.1, jb.2, _, claim, v, _, rfl, hr, read, same, same ▸ got, rfl⟩⟩
        · exact ⟨rfl, .inl ⟨rfl, .inr noOk⟩⟩

private theorem local_phase {value : Observation Output}
    (h : worker.observe handle s = .ok (some value) t) :
    ∃ u row, worker.verify s = .ok () u ∧ (worker.observeLocal handle u).val = some row ∧
      row.phase = value.phase :=
  let ⟨u, _, row, v, seen, hp, _⟩ := observe_cases h; ⟨u, row, v, congrArg ST.Out.val seen, hp⟩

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
  exact ⟨_, ⟨u, verified, rfl⟩, Array.mem_map.mpr ⟨entry, eq ▸ present, Prod.ext owner (same.trans phase)⟩⟩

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
    claim.identity = boundary.identity handle ∧ claim.quiescence.isSome ∧
    (Std.Mutex.new #[⟨handle, Phase.quiescent, none⟩] : IO _) d = .ok entries u ∧
    ({ worker with entries } : Worker UInt64 UInt64 String Output Decision).observe handle u = .ok (some value) t

/-- An unavailable winner, launch record, or quiescence receipt cannot
supply historical evidence. No release or current path check is implied. -/
public theorem observeRetired_source
    {winner : Hydra.Completion.Key → IO (Option (Hydra.Completion.GrantRecovery.Dispatch UInt64 UInt64 String))}
    {value : Observation Output} (h : worker.observeRetired winner handle s = .ok (some value) t) :
    worker.RetiredRead winner handle value s t ∧ ∃ output, value.reply = some (.ok output) := by
  change id _; apply Triple.of_OptionT_some h; set_option experimental.vcgen true in vcgen
  repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff, OptionT.pure_some_iff] at *
  rename_i hmanage hlaunch _ _ _ hreply hq hret hwin _
  obtain ⟨hm, rfl⟩ := hmanage; obtain ⟨hl, rfl⟩ := hlaunch; obtain ⟨hrep_ok, rfl⟩ := hreply
  obtain ⟨hq, rfl⟩ := hq; obtain ⟨_, rfl⟩ := hret; obtain ⟨_, rfl⟩ := hwin; subst_vars
  obtain ⟨_ | claim, _, hread, hdone⟩ := EIO.bind_ok (‹managedPermission _ _ _ _ = EST.Out.ok (some _) _›)
  · cases (EIO.pure_ok hdone).1
  obtain ⟨heq, rfl⟩ := EIO.pure_ok hdone; obtain ⟨⟨⟩, identity⟩ := Option.filter_eq_some_iff.mp heq
  refine ⟨⟨_, _, _, _, _, _, _, _, _, _, hm, hl, ‹_›, ‹_›, ‹_›, hread, of_decide_eq_true identity, hq, ‹_›, ‹_›⟩, ?_⟩
  rcases hrep : value.reply with _ | (_ | out) <;> simp [hrep, Except.toBool] at hrep_ok ⊢

/-- Specialize a shared guard to one dispatch. -/
public theorem UsesExecution.atHandle {authority : Execution UInt64 UInt64 String Decision}
    (uses : worker.UsesExecution authority) (handle : DispatchHandle) : worker.UsesExecutionAt handle authority := uses handle

/-- The actual call uses the key, claimant and assignment from this handle.
The selected guard may also retain the entire dispatch. -/
@[expose] public def Guard (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (decision : Decision) (receipt : Authorized.ResolveResult) (s t : World) : Prop :=
  ∃ authority, worker.UsesExecutionAt handle authority ∧
    authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision s = .ok receipt t

/-- Once the installed authority is pinned, the guard names exactly its
resolve call, with no additional IO between that response and the return. -/
public theorem Guard.call_at {authority : Execution UInt64 UInt64 String Decision}
    {decision : Decision} {receipt : Authorized.ResolveResult}
    (guard : worker.Guard handle decision receipt s t) (uses : worker.UsesExecutionAt handle authority) :
    authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision s = .ok receipt t := by
  obtain ⟨other, pinned, called⟩ := guard; rwa [← pinned.symm.trans uses]

/-- A single shared execution authority also determines the guard for this handle. -/
public theorem Guard.call {authority : Execution UInt64 UInt64 String Decision}
    {decision : Decision} {receipt : Authorized.ResolveResult}
    (guard : worker.Guard handle decision receipt s t) (uses : worker.UsesExecution authority) :
    authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision s = .ok receipt t :=
  guard.call_at (uses.atHandle handle)

/-- Every proposal runs the installed guard after observation and classification.
Even a failed call returns its exact error and final world to the worker. -/
public theorem complete_attempt {classify : Except IO.Error Output → IO (Option Decision)}
    {decision : Decision} {result : Except IO.Error Authorized.ResolveResult}
    (called : worker.complete handle classify s = .ok (.proposed decision result) t) :
    ∃ observed reply u v, worker.observe handle s = .ok (some observed) u ∧
      (∃ rows, worker.CacheRead s rows ∧ (handle, observed.phase) ∈ rows) ∧
      observed.reply = some reply ∧ classify reply u = .ok (some decision) v ∧
      ∀ authority, worker.UsesExecutionAt handle authority →
        authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision v =
          match (generalizing := false) result with | .ok receipt => .ok receipt t | .error err => .error err t := by
  change id _; apply Triple.of_ok called; unfold complete; set_option experimental.vcgen true in vcgen
  all_goals try contradiction
  all_goals
    subst_vars; cases ‹CompletionResult.proposed _ _ = _›
    refine ⟨_, _, _, _, ‹worker.observe _ _ = _›, observe_cache ‹worker.observe _ _ = _›,
      ‹Observation.reply _ = some _›, ‹classify _ _ = .ok (some _) _›, fun authority uses => ?_⟩
    rw [← (uses : worker.execution handle = authority)]; exact ‹(worker.execution _).resolve _ _ _ _ _ = _›

/-- Invert a proposal carrying a returned guard receipt. The local reply
may be an error if the classifier accepts one. The observed phase belongs
to the exact cache read and need not persist through classification. -/
public theorem complete_proposed {classify : Except IO.Error Output → IO (Option Decision)}
    {decision : Decision} {receipt : Authorized.ResolveResult}
    (called : worker.complete handle classify s = .ok (.proposed decision (.ok receipt)) t) :
    ∃ observed reply u v, worker.observe handle s = .ok (some observed) u ∧
      (∃ rows, worker.CacheRead s rows ∧ (handle, observed.phase) ∈ rows) ∧
      observed.reply = some reply ∧ classify reply u = .ok (some decision) v ∧
      worker.Guard handle decision receipt v t := by
  obtain ⟨seen, reply, u, v, obs, cache, found, policy, guard⟩ := complete_attempt called
  exact ⟨seen, reply, u, v, obs, cache, found, policy, _, rfl, guard _ rfl⟩

/-- A successful ordinary opening installs the supplied ledger's execution
methods. This identifies the interface without assuming its effects. -/
public theorem ordinary_uses_execution {Read : Type} {ledger : ReservedStore UInt64 UInt64 String Decision Read}
    {execute : DispatchHandle → IO Output} {attest : DispatchHandle → IO Bool}
    {launches : Option (Recovery.Journal UInt64 UInt64 String)}
    (h : openWorker ledger execute attest launches s = .ok worker t) : worker.UsesExecution ledger.execution := by
  obtain ⟨_, rfl⟩ := openDirectWorker_eq h; exact fun _ => rfl

/-- A managed worker may use a different guard for each exact dispatch. -/
public theorem managed_uses_execution_at {lineage execution release} {launches : Recovery.Journal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    (h : openManagedWorkerAt lineage execution release launches boundary s = .ok worker t) (handle : DispatchHandle) :
    worker.UsesExecutionAt handle (execution handle) := by
  obtain ⟨_, _, _, rfl⟩ := openManagedWorkerAt_eq h; rfl

/-- Managed opening also keeps this ledger's execution authority. -/
public theorem managed_uses_execution {Read : Type} {ledger : ReservedStore UInt64 UInt64 String Decision Read}
    {launches : Recovery.Journal UInt64 UInt64 String} {boundary : ManagedExecution UInt64 UInt64 String Output}
    (h : openManagedWorker ledger launches boundary s = .ok worker t) : worker.UsesExecution ledger.execution :=
  fun handle => managed_uses_execution_at h handle

/-- Adding a launch check preserves a dispatch-specific guard. -/
public theorem UsesExecutionAt.withLaunchCheck {authority : Execution UInt64 UInt64 String Decision}
    (uses : worker.UsesExecutionAt handle authority) (check : DispatchHandle → IO Bool) :
    (worker.withLaunchCheck check).UsesExecutionAt handle authority := uses

/-- Adding a launch check preserves the installed guard. -/
public theorem UsesExecution.withLaunchCheck {authority : Execution UInt64 UInt64 String Decision}
    (uses : worker.UsesExecution authority) (check : DispatchHandle → IO Bool) :
    (worker.withLaunchCheck check).UsesExecution authority := uses

/-- A terminal-failure policy also leaves the guard unchanged. -/
public theorem UsesExecution.withTerminalJoinedFailure
    {plain : Worker UInt64 UInt64 String Output} {authority : Execution UInt64 UInt64 String}
    (uses : plain.UsesExecution authority) (claimant : UInt64) :
    (plain.withTerminalJoinedFailure claimant).UsesExecution authority := uses
end Hydra.Agent.ExecutionAuthority.Worker
