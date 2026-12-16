module
public import HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Observation
import all HydraWorker.ExecutionAuthority.Core
import all Init.System.ST
import all Init.System.IO
import all Init.Control.StateRef
import all Std.Sync.Mutex
import HydraFoundation.EST

/-! Relate a worker's successful observation to the action it handed off.
An active task can still be running or have failed when a managed lookup
supplies a result. Neither source establishes quiescence. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase)

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {Output Decision : Type} {worker : Worker UInt64 UInt64 String Output Decision}
    {h : DispatchHandle} {s t a b : Token}

/-- A managed recovery is a second source of positive replies. Record both
the actual permission read and the successful call for the same identity. -/
public def Recovered (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (output : Output) (s t : Token) : Prop :=
  ∃ j boundary recover permission u,
    worker.managed = some (j, boundary) ∧ boundary.recoverResult = some recover ∧
    j.read h.key h.dispatch s = .ok (some permission) u ∧
    permission.identity = boundary.identity h ∧
    recover (boundary.identity h) h u = .ok (some output) t

/-- With a claimed launch, the journal read and callback reuse the exact
occurrence passed to the managed claim. -/
public theorem Recovered.calls {output u v} (saved : worker.Recovered h output a b)
    (claimed : worker.Acquired h u v) :
    ∃ (j : Recovery.ManagedJournal UInt64 UInt64 String)
        (boundary : ManagedExecution UInt64 UInt64 String Output), ∃ recover permission x,
      boundary.recoverResult = some recover ∧
      j.claim h.key h.dispatch (boundary.identity h) u = .ok .acquired v ∧
      j.read h.key h.dispatch a = .ok (some permission) x ∧
      permission.identity = boundary.identity h ∧
      recover (boundary.identity h) h x = .ok (some output) b := by
  obtain ⟨j, m, recover, permission, x, route, configured, read, same, result⟩ := saved
  unfold Acquired at claimed
  rw [route] at claimed
  exact ⟨j, m, recover, permission, x, configured, claimed, read, same, result⟩

private theorem recovery {j : Recovery.ManagedJournal UInt64 UInt64 String}
    {m : ManagedExecution UInt64 UInt64 String Output} {recover output}
    (managed : worker.managed = some (j, m))
    (configured : m.recoverResult = some recover)
    (ok : (do
      let some claim ← managedPermission j m h | return none
      recover claim.identity h : IO (Option Output)) a = .ok (some output) b) :
    worker.Recovered h output a b := by
  obtain ⟨someClaim, u, seen, got⟩ := EST.bind_ok.mp ok
  obtain _ | claim := someClaim
  · cases got
  unfold managedPermission at seen
  obtain ⟨value, v, read, done⟩ := EST.bind_ok.mp seen
  cases value with
  | none => cases done
  | some p =>
    change EST.Out.ok ((some p).filter fun x => decide (x.identity = m.identity h)) v =
      EST.Out.ok (some claim) u at done
    obtain ⟨eq, rfl⟩ := EST.Out.ok.inj done
    simp only [Option.filter_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at eq
    obtain ⟨rfl, same⟩ := eq
    exact ⟨_, _, _, _, _, managed, configured, read, same, same ▸ got⟩

private theorem lift_ok {α} {f : IO α} {x : α}
    (eq : (liftM f.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok x) t) :
    f s = .ok x t := by
  change EST.Out.ok (f.toBaseIO s).val (f.toBaseIO s).state =
    EST.Out.ok (.ok x) t at eq
  unfold EIO.toBaseIO at eq
  cases e : f s <;> simp_all

private theorem recover_or_local {phase : Phase} {output : Output}
    (observed : worker.observe h a = .ok (some ⟨phase, some (.ok output)⟩) b) :
    ∃ x y row, worker.verify a = .ok () x ∧ worker.observeLocal h x = ⟨some row, y⟩ ∧
      row.phase = phase ∧ ((row.reply = some (.ok output) ∧ y = b) ∨
        (row.reply.any (·.isOk) = false ∧ worker.Recovered h output y b)) := by
  unfold observe at observed
  obtain ⟨_, x, valid, rest⟩ := EST.bind_ok.mp observed
  obtain ⟨seen, y, localIO, result⟩ := EST.bind_ok.mp rest
  cases seen with
  | none => cases result
  | some row =>
    change EST.Out.ok (worker.observeLocal h x).val (worker.observeLocal h x).state =
      EST.Out.ok (some row) y at localIO
    obtain ⟨value, rfl⟩ := EST.Out.ok.inj localIO
    refine ⟨x, _, row, valid, by rw [← value], ?_⟩
    simp only at result
    split at result
    · cases result; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · rename_i need
      cases managed : worker.managed with
      | none => rw [managed] at result; cases result; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      | some pair =>
        obtain ⟨j,m⟩ := pair
        rw [managed] at result
        simp only at result
        cases configured : m.recoverResult with
        | none => rw [configured] at result; cases result; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
        | some recover =>
          rw [configured] at result
          obtain ⟨attempt, z, action, returned⟩ := EST.bind_ok.mp result
          split at returned
          · cases returned
            refine ⟨rfl, .inr ⟨by simp at need; exact need.1.1, ?_⟩⟩
            exact recovery managed configured (lift_ok action)
          · cases returned; simp at need; exact Bool.noConfusion (show true = false from need.1.1)

/-- The first exact hit retains its action between the Start write
and the observation's locked read. Require phase continuity separately
when no retirement intervenes. Index and unrelated entries can change.
Task equality in Lean is extensional. Retention of the physical task and
faithful readiness samples remain runtime obligations. -/
public def Carries (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (s t a : Token) (keepPhase : Bool) : Prop :=
  ∀ rows i row u v written x,
    sample worker h s true rows u →
    findExact rows h = some (i, row) →
    row.phase = .pending →
    worker.Acquired h u v →
    let launched := IO.asTask (worker.execute h) (prio := .dedicated) v
    let updated := rows.set! i { row with phase := .active, action := some launched.val }
    (set updated : Std.AtomicT (Entries Output) IO Unit)
      worker.entries.ref launched.state = .ok () written →
    (worker.entries.mutex.unlock written).state = t →
    worker.verify a = .ok () x →
    ∀ m before n after, findExact updated h = some (m, before) →
      findExact ((worker.entries.ref.get : BaseIO _) (worker.entries.mutex.lock x).state).val h =
        some (n, after) → after.action = before.action ∧ (keepPhase → after.phase = before.phase)

private theorem get_row {row : Entry UInt64 UInt64 String Output} {i x value}
    (hit : findExact ((worker.entries.ref.get : BaseIO _) (worker.entries.mutex.lock x).state).val h =
      some (i,row))
    (seen : (worker.observeLocal h x).val = some value) :
    value = (row.observe ((worker.entries.ref.get : BaseIO _)
      (worker.entries.mutex.lock x).state).state).val := by
  unfold observeLocal at seen
  rw [locked, read_bind, hit] at seen
  exact (Option.some.inj seen).symm

/-- Sample the task posted by the worker. -/
@[expose] public def Sampled (task : Task (Except IO.Error Output)) (x : Token) :
    Option (Except IO.Error Output) :=
  let check := IO.hasFinished task x
  if check.val then some (IO.wait task check.state).val else none

private theorem sample_action {row : Entry UInt64 UInt64 String Output}
    {task : Task (Except IO.Error Output)} (action : row.action = some task) (x : Token) :
    (row.observe x).val.reply = Sampled task x := by
  unfold Entry.observe Sampled
  rw [action]
  simp only [st_bind]
  cases IO.hasFinished task x with
  | mk done u => cases done <;> rfl

/-- Task submitted at this worker and claim boundary. -/
public def submitted (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (v : Token) : Task (Except IO.Error Output) :=
  (IO.asTask (worker.execute h) (prio := .dedicated) v).val

/-- The cache verification, point just after reading under lock, and local
observation result before any attempt to recover managed output. -/
public def AtSample (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (a x y : Token) : Prop :=
  ∃ z, worker.verify a = .ok () z ∧
    ((worker.entries.ref.get : BaseIO _) (worker.entries.mutex.lock z).state).state = x ∧
    (worker.observeLocal h z).state = y

/-- Provenance of a successful worker result, including its task and the
actual sample boundary. Recovery can mask an unfinished or failed action. -/
@[expose] public def Origin (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (output : Output) (s t a b : Token) : Prop :=
  ∃ u v x y, worker.Acquired h u v ∧ worker.Handoff h s u v t ∧ worker.AtSample h a x y ∧
    ((Sampled (worker.submitted h v) x = some (.ok output) ∧ y = b) ∨
      ((Sampled (worker.submitted h v) x).any (·.isOk) = false ∧ worker.Recovered h output y b))

/-- Derive the phase and the alternative sources of a positive reply. -/
public theorem start_origin {keepPhase : Bool} {phase : Phase} {output : Output}
    (began : worker.start h s = .ok .started t)
    (journal : worker.Journaled)
    (preserved : worker.Carries h s t a keepPhase)
    (observed : worker.observe h a = .ok (some ⟨phase, some (.ok output)⟩) b) :
    (keepPhase → phase = .active) ∧ worker.Origin h output s t a b := by
  obtain ⟨u, v, claimed, handed⟩ := start_handoff began journal
  obtain ⟨x, y, localRow, valid, seen, eq, why⟩ := recover_or_local observed
  have prior := handed
  obtain ⟨rows, i, row, action, written, read, old, pending, rfl, hit, write, release⟩ := prior
  have snapshot := congrArg ST.Out.val seen
  obtain ⟨_, n, after, rfl, found, _⟩ := local_read snapshot
  obtain ⟨task, unchanged⟩ := preserved rows i row u v written x read old pending claimed write release
    valid _ _ _ _ hit found
  have obs := get_row found snapshot
  subst localRow
  rw [sample_action task] at why
  exact ⟨fun kept => eq.symm.trans ((phase_eq _ _).trans (unchanged kept)), u, v, _, y, claimed,
    handed, ⟨x, valid, rfl, congrArg ST.Out.state seen⟩, why⟩

/-- A locked cache image in array order. Include every entry so that a
read cannot silently skip an earlier conflicting binding. Task equality
still needs a physical interpretation at the runtime. -/
public abbrev CacheImage (Output : Type) :=
  Array (DispatchHandle × Phase × Option (Task (Except IO.Error Output)))

private def image (rows : Entries Output) : CacheImage Output :=
  rows.map fun row => (row.handle, row.phase, row.action)

private def entriesOf (snapshot : CacheImage Output) : Entries Output :=
  snapshot.map fun (h, p, action) => ⟨h, p, action⟩

private theorem restore (rows : Entries Output) : entriesOf (image rows) = rows := by
  simp [entriesOf, image, Array.map_map, Function.comp_def]

/-- Interpret the actual write of a successful Start in the provider's
cache history. Existence of that write follows separately from handoff. -/
public def Posted (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (s t : Token) (snapshot : CacheImage Output) : Prop :=
  ∀ rows i row u v written,
    sample worker h s true rows u →
    findExact rows h = some (i, row) →
    row.phase = .pending →
    worker.Acquired h u v →
    let launched := IO.asTask (worker.execute h) (prio := .dedicated) v
    let updated := rows.set! i { row with phase := .active, action := some launched.val }
    (set updated : Std.AtomicT (Entries Output) IO Unit)
      worker.entries.ref launched.state = .ok () written →
    (worker.entries.mutex.unlock written).state = t →
    image updated = snapshot

/-- Bind verifies inside the lock. -/
public def BindInput (worker : Worker UInt64 UInt64 String Output Decision)
    (s : Token) (snapshot : CacheImage Output) : Prop :=
  ∀ x, worker.verify (worker.entries.mutex.lock s).state = .ok () x →
    image ((worker.entries.ref.get : BaseIO _) x).val = snapshot

/-- Observe takes the lock after verification. -/
public def ObserveInput (worker : Worker UInt64 UInt64 String Output Decision)
    (s : Token) (snapshot : CacheImage Output) : Prop :=
  ∀ x, worker.verify s = .ok () x →
    image ((worker.entries.ref.get : BaseIO _) (worker.entries.mutex.lock x).state).val = snapshot

variable {snapshot : CacheImage Output}

private theorem Posted.hit (posted : worker.Posted h s t snapshot)
    (start : worker.start h s = .ok .started t) (journal : worker.Journaled) :
    ∃ i row, findExact (entriesOf snapshot) h = some (i, row) ∧ row.phase = .active := by
  obtain ⟨u, v, claimed, rows, i, row, action, written, read, old, pending, rfl, hit, write, release⟩ :=
    start_handoff start journal
  rw [← posted rows i row u v written read old pending claimed write release, restore]
  exact ⟨_, _, hit, rfl⟩

/-- Reading back the posted array forces an exact repeat, excluding a
restored active binding with no local task. -/
public theorem Posted.rebound (posted : worker.Posted h s t snapshot)
    (start : worker.start h s = .ok .started t) (journal : worker.Journaled)
    (seen : worker.BindInput a snapshot) {inserted phase}
    (attached : worker.Attachment h a b inserted phase) :
    inserted = false ∧ phase = .active := by
  obtain ⟨i, row, hit, active⟩ := posted.hit start journal
  obtain ⟨x, rows, _, _, verified, read, _, found⟩ := attached
  rw [← seen x verified, read, restore] at hit
  obtain ⟨prior, _⟩ := Option.filter_eq_some_iff.mp hit
  rw [prior] at found
  exact ⟨found.1, found.2.2.1.symm.trans active⟩

/-- A positive observation samples the active phase at that locked read.
Managed result recovery cannot change this phase. -/
public theorem Posted.observed (posted : worker.Posted h s t snapshot)
    (start : worker.start h s = .ok .started t) (journal : worker.Journaled)
    (input : worker.ObserveInput a snapshot) {seen}
    (read : worker.observe h a = .ok (some seen) b) : seen.phase = .active := by
  obtain ⟨i, row, hit, active⟩ := posted.hit start journal
  obtain ⟨x, _, check, value, same⟩ := local_phase read
  obtain ⟨_, _, _, rfl, found, phase⟩ := local_read value
  rw [← input x check, restore] at hit
  cases hit.symm.trans found
  exact same.symm.trans (phase.symm.trans active)

/-- The task and phase in the observed entry follow from the two actual
cache operations and the last-write interpretation of their images. -/
public theorem Posted.carries (posted : worker.Posted h s t snapshot)
    (input : worker.ObserveInput a snapshot) : worker.Carries h s t a true := by
  intro rows i row u v written x read old pending claimed launched updated write release verified m before n after first second
  have same := congrArg entriesOf ((posted rows i row u v written read old pending claimed write release).trans
    (input x verified).symm)
  rw [restore, restore] at same
  rw [← same] at second
  cases first.symm.trans second
  exact ⟨rfl, fun _ => rfl⟩

end Hydra.Agent.ExecutionAuthority.Worker
