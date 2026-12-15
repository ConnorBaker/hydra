module
public import HydraWorker.ExecutionAuthority.Observation
import HydraFoundation.EST
import all HydraWorker.ExecutionAuthority.Core
import all Init.System.ST
import all Init.System.IO
import all Init.Control.StateRef
import all Std.Sync.Mutex
import all HydraAuthority.WorkerExecution

/-! Recover the locked cache read and physical handoff from actual worker
calls. A completed handler may have lost its reply to the controller.
The IO tokens delimit local actions, not a distributed clock. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.WorkerExecution (Phase StartResult)
open Hydra.Agent.Control (DispatchHandle)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {handle : DispatchHandle} {s t : Token}

private theorem atomic_ok {α β} {m : Std.Mutex α} {body : Std.AtomicT α IO β}
    {r : β} (ok : m.atomically body s = .ok r t) :
    ∃ u, body m.ref (m.mutex.lock s).state = .ok r u ∧ (m.mutex.unlock u).state = t := by
  have expand : m.atomically body s =
      match body m.ref (m.mutex.lock s).state with
      | .ok x u => .ok x (m.mutex.unlock u).state
      | .error x u => .error x (m.mutex.unlock u).state := by
    change tryFinally (show IO β from fun _ => body m.ref (m.mutex.lock s).state) m.mutex.unlock.toIO s = _
    cases body m.ref (m.mutex.lock s).state <;> rfl
  rw [expand] at ok
  cases h : body m.ref (m.mutex.lock s).state <;> simp_all

private abbrev Atomic {α β} (m : Std.AtomicT α IO β) (ref : IO.Ref α) (s : Token) (r : β) (t : Token) := m ref s = .ok r t

private theorem atomic_bind {α β γ} {ref : IO.Ref α} {m : Std.AtomicT α IO β}
    {f : β → Std.AtomicT α IO γ} {r : γ} (h : (m >>= f) ref s = .ok r t) :
    ∃ b u, m ref s = .ok b u ∧ Atomic (f b) ref u r t :=
  (EST.bind_ok (x := m ref) (f := fun b => f b ref)).mp h

private theorem atomic_pure_bind {α β γ} (x : β) (f : β → Std.AtomicT α IO γ) :
    (pure x >>= f) = f x := rfl

private theorem read_ok {α} {ref : IO.Ref α} {rows : α}
    (h : (get : Std.AtomicT α IO α) ref s = .ok rows t) :
    (ref.get : BaseIO α) s = ⟨rows, t⟩ := by
  change EST.Out.ok ((ref.get : BaseIO α) s).val ((ref.get : BaseIO α) s).state =
    EST.Out.ok rows t at h
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj h
  rfl

/-- The worker uses a launch journal. -/
public def Journaled (worker : Worker UInt64 UInt64 String Output Decision) : Prop :=
  worker.launches.isSome

/-- The actual managed or ordinary claim invocation acquired permission for
this exact handle. Managed workers submit the configured occurrence. -/
public def Acquired (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s t : Token) : Prop :=
  match worker.managed with
  | some (journal, boundary) =>
    journal.claim handle.key handle.dispatch (boundary.identity handle) s = .ok .acquired t
  | none => ∃ journal, worker.launches = some journal ∧
      journal.claim handle.key handle.dispatch s = .ok .acquired t

private abbrev Entries (Output : Type) := Array (Entry UInt64 UInt64 String Output)

private def sample (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s : Token) (ready : Bool) (rows : Entries Output) (u : Token) : Prop :=
  ∃ a b, worker.verify s = .ok () a ∧ worker.checkFreshLaunch handle a = .ok ready b ∧
    (worker.entries.ref.get : BaseIO _) (worker.entries.mutex.lock b).state = ⟨rows, u⟩

/-- The phase of the exact matching cache entry read by Start. -/
public def StartRead (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s : Token) (p : Phase) : Prop :=
  ∃ ready rows u i row, sample worker handle s ready rows u ∧
    findExact rows handle = some (i, row) ∧ row.phase = p

private theorem stable_find {α β : Type} (xs : Array α) (key : α → β) (p : β → Bool) (i : Nat)
    (old replacement : α) (hit : xs[i]? = some old) (same : key old = key replacement) :
    (xs.set! i replacement).findIdx? (p ∘ key) = xs.findIdx? (p ∘ key) := by
  rw [← Array.findIdx?_map, ← Array.findIdx?_map]
  congr 1
  apply Array.ext_getElem?
  intro j
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_map, Array.getElem?_map, Array.getElem?_setIfInBounds]
  by_cases e : i = j
  · subst j
    rw [hit, ite_eq_left rfl, ite_eq_left (Array.getElem?_eq_some_iff.mp hit).choose]
    exact congrArg some same.symm
  · simp [e]
private theorem post_exact {Output : Type} {entries : Array (Entry UInt64 UInt64 String Output)}
    {h : DispatchHandle} {i row} (found : findExact entries h = some (i,row))
    (next : Entry UInt64 UInt64 String Output) (same : row.handle = next.handle) :
    findExact (entries.set! i next) h = some (i,next) := by
  unfold findExact findEntry at found ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at found ⊢
  obtain ⟨⟨_, prior, _, got, rfl, rfl⟩, exactHandle⟩ := found
  refine ⟨⟨_, ?_, _, ?_, rfl, rfl⟩, same.symm.trans exactHandle⟩
  · exact (stable_find entries Entry.handle (fun handle =>
      handle.key == h.key && handle.dispatch.assignment == h.dispatch.assignment)
      _ _ _ got same).trans prior
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
        ite_eq_left rfl, ite_eq_left (Array.getElem?_eq_some_iff.mp got).choose]

/-- The worker submitted its exact action to the task runtime, installed
the action and active phase and unlocked its cache. The task itself may be
pending, unsuccessful or unobserved. -/
public def Handoff (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s u v t : Token) : Prop :=
  ∃ rows i row action written, sample worker handle s true rows u ∧
    findExact rows handle = some (i, row) ∧ row.phase = .pending ∧
    let launched := IO.asTask (worker.execute handle) (prio := .dedicated) v
    launched.val = action ∧
    findExact (rows.set! i { row with phase := .active, action := some action }) handle =
      some (i, { row with phase := .active, action := some action }) ∧
    (set (rows.set! i { row with phase := .active, action := some action }) :
      Std.AtomicT (Entries Output) IO Unit) worker.entries.ref launched.state = .ok () written ∧
    (worker.entries.mutex.unlock written).state = t

/-- Every fresh start under a launch journal, including one with a lost
reply, acquired permission and posted work on the exact cache entry. -/
public theorem start_handoff
    (ok : worker.start handle s = .ok .started t)
    (journ : worker.Journaled) :
    ∃ u v, worker.Acquired handle u v ∧ worker.Handoff handle s u v t := by
  unfold start at ok
  obtain ⟨_, a, check, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨ready, b, eligible, body⟩ := EST.bind_ok.mp rest
  obtain ⟨endLock, locked, released⟩ := atomic_ok body
  obtain ⟨rows, u, got, branch⟩ := atomic_bind locked
  have read : sample worker handle s ready rows u := ⟨a, b, check, eligible, read_ok got⟩
  split at branch
  case h_2 => cases branch
  split at branch
  case isTrue => cases branch
  split at branch
  split at branch
  case h_2 => cases branch
  case h_3 => cases branch
  rename_i _ i row found _ _ next _ phase
  have eq : row.phase = .pending ∧ next = .active := by
    revert phase
    cases row.phase <;> simp [Phase.start, eq_comm]
  obtain ⟨pending, rfl⟩ := eq
  split at branch
  case isFalse => cases branch
  subst ready
  have finish (v : Token) (claim : worker.Acquired handle u v)
      (action : Atomic (do
        let task ← IO.asTask (worker.execute handle) (prio := .dedicated)
        set (rows.set! i { row with phase := .active, action := some task })
        pure StartResult.started) worker.entries.ref v .started endLock) :
      ∃ u v, worker.Acquired handle u v ∧ worker.Handoff handle s u v t := by
    obtain ⟨task, z, created, rest⟩ := atomic_bind action
    obtain ⟨_, w, wrote, done⟩ := atomic_bind rest
    change EST.Out.ok _ w = EST.Out.ok _ endLock at done
    cases done
    let launched := IO.asTask (worker.execute handle) (prio := .dedicated) v
    change EST.Out.ok launched.val launched.state = EST.Out.ok task z at created
    obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj created
    exact ⟨u, v, claim, rows, i, row, _, endLock, read, found, pending, rfl,
      post_exact found _ rfl, wrote, released⟩
  dsimp only at branch
  split at branch
  · rename_i journal boundary managed
    obtain ⟨_, v, acquired, action⟩ := atomic_bind branch
    split at action
    case isFalse => cases action
    subst_vars
    apply finish v _ action
    unfold Acquired
    rw [managed]
    exact acquired
  · rename_i noManaged
    split at branch
    · rename_i journal hasJournal
      obtain ⟨_, v, acquired, action⟩ := atomic_bind branch
      split at action
      case isFalse => cases action
      subst_vars
      apply finish v _ action
      unfold Acquired
      cases hm : worker.managed with
      | none => exact ⟨journal, hasJournal, acquired⟩
      | some pair => exact (noManaged pair.1 pair.2 hm).elim
    · rename_i absent
      unfold Journaled at journ
      cases he : worker.launches with
      | none => simp [he] at journ
      | some journal => exact (absent journal he).elim

/-- A fresh Start requires a pending entry in the locked read.
The earlier eligibility check may refer to a different state. -/
public theorem start_pending {p : Phase} (ok : worker.start handle s = .ok .started t)
    (journ : worker.Journaled) (seen : worker.StartRead handle s p) : p = .pending := by
  obtain ⟨u, v, _, rows, i, row, _, _, ⟨a, b, verify, eligible, get⟩, found, pending, _⟩ :=
    start_handoff ok journ
  obtain ⟨_, _, _, _, _, ⟨_, _, check, ready, read⟩, here, rfl⟩ := seen
  rw [verify] at check
  cases check
  rw [eligible] at ready
  cases ready
  rw [get] at read
  cases read
  rw [found] at here
  cases here
  exact pending

/-- An actual Bind recovers an existing cache entry or inserts a fresh one.
A retained claim can restore active or quiescent state directly. Only
an insertion at pending represents a new held-to-pending transition. -/
public def Attachment (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s t : Token) (inserted : Bool) (p : Phase) : Prop :=
  ∃ a rows b z, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    (worker.entries.ref.get : BaseIO _) a = ⟨rows, b⟩ ∧ (worker.entries.mutex.unlock z).state = t ∧
    match findEntry rows handle with
    | some (_, row) => inserted = false ∧ row.handle = handle ∧ row.phase = p ∧ b = z
    | none => inserted = true ∧ (p = .pending ∨ p = .active ∨ p = .quiescent) ∧
        ∃ u, (set (rows.push ⟨handle, p, none⟩) : Std.AtomicT (Entries Output) IO Unit)
          worker.entries.ref u = .ok () z

/-- Each positive Bind either recovers the exact entry or writes one of the
three possible initial phases. The statement does not require a delivered
response or rule out a second worker with a different cache. -/
public theorem bind_attachment (ok : worker.bind handle s = .ok .bound t) :
    ∃ inserted p, worker.Attachment handle s t inserted p := by
  unfold bind at ok
  obtain ⟨z, locked, released⟩ := atomic_ok ok
  obtain ⟨_, a, checked, rest⟩ := atomic_bind locked
  obtain ⟨rows, b, got, branch⟩ := atomic_bind rest
  have read := read_ok got
  cases found : findEntry rows handle with
  | some pair =>
    obtain ⟨i, row⟩ := pair
    rw [found] at branch
    simp only at branch
    have result : (if row.handle = handle then BindResult.bound else .conflict) = .bound ∧ b = z :=
      EST.Out.ok.inj branch
    simp at result
    refine ⟨false, row.phase, a, rows, b, z, checked, read, released, ?_⟩
    rw [found]
    exact ⟨rfl, result.1, rfl, result.2⟩
  | none =>
    rw [found] at branch
    simp only at branch
    obtain ⟨perm, c, _, consider⟩ := atomic_bind branch
    have pushed (p : Phase) (adm : p = .pending ∨ p = .active ∨ p = .quiescent)
        (u : Token) (done : Atomic (do
          set (rows.push ⟨handle, p, none⟩)
          pure BindResult.bound) worker.entries.ref u .bound z) :
        ∃ inserted p, worker.Attachment handle s t inserted p := by
      obtain ⟨_, _, wrote, done⟩ := atomic_bind done
      cases done
      refine ⟨true, p, a, rows, b, z, checked, read, released, ?_⟩
      rw [found]
      exact ⟨rfl, adm, _, wrote⟩
    simp only [atomic_pure_bind] at consider
    cases perm with
    | none =>
      obtain ⟨current, u, _, result⟩ := atomic_bind consider
      by_cases h : current = some handle.dispatch
      · simp only [h, ↓reduceIte] at result
        exact pushed _ (.inl rfl) u result
      · simp only [h, ↓reduceIte] at result
        cases result
    | some kind =>
      cases kind with
      | unknown => cases consider
      | retiredUnused => exact pushed _ (.inr (.inr rfl)) c consider
      | unrecorded =>
        obtain ⟨current, u, _, result⟩ := atomic_bind consider
        by_cases h : current = some handle.dispatch
        · simp only [h, ↓reduceIte] at result
          exact pushed _ (.inl rfl) u result
        · simp only [h, ↓reduceIte] at result
          cases result
      | claimed | retiredClaimed =>
        simp only at consider
        split at consider
        case h_2 => cases consider
        obtain ⟨managed, u, _, result⟩ := atomic_bind consider
        cases managed with
        | none => cases result
        | some claim =>
          exact pushed (if claim.quiescence.isSome then .quiescent else .active)
            (.inr (by split <;> simp)) u result

/-- The pending read is recoverable from the exact task submission alone. -/
public theorem Handoff.pending {u v} (handoff : worker.Handoff handle s u v t) :
    worker.StartRead handle s .pending := by
  obtain ⟨rows, i, row, _, _, read, exactEntry, phase, _⟩ := handoff
  exact ⟨true, rows, u, i, row, read, exactEntry, phase⟩

open Hydra.Agent.Recovery
open Hydra.Completion

variable {Read : Type} {store : ReservedStore UInt64 UInt64 String Decision Read}
    {journal : Journal UInt64 UInt64 String}

/-- An ordinary journaled worker claims through the supplied journal. -/
public theorem opened {execute attest}
    (opened : openWorker store execute attest (some journal) s = .ok worker t) :
    worker.Journaled ∧ ∀ (h : DispatchHandle) u v, worker.Acquired h u v ↔
      journal.claim h.key h.dispatch u = .ok .acquired v := by
  unfold openWorker at opened
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp rest
  cases done
  exact ⟨rfl, fun h u v => by simp [Acquired]⟩

/-- The managed claim and the posted action use one journal and one
boundary. The supplied boundary is responsible for performing that action. -/
public def ManagedLaunch (worker : Worker UInt64 UInt64 String Output Decision)
    (launches : Journal UInt64 UInt64 String) (claims : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output) : Prop :=
  worker.launches = some launches ∧ worker.managed = some (claims, boundary) ∧
    ∀ h, worker.execute h = boundary.execute (boundary.identity h) h

private theorem managedAt {lineage execution release boundary}
    (opened : openManagedWorkerAt lineage execution release journal boundary s = .ok worker t) :
    ∃ j, journal.managed = some j ∧ worker.ManagedLaunch journal j boundary := by
  unfold openManagedWorkerAt at opened
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp opened
  cases found : journal.managed <;> simp only [found] at rest
  · cases rest
  · rename_i j
    obtain ⟨_, _, _, post⟩ := EST.bind_ok.mp rest
    obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp post
    cases done
    exact ⟨j, rfl, rfl, rfl, fun _ => rfl⟩

/-- Opening the local worker installs the journal capability and the
boundary action together, independently of its completion guard. -/
public theorem ManagedLaunch.opened {boundary}
    (opened : openManagedWorker store journal boundary s = .ok worker t) :
    ∃ j, journal.managed = some j ∧ worker.ManagedLaunch journal j boundary :=
  managedAt opened

/-- A managed worker claims through the configured journal and boundary. -/
public theorem openedManaged {boundary}
    (opened : openManagedWorker store journal boundary s = .ok worker t) :
    worker.Journaled ∧ ∃ j, journal.managed = some j ∧
      ∀ (h : DispatchHandle) u v, worker.Acquired h u v ↔
        j.claim h.key h.dispatch (boundary.identity h) u = .ok .acquired v := by
  obtain ⟨j, found, launches, managed, _⟩ := ManagedLaunch.opened opened
  exact ⟨by simp [Journaled, launches], j, found, fun _ _ _ => by simp [Acquired, managed]⟩

variable {claims : ManagedJournal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}

/-- Preflight can withhold a start but cannot redirect the claim or the action. -/
public theorem ManagedLaunch.withLaunchCheck (route : worker.ManagedLaunch journal claims boundary)
    (check) : (worker.withLaunchCheck check).ManagedLaunch journal claims boundary := route

/-- A fresh Start consumes permission for the same full handle and identity
whose boundary action the worker posts to the task runtime. -/
public theorem ManagedLaunch.start (route : worker.ManagedLaunch journal claims boundary)
    (ok : worker.start handle s = .ok .started t) :
    ∃ u v, claims.claim handle.key handle.dispatch (boundary.identity handle) u = .ok .acquired v ∧
      worker.Handoff handle s u v t := by
  obtain ⟨u, v, acquired, posted⟩ := start_handoff ok (by simp [Journaled, route.1])
  exact ⟨u, v, by simpa [Acquired, route.2.1] using acquired, posted⟩

/-- Even if two handles have the same occurrence name, permission for just
the expected dispatch cannot authorize a different Start. -/
public theorem ManagedLaunch.wrong_handle (route : worker.ManagedLaunch journal claims boundary)
    {expected : DispatchHandle}
    (sameKey : handle.key = expected.key)
    (sameAssignment : handle.dispatch.assignment = expected.dispatch.assignment)
    (unique : ∀ (h : DispatchHandle), h.key = expected.key →
      h.dispatch.assignment = expected.dispatch.assignment → ∀ u v,
      claims.claim h.key h.dispatch (boundary.identity h) u = .ok .acquired v → h = expected)
    (different : handle ≠ expected) :
    worker.start handle s ≠ .ok .started t := by
  intro ok
  obtain ⟨u, v, claimed, _⟩ := route.start ok
  exact different (unique handle sameKey sameAssignment u v claimed)

/-- The guarded Start could not locate a cache entry for the full handle. -/
public def Missing (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s : Token) : Prop :=
  ∃ ready rows u, sample worker handle s ready rows u ∧ findExact rows handle = none

/-- A returned Start result either arises from a local read, or reports
unavailability after a cache miss. A miss is outside the attached session. -/
public theorem start_read {result} (ok : worker.start handle s = .ok result t) :
    (∃ p, worker.StartRead handle s p) ∨ (worker.Missing handle s ∧ result = .unavailable) := by
  unfold start at ok
  obtain ⟨_, a, check, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨ready, b, eligible, body⟩ := EST.bind_ok.mp rest
  obtain ⟨_, locked, _⟩ := atomic_ok body
  obtain ⟨rows, u, got, branch⟩ := atomic_bind locked
  have read : sample worker handle s ready rows u := ⟨a, b, check, eligible, read_ok got⟩
  cases found : findExact rows handle with
  | none =>
    rw [found] at branch
    cases branch
    exact .inr ⟨⟨ready, rows, _, read, found⟩, rfl⟩
  | some pair =>
    obtain ⟨i,row⟩ := pair
    exact .inl ⟨row.phase, ready, rows, u, i, row, read, found, rfl⟩


/-- An existing action reply is impossible from a pending cache entry,
even if a different worker has already consumed the same grant. -/
public theorem pending_not_existing (seen : worker.StartRead handle s .pending)
    (t : Token) : worker.start handle s ≠ .ok .existing t := by
  intro ok
  unfold start at ok
  obtain ⟨_, a, verify, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨ready, b, eligible, body⟩ := EST.bind_ok.mp rest
  obtain ⟨_, locked, _⟩ := atomic_ok body
  obtain ⟨rows, u, got, branch⟩ := atomic_bind locked
  obtain ⟨_, _, _, _, _, ⟨_, _, check, checked, read⟩, found, pending⟩ := seen
  rw [verify] at check
  cases check
  rw [eligible] at checked
  cases checked
  rw [read_ok got] at read
  cases read
  rw [found] at branch
  simp [pending, Phase.start] at branch
  split at branch
  case isFalse => cases branch
  split at branch
  case' h_2 => split at branch
  all_goals
    obtain ⟨_, _, _, result⟩ := atomic_bind branch
    split at result
    case isFalse => cases result
    obtain ⟨_, _, _, posted⟩ := atomic_bind result
    obtain ⟨_, _, _, done⟩ := atomic_bind posted
    cases done

/-- Action presence at the second, locked Start read. The preflight
check can already have failed before this read. -/
public def StartAction (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s : Token) (present : Bool) : Prop :=
  ∀ ready rows u i row, sample worker handle s ready rows u →
    findExact rows handle = some (i, row) → row.action.isSome = present

/-- An active retry reports an existing action precisely when the local
entry has one. The preflight result does not affect this reply. -/
public theorem active_retry {present : Bool} {result : StartResult}
    (ok : worker.start handle s = .ok result t)
    (seen : worker.StartRead handle s .active) (kept : worker.StartAction handle s present) :
    result = if present then .existing else .unavailable := by
  unfold start at ok
  obtain ⟨_, a, verify, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨ready, b, eligible, body⟩ := EST.bind_ok.mp rest
  obtain ⟨_, locked, _⟩ := atomic_ok body
  obtain ⟨rows, u, got, branch⟩ := atomic_bind locked
  obtain ⟨_, _, _, _, row, read, found, phase⟩ := seen
  have action := kept _ _ _ _ _ read found
  obtain ⟨_, _, check, checked, get⟩ := read
  rw [verify] at check
  cases check
  rw [eligible] at checked
  cases checked
  rw [read_ok got] at get
  cases get
  rw [found] at branch
  subst present
  cases act : row.action <;> simp [phase, act, Phase.start] at branch ⊢ <;> cases branch <;> rfl

end Hydra.Agent.ExecutionAuthority.Worker
