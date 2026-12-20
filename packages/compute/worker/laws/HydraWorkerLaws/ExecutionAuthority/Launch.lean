module
public import HydraWorker.ExecutionAuthority.Observation
public import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
import all HydraWorker.ExecutionAuthority.Core
import all HydraAuthority.WorkerExecution
public import HydraWorkerLaws.ExecutionAuthority.Observation
import all HydraWorkerLaws.ExecutionAuthority.Observation

/-! Recover the locked cache read and physical handoff from actual worker
calls. A completed handler may have lost its reply to the controller.
The IO tokens delimit local actions, not a distributed clock. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.WorkerExecution (Phase StartResult)
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {handle : DispatchHandle} {s t : World}

/-- The worker uses a launch journal. -/
public def Journaled (worker : Worker UInt64 UInt64 String Output Decision) : Prop :=
  worker.launches.isSome

/-- The actual managed or ordinary claim invocation acquired permission for
this exact handle. Managed workers submit the configured occurrence. -/
public def Acquired (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s t : World) : Prop :=
  match worker.managed with
  | some (journal, boundary) =>
    journal.claim handle.key handle.dispatch (boundary.identity handle) s = .ok .acquired t
  | none => ∃ journal, worker.launches = some journal ∧
      journal.claim handle.key handle.dispatch s = .ok .acquired t

private abbrev Entries (Output : Type) := Array (Entry UInt64 UInt64 String Output)

private def sample (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s : World) (ready : Bool) (rows : Entries Output) (u : World) : Prop :=
  ∃ a b, worker.verify s = .ok () a ∧ worker.checkFreshLaunch handle a = .ok ready b ∧
    ((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock b).state = ⟨rows, u⟩

/-- The phase of the exact matching cache entry read by Start. -/
public def StartRead (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s : World) (p : Phase) : Prop :=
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
    (handle : DispatchHandle) (s u v t : World) : Prop :=
  ∃ rows i row action written, sample worker handle s true rows u ∧
    findExact rows handle = some (i, row) ∧ row.phase = .pending ∧
    let launched := IO.asTask (worker.execute handle) (prio := .dedicated) v
    launched.val = action ∧
    findExact (rows.set! i { row with phase := .active, action := some action }) handle =
      some (i, { row with phase := .active, action := some action }) ∧
    (set (rows.set! i { row with phase := .active, action := some action }) :
      Std.AtomicT (Entries Output) IO Unit) (Mutex.ref worker.entries) launched.state = .ok () written ∧
    (worker.entries.mutex.unlock written).state = t

private theorem sample_unique {r1 r2 : Bool} {xs1 xs2 : Entries Output} {u1 u2 : World}
    (s1 : sample worker handle s r1 xs1 u1) (s2 : sample worker handle s r2 xs2 u2) :
    r1 = r2 ∧ xs1 = xs2 ∧ u1 = u2 := by
  obtain ⟨_, _, v1, e1, g1⟩ := s1; obtain ⟨_, _, v2, e2, g2⟩ := s2
  cases v1.symm.trans v2; cases e1.symm.trans e2; cases g1.symm.trans g2; exact ⟨rfl, rfl, rfl⟩

private theorem set_EIO_of_ref {ε α : Type} {v : α} {r : IO.Ref α} {u z : World}
    (h : ST.Ref.set (m := BaseIO) r v u = { val := (), state := z }) :
    (set v : Std.AtomicT α (EIO ε) Unit) r u = .ok () z := by
  rw [AtomicT.set_EIO_eq]; exact congrArg (fun x : ST.Out IO.RealWorld Unit => EST.Out.ok () x.state) h

section
set_option experimental.vcgen true

/-- Every fresh start under a launch journal, including one with a lost
reply, acquired permission and posted work on the exact cache entry. -/
public theorem start_handoff
    (ok : worker.start handle s = .ok .started t)
    (journ : worker.Journaled) :
    ∃ u v, worker.Acquired handle u v ∧ worker.Handoff handle s u v t := by
  apply Triple.of_ok (P := id (∃ u v, worker.Acquired handle u v ∧ worker.Handoff handle s u v t)) ok
  unfold start
  vcgen
  all_goals dsimp only [id]
  all_goals try contradiction
  all_goals try {
    subst_vars
    have hcontra := ‹∀ (j : Recovery.Journal UInt64 UInt64 String), worker.launches = some j → False›
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (by simpa [Journaled] using journ)
    exact False.elim (hcontra j hj)
  }
  all_goals try {
    have hpend : (‹Entry UInt64 UInt64 String Output›).phase = .pending := by
      cases hp : (‹Entry UInt64 UInt64 String Output›).phase <;> simp_all [Phase.start]
    simp_all [Phase.start]
  }
  all_goals
    have hpend : (‹Entry UInt64 UInt64 String Output›).phase = .pending := by
      cases hp : (‹Entry UInt64 UInt64 String Output›).phase <;> simp_all [Phase.start]
    subst_vars
    refine ⟨_, _, ?_, _, _, _, _, _, ⟨_, _, ‹_›, ‹_›, ‹_›⟩, ‹_›, hpend,
      congrArg (fun x : ST.Out IO.RealWorld (Task (Except IO.Error Output)) => x.val)
        ‹(worker.execute handle).asTask Task.Priority.dedicated _ = _›,
      post_exact (row := ‹Entry UInt64 UInt64 String Output›) ‹_› _ rfl, by
        simp only [Phase.start, hpend] at *
        rw [Array.set!_eq_setIfInBounds]
        simp only [‹(worker.execute handle).asTask Task.Priority.dedicated _ = _›]
        exact set_EIO_of_ref (ε := IO.Error) (by assumption),
      rfl⟩
  · unfold Acquired; rw [‹worker.managed = some _›]
    exact ‹Recovery.ManagedJournal.claim _ _ _ _ _ = .ok .acquired _›
  · unfold Acquired
    cases hm : worker.managed
    · exact ⟨_, ‹worker.launches = some _›, ‹Recovery.Journal.claim _ _ _ _ = .ok .acquired _›⟩
    · exact absurd hm (‹∀ j b, worker.managed = some (j, b) → False› _ _)

/-- A fresh Start requires a pending entry in the locked read.
The earlier eligibility check may refer to a different state. -/
public theorem start_pending {p : Phase} (ok : worker.start handle s = .ok .started t)
    (journ : worker.Journaled) (seen : worker.StartRead handle s p) : p = .pending := by
  obtain ⟨_, _, _, rows, i, row, _, _, s1, found, pending, _⟩ := start_handoff ok journ
  obtain ⟨_, _, _, _, _, s2, here, rfl⟩ := seen
  obtain ⟨_, rfl, _⟩ := sample_unique s1 s2
  cases found.symm.trans here; exact pending

/-- An actual Bind recovers an existing cache entry or inserts a fresh one.
A retained claim can restore active or quiescent state directly. Only
an insertion at pending represents a new held-to-pending transition. -/
public def Attachment (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s t : World) (inserted : Bool) (p : Phase) : Prop :=
  ∃ a rows b z, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ (worker.entries.mutex.unlock z).state = t ∧
    match findEntry rows handle with
    | some (_, row) => inserted = false ∧ row.handle = handle ∧ row.phase = p ∧ b = z
    | none => inserted = true ∧ (p = .pending ∨ p = .active ∨ p = .quiescent) ∧
        ∃ u, (set (rows.push ⟨handle, p, none⟩) : Std.AtomicT (Entries Output) IO Unit)
          (Mutex.ref worker.entries) u = .ok () z

/-- Each positive Bind either recovers the exact entry or writes one of the
three possible initial phases. The statement does not require a delivered
response or rule out a second worker with a different cache. -/
public theorem bind_attachment (ok : worker.bind handle s = .ok .bound t) :
    ∃ inserted p, worker.Attachment handle s t inserted p := by
  apply Triple.of_ok (P := id (∃ inserted p, worker.Attachment handle s t inserted p)) ok
  unfold bind
  vcgen
  all_goals dsimp only [id]
  all_goals try contradiction
  all_goals subst_vars
  · exact ⟨false, _, _, _, _, _, ‹_›, ‹_›, rfl, by
      rw [‹findEntry _ handle = some _›]
      exact ⟨rfl, by split_ifs at ‹(if _ then _ else _) = _›; simp_all, rfl, rfl⟩⟩
  all_goals {
    have hnone : findEntry entries handle = none := by
      cases hfe : findEntry entries handle with | none => rfl | some p => cases p; simp_all
    exact ⟨true, _, _, _, _, _, ‹_›, ‹_›, rfl, by
      rw [hnone]
      refine ⟨rfl, ?_, _, set_EIO_of_ref (ε := IO.Error)
        ‹ST.Ref.set (m := BaseIO) (Mutex.ref worker.entries) _ _ = _›⟩
      first
      | (cases ‹Option Recovery.ManagedPermission› <;> simp_all; split_ifs at * <;> simp_all)
      | (split_ifs at *; simp_all)
      | simp⟩
  }

end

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
  obtain ⟨_, rfl⟩ := openDirectWorker_eq opened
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
  obtain ⟨j, _, found, rfl⟩ := openManagedWorkerAt_eq opened
  exact ⟨j, found, rfl, rfl, fun _ => rfl⟩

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
    (handle : DispatchHandle) (s : World) : Prop :=
  ∃ ready rows u, sample worker handle s ready rows u ∧ findExact rows handle = none

section
set_option experimental.vcgen true

/-- A returned Start result either arises from a local read, or reports
unavailability after a cache miss. A miss is outside the attached session. -/
public theorem start_read {result} (ok : worker.start handle s = .ok result t) :
    (∃ p, worker.StartRead handle s p) ∨ (worker.Missing handle s ∧ result = .unavailable) := by
  apply Triple.of_ok (P := id ((∃ p, worker.StartRead handle s p) ∨
      (worker.Missing handle s ∧ result = .unavailable))) ok
  unfold start
  vcgen
  all_goals subst_vars
  all_goals first
    | exact .inl ⟨_, _, _, _, _, _, ⟨_, _, ‹_›, ‹_›, ‹_›⟩, ‹_›, rfl⟩
    | exact .inr ⟨⟨_, _, _, ⟨_, _, ‹_›, ‹_›, ‹_›⟩, by
        cases h : findExact _ handle with | none => rfl | some p => cases p; simp_all⟩, rfl⟩

/-- An existing action reply is impossible from a pending cache entry,
even if a different worker has already consumed the same grant. -/
public theorem pending_not_existing (seen : worker.StartRead handle s .pending)
    (t : World) : worker.start handle s ≠ .ok .existing t := by
  intro ok
  apply Triple.of_ok (P := id False) ok
  unfold start
  vcgen
  all_goals dsimp only [id]
  all_goals try contradiction
  all_goals
    obtain ⟨_, _, _, _, _, s2, here, hp⟩ := seen
    obtain ⟨rfl, rfl, rfl⟩ := sample_unique ⟨_, _, ‹_›, ‹_›, ‹_›⟩ s2
    cases (‹findExact _ handle = some _›).symm.trans here
    simp_all [Phase.start]

/-- Action presence at the second, locked Start read. The preflight
check can already have failed before this read. -/
public def StartAction (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s : World) (present : Bool) : Prop :=
  ∀ ready rows u i row, sample worker handle s ready rows u →
    findExact rows handle = some (i, row) → row.action.isSome = present

/-- An active retry reports an existing action precisely when the local
entry has one. The preflight result does not affect this reply. -/
public theorem active_retry {present : Bool} {result : StartResult}
    (ok : worker.start handle s = .ok result t)
    (seen : worker.StartRead handle s .active) (kept : worker.StartAction handle s present) :
    result = if present then .existing else .unavailable := by
  apply Triple.of_ok (P := id (result = if present then .existing else .unavailable)) ok
  unfold start
  vcgen
  all_goals
    obtain ⟨_, _, _, w, row, s2, here, hp⟩ := seen
    have action := kept _ _ _ _ _ s2 here
    obtain ⟨rfl, rfl, rfl⟩ := sample_unique ⟨_, _, ‹_›, ‹_›, ‹_›⟩ s2
    simp only [here] at *
    cases hact : row.action <;> simp_all [Phase.start]
  exact absurd ‹some _ = _›.symm (‹∀ fst row, ¬_ = some (fst, row)› _ _)

end

end Hydra.Agent.ExecutionAuthority.Worker
