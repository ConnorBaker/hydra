module

public import HydraWorker.ExecutionAuthority.Observation
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Observation
import all HydraAuthority.WorkerExecution
import all HydraWorkerLaws.ExecutionAuthority.Observation

/-! Recover the locked cache read, optional prelaunch checks, physical handoff
and task provenance from actual worker calls. A completed handler may have lost
its reply to the controller; an active task can still be running or have failed
when a managed lookup supplies a result. -/

namespace Hydra.Agent.ExecutionAuthority.Worker
open Hydra.WorkerExecution (Phase StartResult)
open Hydra.WP Std.WP

variable {OperationId Claimant Descriptor Output Decision : Type}
  [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
  {worker : Worker OperationId Claimant Descriptor Output Decision}
  {handle : Handle OperationId Claimant Descriptor} {s t a b c u v : World}

/-- The worker uses a launch journal. -/
public def Journaled (worker : Worker OperationId Claimant Descriptor Output Decision) : Prop :=
  worker.launches.isSome

/-- The actual managed or ordinary claim invocation acquired permission for
this exact handle. Managed workers submit the configured occurrence. -/
public def Acquired (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) (s t : World) : Prop :=
  match worker.managed with
  | some (journal, boundary) =>
    journal.claim handle.key handle.dispatch (boundary.identity handle) s = .ok .acquired t
  | none => ∃ journal, worker.launches = some journal ∧
      journal.claim handle.key handle.dispatch s = .ok .acquired t

private abbrev Entries (OperationId Claimant Descriptor Output : Type) :=
  Array (Entry OperationId Claimant Descriptor Output)

private def sample (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) (s : World) (ready : Bool)
    (rows : Entries OperationId Claimant Descriptor Output) (u : World) : Prop :=
  ∃ a b, worker.verify s = .ok () a ∧ worker.checkFreshLaunch handle a = .ok ready b ∧
    ((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock b).state = ⟨rows, u⟩

/-- The phase of the exact matching cache entry read by Start. -/
public def StartRead (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) (s : World) (p : Phase) : Prop :=
  ∃ ready rows u i row, sample worker handle s ready rows u ∧
    findExact rows handle = some (i, row) ∧ row.phase = p

private theorem stable_find {α β : Type} (xs : Array α) (key : α → β) (p : β → Bool) (i : Nat)
    (old replacement : α) (hit : xs[i]? = some old) (same : key old = key replacement) :
    (xs.set! i replacement).findIdx? (p ∘ key) = xs.findIdx? (p ∘ key) := by
  rw [← Array.findIdx?_map, ← Array.findIdx?_map]; congr 1; apply Array.ext_getElem?; intro j
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_map, Array.getElem?_map, Array.getElem?_setIfInBounds]
  by_cases e : i = j
  · subst j; rw [hit, ite_eq_left rfl, ite_eq_left (Array.getElem?_eq_some_iff.mp hit).choose]
    exact congrArg some same.symm
  · simp [e]

private theorem post_exact {entries : Array (Entry OperationId Claimant Descriptor Output)}
    {h : Handle OperationId Claimant Descriptor} {i row} (found : findExact entries h = some (i, row))
    (next : Entry OperationId Claimant Descriptor Output) (same : row.handle = next.handle) :
    findExact (entries.set! i next) h = some (i, next) := by
  unfold findExact findEntry at found ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at found ⊢
  obtain ⟨⟨_, prior, _, got, rfl, rfl⟩, exactHandle⟩ := found
  refine ⟨⟨_, (stable_find entries Entry.handle (fun r => r.key == h.key && r.dispatch.assignment == h.dispatch.assignment) _ _ _ got same).trans prior,
    _, ?_, rfl, rfl⟩, same.symm.trans exactHandle⟩
  simp [Array.set!_eq_setIfInBounds, (Array.getElem?_eq_some_iff.mp got).choose]

/-- The worker submitted its exact action to the task runtime, installed
the action and active phase and unlocked its cache. The task itself may be
pending, unsuccessful or unobserved. -/
public def Handoff (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) (s u v t : World) : Prop :=
  ∃ rows i row action written, sample worker handle s true rows u ∧
    findExact rows handle = some (i, row) ∧ row.phase = .pending ∧
    let launched := IO.asTask (worker.execute handle) (prio := .dedicated) v
    launched.val = action ∧
    findExact (rows.set! i { row with phase := .active, action := some action }) handle =
      some (i, { row with phase := .active, action := some action }) ∧
    (set (rows.set! i { row with phase := .active, action := some action }) :
      Std.AtomicT (Entries OperationId Claimant Descriptor Output) IO Unit) (Mutex.ref worker.entries) launched.state = .ok () written ∧
    (worker.entries.mutex.unlock written).state = t

private theorem sample_unique {r1 r2 : Bool} {xs1 xs2 : Entries OperationId Claimant Descriptor Output} {u1 u2 : World}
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
    (ok : worker.start handle s = .ok .started t) (journ : worker.Journaled) :
    ∃ u v, worker.Acquired handle u v ∧ worker.Handoff handle s u v t := by
  change id _; apply Triple.of_ok ok; unfold start; vcgen
  all_goals dsimp only [id]; try contradiction
  all_goals try
    (subst_vars; obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp journ
     exact (‹∀ (j : Recovery.Journal OperationId Claimant Descriptor), worker.launches = some j → False› j hj).elim)
  all_goals
    have hpend : (‹Entry OperationId Claimant Descriptor Output›).phase = .pending := by
      cases hp : (‹Entry OperationId Claimant Descriptor Output›).phase <;> simp_all [Phase.start]
  all_goals first
    | (simp_all [Phase.start]; done)
    | (subst_vars
       refine ⟨_, _, ?_, _, _, _, _, _, ⟨_, _, ‹_›, ‹_›, ‹_›⟩, ‹_›, hpend,
         congrArg ST.Out.val ‹(worker.execute handle).asTask Task.Priority.dedicated _ = _›,
         post_exact (row := ‹Entry OperationId Claimant Descriptor Output›) ‹_› _ rfl, by
           simp only [hpend] at *; rw [Array.set!_eq_setIfInBounds]
           simp only [‹(worker.execute handle).asTask Task.Priority.dedicated _ = _›]
           exact set_EIO_of_ref (ε := IO.Error) ‹_›, rfl⟩)
  · unfold Acquired; rw [‹worker.managed = some _›]; exact ‹_›
  · unfold Acquired; cases hm : worker.managed
    · exact ⟨_, ‹worker.launches = some _›, ‹_›⟩
    · exact absurd hm (‹∀ j b, worker.managed = some (j, b) → False› _ _)

/-- A fresh Start requires a pending entry in the locked read.
The earlier eligibility check may refer to a different state. -/
public theorem start_pending {p : Phase} (ok : worker.start handle s = .ok .started t)
    (journ : worker.Journaled) (seen : worker.StartRead handle s p) : p = .pending := by
  obtain ⟨_, _, _, rows, i, row, _, _, s1, found, pending, _⟩ := start_handoff ok journ
  obtain ⟨_, _, _, _, _, s2, here, rfl⟩ := seen
  obtain ⟨_, rfl, _⟩ := sample_unique s1 s2; cases found.symm.trans here; exact pending

/-- An actual Bind recovers an existing cache entry or inserts a fresh one.
A retained claim can restore active or quiescent state directly. Only
an insertion at pending represents a new held-to-pending transition. -/
public def Attachment (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) (s t : World) (inserted : Bool) (p : Phase) : Prop :=
  ∃ a rows b z, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ (worker.entries.mutex.unlock z).state = t ∧
    match findEntry rows handle with
    | some (_, row) => inserted = false ∧ row.handle = handle ∧ row.phase = p ∧ b = z
    | none => inserted = true ∧ (p = .pending ∨ p = .active ∨ p = .quiescent) ∧
        ∃ u, (set (rows.push ⟨handle, p, none⟩) : Std.AtomicT (Entries OperationId Claimant Descriptor Output) IO Unit)
          (Mutex.ref worker.entries) u = .ok () z

/-- Each positive Bind either recovers the exact entry or writes one of the
three possible initial phases. The statement does not require a delivered
response or rule out a second worker with a different cache. -/
public theorem bind_attachment (ok : worker.bind handle s = .ok .bound t) :
    ∃ inserted p, worker.Attachment handle s t inserted p := by
  change id _; apply Triple.of_ok ok; unfold bind; vcgen; all_goals dsimp only [id]; try contradiction
  all_goals subst_vars
  · exact ⟨false, _, _, _, _, _, ‹_›, ‹_›, rfl, by
      rw [‹findEntry _ handle = some _›]; exact ⟨rfl, by split_ifs at ‹(if _ then _ else _) = _›; simp_all, rfl, rfl⟩⟩
  all_goals
    have hnone : findEntry entries handle = none := by
      cases hfe : findEntry entries handle with | none => rfl | some p => cases p; simp_all
    exact ⟨true, _, _, _, _, _, ‹_›, ‹_›, rfl, by
      rw [hnone]; refine ⟨rfl, ?_, _, set_EIO_of_ref (ε := IO.Error) ‹_›⟩
      first
      | (cases ‹Option Recovery.ManagedPermission› <;> simp_all [Option.map]; split_ifs at * <;> simp_all)
      | (split_ifs at *; simp_all) | simp⟩
end

/-- The pending read is recoverable from the exact task submission alone. -/
public theorem Handoff.pending {u v} (handoff : worker.Handoff handle s u v t) : worker.StartRead handle s .pending := by
  obtain ⟨rows, i, row, _, _, read, exactEntry, phase, _⟩ := handoff; exact ⟨true, rows, u, i, row, read, exactEntry, phase⟩

open Hydra.Agent.Recovery Hydra.Completion
variable {Read : Type} {store : ReservedStore OperationId Claimant Descriptor Decision Read}
  {journal : Journal OperationId Claimant Descriptor}

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
/-- An ordinary journaled worker claims through the supplied journal. -/
public theorem opened {execute attest} (opened : openWorker store execute attest (some journal) s = .ok worker t) :
    worker.Journaled ∧ ∀ (h : Handle OperationId Claimant Descriptor) u v, worker.Acquired h u v ↔ journal.claim h.key h.dispatch u = .ok .acquired v := by
  obtain ⟨_, rfl⟩ := openDirectWorker_eq opened; exact ⟨rfl, fun _ _ _ => by simp [Acquired]⟩

/-- The managed claim and the posted action use one journal and one
boundary. The supplied boundary is responsible for performing that action. -/
public def ManagedLaunch (worker : Worker OperationId Claimant Descriptor Output Decision)
    (launches : Journal OperationId Claimant Descriptor) (claims : ManagedJournal OperationId Claimant Descriptor)
    (boundary : ManagedExecution OperationId Claimant Descriptor Output) : Prop :=
  worker.launches = some launches ∧ worker.managed = some (claims, boundary) ∧
    ∀ h, worker.execute h = boundary.execute (boundary.identity h) h

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
/-- Opening the local worker installs the journal capability and the
boundary action together, independently of its completion guard. -/
public theorem ManagedLaunch.opened {boundary} (opened : openManagedWorker store journal boundary s = .ok worker t) :
    ∃ j, journal.managed = some j ∧ worker.ManagedLaunch journal j boundary := by
  obtain ⟨j, _, found, rfl⟩ := openManagedWorkerAt_eq opened; exact ⟨j, found, rfl, rfl, fun _ => rfl⟩

variable {claims : ManagedJournal OperationId Claimant Descriptor}
  {boundary : ManagedExecution OperationId Claimant Descriptor Output}

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
/-- Preflight can withhold a start but cannot redirect the claim or the action. -/
public theorem ManagedLaunch.withLaunchCheck (route : worker.ManagedLaunch journal claims boundary) (check) :
    (worker.withLaunchCheck check).ManagedLaunch journal claims boundary := route

/-- A fresh Start consumes permission for the same full handle and identity
whose boundary action the worker posts to the task runtime. -/
public theorem ManagedLaunch.start (route : worker.ManagedLaunch journal claims boundary)
    (ok : worker.start handle s = .ok .started t) :
    ∃ u v, claims.claim handle.key handle.dispatch (boundary.identity handle) u = .ok .acquired v ∧
      worker.Handoff handle s u v t := by
  obtain ⟨u, v, acquired, posted⟩ := start_handoff ok (by simp [Journaled, route.1])
  exact ⟨u, v, by simpa [Acquired, route.2.1] using acquired, posted⟩

section
set_option experimental.vcgen true

/-- An existing action reply is impossible from a pending cache entry,
even if a different worker has already consumed the same grant. -/
public theorem pending_not_existing (seen : worker.StartRead handle s .pending)
    (t : World) : worker.start handle s ≠ .ok .existing t := by
  intro ok; change id _; apply Triple.of_ok ok; unfold start; vcgen; all_goals dsimp only [id]; try contradiction
  all_goals
    obtain ⟨_, _, _, _, _, s2, here, hp⟩ := seen; obtain ⟨rfl, rfl, rfl⟩ := sample_unique ⟨_, _, ‹_›, ‹_›, ‹_›⟩ s2
    cases (‹findExact _ handle = some _›).symm.trans here; simp_all [Phase.start]

/-- Action presence at the second, locked Start read. The preflight
check can already have failed before this read. -/
public def StartAction (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) (s : World) (present : Bool) : Prop :=
  ∀ ready rows u i row, sample worker handle s ready rows u → findExact rows handle = some (i, row) →
    row.action.isSome = present

/-- An active retry reports an existing action precisely when the local
entry has one. The preflight result does not affect this reply. -/
public theorem active_retry {present : Bool} {result : StartResult}
    (ok : worker.start handle s = .ok result t) (seen : worker.StartRead handle s .active)
    (kept : worker.StartAction handle s present) : result = if present then .existing else .unavailable := by
  change id _; apply Triple.of_ok ok; unfold start; vcgen
  all_goals
    obtain ⟨_, _, _, w, row, s2, here, hp⟩ := seen; have action := kept _ _ _ _ _ s2 here
    obtain ⟨rfl, rfl, rfl⟩ := sample_unique ⟨_, _, ‹_›, ‹_›, ‹_›⟩ s2
    simp only [here] at *; cases hact : row.action <;> simp_all [Phase.start]
  exact absurd ‹some _ = _›.symm (‹∀ fst row, ¬_ = some (fst, row)› _ _)
end

/-- Verification and the first cache read found this exact handle pending.
The execution authority then reported the same current dispatch. -/
public def Probed (worker : Worker OperationId Claimant Descriptor Output Decision)
    (h : Handle OperationId Claimant Descriptor) (s a b : World) : Prop :=
  ∃ z, worker.verify s = .ok () z ∧
    (worker.entries.atomically (do return (findExact (← get) h).any fun (_, row) => row.phase == .pending) : IO Bool)
      z = .ok true a ∧ (worker.execution h).dispatch h.key a = .ok (some h.dispatch) b

/-- A second locked read found the exact entry pending at the claim boundary. -/
public def Rechecked (worker : Worker OperationId Claimant Descriptor Output Decision)
    (h : Handle OperationId Claimant Descriptor) (c u : World) : Prop :=
  ∃ rows i row, ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock c).state = ⟨rows, u⟩ ∧
    findExact rows h = some (i, row) ∧ row.phase = .pending

/-- Every posted start with a configured check passed that check on this
handle, after a current observation and before the second locked read. -/
public theorem Handoff.checked {h : Handle OperationId Claimant Descriptor}
    {check : Handle OperationId Claimant Descriptor → IO Bool}
    (posted : (worker.withLaunchCheck check).Handoff h s u v t) :
    ∃ a b c, worker.Probed h s a b ∧ check h b = .ok true c ∧ worker.Rechecked h c u := by
  obtain ⟨rows, i, row, _, _, ⟨z, c, verified, ready, cached⟩, exact, pending, _⟩ := posted
  simp only [checkFreshLaunch, withLaunchCheck] at ready
  obtain ⟨first, a, initial, rest⟩ := EIO.bind_ok ready
  split at rest <;> try cases (EIO.pure_ok rest).1
  subst first; obtain ⟨d, b, current, rest⟩ := EIO.bind_ok rest
  split at rest <;> try cases (EIO.pure_ok rest).1
  subst d; exact ⟨a, b, c, ⟨z, verified, initial, current⟩, rest, rows, i, row, cached, exact, pending⟩

/-- After the current observation, an error in the callback propagates
from Start before the worker can try its fresh claim. -/
public theorem Probed.failed {h : Handle OperationId Claimant Descriptor}
    {check : Handle OperationId Claimant Descriptor → IO Bool} {error : IO.Error}
    (probe : worker.Probed h s a b) (bad : check h b = .error error t) : (worker.withLaunchCheck check).start h s = .error error t := by
  obtain ⟨z, verified, initial, current⟩ := probe
  have : (worker.withLaunchCheck check).verify s = .ok () z := verified
  have hchk : (worker.withLaunchCheck check).checkFreshLaunch h z = .error error t := by
    simp only [checkFreshLaunch, withLaunchCheck, EIO.bind_of_ok _ initial, ↓reduceIte, EIO.bind_of_ok _ current]; exact bad
  apply Triple.error_of; unfold start; set_option experimental.vcgen true in vcgen <;> simp_all [withLaunchCheck]

/-- A managed recovery is a second source of positive replies. Record both
the actual permission read and the successful call for the same identity. -/
public def Recovered (worker : Worker OperationId Claimant Descriptor Output Decision)
    (h : Handle OperationId Claimant Descriptor) (output : Output) (s t : World) : Prop :=
  ∃ j boundary recover permission u, worker.managed = some (j, boundary) ∧ boundary.recoverResult = some recover ∧
    j.read h.key h.dispatch s = .ok (some permission) u ∧ permission.identity = boundary.identity h ∧
    recover (boundary.identity h) h u = .ok (some output) t

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
/-- With a claimed launch, the journal read and callback reuse the exact
occurrence passed to the managed claim. -/
public theorem Recovered.calls {h : Handle OperationId Claimant Descriptor} {output u v}
    (saved : worker.Recovered h output a b) (claimed : worker.Acquired h u v) :
    ∃ (j : Recovery.ManagedJournal OperationId Claimant Descriptor)
      (boundary : ManagedExecution OperationId Claimant Descriptor Output),
      ∃ recover permission x, boundary.recoverResult = some recover ∧
        j.claim h.key h.dispatch (boundary.identity h) u = .ok .acquired v ∧
        j.read h.key h.dispatch a = .ok (some permission) x ∧
        permission.identity = boundary.identity h ∧ recover (boundary.identity h) h x = .ok (some output) b := by
  obtain ⟨j, m, recover, permission, x, route, configured, read, same, result⟩ := saved
  rw [Acquired, route] at claimed; exact ⟨j, m, recover, permission, x, configured, claimed, read, same, result⟩

private theorem recover_or_local {h : Handle OperationId Claimant Descriptor} {phase : Phase} {output : Output}
    (observed : worker.observe h a = .ok (some ⟨phase, some (.ok output)⟩) b) :
    ∃ x y row, worker.verify a = .ok () x ∧ worker.observeLocal h x = ⟨some row, y⟩ ∧
      row.phase = phase ∧ ((row.reply = some (.ok output) ∧ y = b) ∨
        (row.reply.any (·.isOk) = false ∧ worker.Recovered h output y b)) := by
  obtain ⟨x, y, row, valid, localIO, rfl, ⟨eqRow, rfl | empty⟩ |
      ⟨empty, _, _, j, boundary, recover, permission, w, out, managed, configured, read, same, got, eq⟩⟩ :=
    observe_cases observed
  · exact ⟨x, y, row, valid, localIO, rfl, .inl ⟨congrArg (·.reply) eqRow, rfl⟩⟩
  · rw [eqRow] at empty; cases empty
  · cases eq; exact ⟨x, y, row, valid, localIO, rfl, .inr ⟨empty, _, _, _, _, _, managed, configured, read, same, got⟩⟩

/-- The first exact hit retains its action between the Start write
and the observation's locked read. Require phase continuity separately
when no retirement intervenes. Index and unrelated entries can change.
Task equality in Lean is extensional. Retention of the physical task and
faithful readiness samples remain runtime obligations. -/
public def Carries (worker : Worker OperationId Claimant Descriptor Output Decision)
    (h : Handle OperationId Claimant Descriptor) (s t a : World) (keepPhase : Bool) : Prop :=
  ∀ rows i row u v written x, sample worker h s true rows u → findExact rows h = some (i, row) →
    row.phase = .pending → worker.Acquired h u v →
    let launched := IO.asTask (worker.execute h) (prio := .dedicated) v
    let updated := rows.set! i { row with phase := .active, action := some launched.val }
    (set updated : Std.AtomicT (Entries OperationId Claimant Descriptor Output) IO Unit) (Mutex.ref worker.entries) launched.state = .ok () written →
    (worker.entries.mutex.unlock written).state = t → worker.verify a = .ok () x →
    ∀ m before n after, findExact updated h = some (m, before) →
      findExact (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock x).state).val h =
        some (n, after) → after.action = before.action ∧ (keepPhase → after.phase = before.phase)

private theorem get_row {h : Handle OperationId Claimant Descriptor}
    {row : Entry OperationId Claimant Descriptor Output} {i x value}
    (hit : findExact (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock x).state).val h =
      some (i, row))
    (seen : (worker.observeLocal h x).val = some value) :
    value = (row.observe (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock x).state).state).val := by
  unfold observeLocal at seen
  rw [Mutex.atomically_BaseIO_val, AtomicT.bind_apply, AtomicT.get_apply, BaseIO.bind_eq, hit] at seen
  dsimp only at seen; rw [AtomicT.map_lift_BaseIO_val] at seen; exact (Option.some.inj seen).symm

/-- Sample the task posted by the worker. -/
@[expose] public def Sampled (task : Task (Except IO.Error Output)) (x : World) : Option (Except IO.Error Output) :=
  let check := IO.hasFinished task x
  if check.val then some (IO.wait task check.state).val else none

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
private theorem sample_action {row : Entry OperationId Claimant Descriptor Output}
    {task : Task (Except IO.Error Output)} (action : row.action = some task) (x : World) :
    (row.observe x).val.reply = Sampled task x := by
  unfold Entry.observe Sampled; simp only [action, BaseIO.bind_eq]
  cases IO.hasFinished task x with | mk done u => cases done <;> simp [BaseIO.bind_eq, BaseIO.pure_eq, BaseIO.map_eq]

/-- Task submitted at this worker and claim boundary. -/
public def submitted (worker : Worker OperationId Claimant Descriptor Output Decision)
    (h : Handle OperationId Claimant Descriptor) (v : World) : Task (Except IO.Error Output) :=
  (IO.asTask (worker.execute h) (prio := .dedicated) v).val

/-- The cache verification, point just after reading under lock, and local
observation result before any attempt to recover managed output. -/
public def AtSample (worker : Worker OperationId Claimant Descriptor Output Decision)
    (h : Handle OperationId Claimant Descriptor) (a x y : World) : Prop :=
  ∃ z, worker.verify a = .ok () z ∧
    (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock z).state).state = x ∧
    (worker.observeLocal h z).state = y

/-- Provenance of a successful worker result, including its task and the
actual sample boundary. Recovery can mask an unfinished or failed action. -/
@[expose] public def Origin (worker : Worker OperationId Claimant Descriptor Output Decision)
    (h : Handle OperationId Claimant Descriptor) (output : Output) (s t a b : World) : Prop :=
  ∃ u v x y, worker.Acquired h u v ∧ worker.Handoff h s u v t ∧ worker.AtSample h a x y ∧
    ((Sampled (worker.submitted h v) x = some (.ok output) ∧ y = b) ∨
      ((Sampled (worker.submitted h v) x).any (·.isOk) = false ∧ worker.Recovered h output y b))

/-- Derive the phase and the alternative sources of a positive reply. -/
public theorem start_origin {h : Handle OperationId Claimant Descriptor} {keepPhase : Bool} {phase : Phase} {output : Output}
    (began : worker.start h s = .ok .started t) (journal : worker.Journaled)
    (preserved : worker.Carries h s t a keepPhase)
    (observed : worker.observe h a = .ok (some ⟨phase, some (.ok output)⟩) b) :
    (keepPhase → phase = .active) ∧ worker.Origin h output s t a b := by
  obtain ⟨u, v, claimed, handed⟩ := start_handoff began journal
  obtain ⟨x, y, localRow, valid, seen, eq, why⟩ := recover_or_local observed
  obtain ⟨rows, i, row, _, written, read, old, pending, rfl, hit, write, release⟩ := handed
  have snapshot := congrArg ST.Out.val seen; obtain ⟨_, n, after, rfl, found, _⟩ := local_read snapshot
  obtain ⟨task, unchanged⟩ := preserved rows i row u v written x read old pending claimed write release valid _ _ _ _ hit found
  cases get_row found snapshot; rw [sample_action task] at why
  exact ⟨fun kept => eq.symm.trans ((phase_eq _ _).trans (unchanged kept)), u, v, _, y, claimed,
    ⟨rows, i, row, _, written, read, old, pending, rfl, hit, write, release⟩,
    ⟨x, valid, rfl, congrArg ST.Out.state seen⟩, why⟩

/-- A locked cache image in array order. Include every entry so that a
read cannot silently skip an earlier conflicting binding. Task equality
still needs a physical interpretation at the runtime. -/
public abbrev CacheImageOf (OperationId Claimant Descriptor Output : Type) :=
  Array (Handle OperationId Claimant Descriptor × Phase × Option (Task (Except IO.Error Output)))

/-- Concrete `CacheImageOf` for `DispatchHandle`. -/
public abbrev CacheImage (Output : Type) := CacheImageOf UInt64 UInt64 String Output

private def image (rows : Entries OperationId Claimant Descriptor Output) :
    CacheImageOf OperationId Claimant Descriptor Output :=
  rows.map fun row => (row.handle, row.phase, row.action)
private def entriesOf (snapshot : CacheImageOf OperationId Claimant Descriptor Output) :
    Entries OperationId Claimant Descriptor Output :=
  snapshot.map fun (h, p, action) => ⟨h, p, action⟩
omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
private theorem restore (rows : Entries OperationId Claimant Descriptor Output) : entriesOf (image rows) = rows := by
  simp [entriesOf, image, Array.map_map, Function.comp_def]

/-- Interpret the actual write of a successful Start in the provider's
cache history. Existence of that write follows separately from handoff. -/
public def Posted (worker : Worker OperationId Claimant Descriptor Output Decision)
    (h : Handle OperationId Claimant Descriptor) (s t : World)
    (snapshot : CacheImageOf OperationId Claimant Descriptor Output) : Prop :=
  ∀ rows i row u v written, sample worker h s true rows u → findExact rows h = some (i, row) →
    row.phase = .pending → worker.Acquired h u v →
    let launched := IO.asTask (worker.execute h) (prio := .dedicated) v
    let updated := rows.set! i { row with phase := .active, action := some launched.val }
    (set updated : Std.AtomicT (Entries OperationId Claimant Descriptor Output) IO Unit) (Mutex.ref worker.entries) launched.state = .ok () written →
    (worker.entries.mutex.unlock written).state = t → image updated = snapshot

/-- Bind verifies inside the lock. -/
public def BindInput (worker : Worker OperationId Claimant Descriptor Output Decision) (s : World)
    (snapshot : CacheImageOf OperationId Claimant Descriptor Output) : Prop :=
  ∀ x, worker.verify (worker.entries.mutex.lock s).state = .ok () x →
    image (((Mutex.ref worker.entries).get : BaseIO _) x).val = snapshot

/-- Observe takes the lock after verification. -/
public def ObserveInput (worker : Worker OperationId Claimant Descriptor Output Decision) (s : World)
    (snapshot : CacheImageOf OperationId Claimant Descriptor Output) : Prop :=
  ∀ x, worker.verify s = .ok () x →
    image (((Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock x).state).val = snapshot

variable {snapshot : CacheImageOf OperationId Claimant Descriptor Output}

private theorem Posted.hit {h : Handle OperationId Claimant Descriptor} (posted : worker.Posted h s t snapshot)
    (start : worker.start h s = .ok .started t) (journal : worker.Journaled) :
    ∃ i row, findExact (entriesOf snapshot) h = some (i, row) ∧ row.phase = .active := by
  obtain ⟨u, v, claimed, rows, i, row, action, written, read, old, pending, rfl, hit, write, release⟩ :=
    start_handoff start journal
  rw [← posted rows i row u v written read old pending claimed write release, restore]; exact ⟨_, _, hit, rfl⟩

/-- Reading back the posted array forces an exact repeat, excluding a
restored active binding with no local task. -/
public theorem Posted.rebound {h : Handle OperationId Claimant Descriptor} (posted : worker.Posted h s t snapshot)
    (start : worker.start h s = .ok .started t) (journal : worker.Journaled)
    (seen : worker.BindInput a snapshot) {inserted phase} (attached : worker.Attachment h a b inserted phase) :
    inserted = false ∧ phase = .active := by
  obtain ⟨i, row, hit, active⟩ := posted.hit start journal
  obtain ⟨x, rows, _, _, verified, read, _, found⟩ := attached
  rw [← seen x verified, read, restore] at hit; rw [(Option.filter_eq_some_iff.mp hit).1] at found
  exact ⟨found.1, found.2.2.1.symm.trans active⟩

/-- A positive observation samples the active phase at that locked read.
Managed result recovery cannot change this phase. -/
public theorem Posted.observed {h : Handle OperationId Claimant Descriptor} (posted : worker.Posted h s t snapshot)
    (start : worker.start h s = .ok .started t) (journal : worker.Journaled)
    (input : worker.ObserveInput a snapshot) {seen} (read : worker.observe h a = .ok (some seen) b) :
    seen.phase = .active := by
  obtain ⟨i, row, hit, active⟩ := posted.hit start journal
  obtain ⟨x, _, check, value, same⟩ := local_phase read; obtain ⟨_, _, _, rfl, found, phase⟩ := local_read value
  rw [← input x check, restore] at hit; cases hit.symm.trans found; exact same.symm.trans (phase.symm.trans active)

/-- The task and phase in the observed entry follow from the two actual
cache operations and the last-write interpretation of their images. -/
public theorem Posted.carries {h : Handle OperationId Claimant Descriptor} (posted : worker.Posted h s t snapshot)
    (input : worker.ObserveInput a snapshot) : worker.Carries h s t a true := by
  intro rows i row u v written x read old pending claimed launched updated write release verified m before n after first second
  have same := congrArg entriesOf ((posted rows i row u v written read old pending claimed write release).trans (input x verified).symm)
  rw [restore, restore] at same; rw [← same] at second; cases first.symm.trans second; exact ⟨rfl, fun _ => rfl⟩
end Hydra.Agent.ExecutionAuthority.Worker
