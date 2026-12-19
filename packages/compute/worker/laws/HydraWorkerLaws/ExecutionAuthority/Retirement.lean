module
public import HydraWorkerLaws.ExecutionAuthority.Launch
import HydraFoundationProof.WP
import HydraFoundationProof.Mutex
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Core
import all HydraAuthority.WorkerExecution

/-! A cache bound before a shared launch can remain pending after revoke.
A positive managed confirmation must recover or record evidence for the
exact execution identity. Trust in that evidence belongs to the boundary.
-/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.WorkerExecution (Phase Event)
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (Journal ManagedJournal)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem base_lift_ok {α : Type} {x : BaseIO α} {a : α} {s t : Token}
    (h : (liftM x : IO α) s = .ok a t) : x s = .mk a t := by
  apply Triple.of_ok h
  refine Triple.intro fun u hu => ?_
  rw [hu]
  exact (Spec.lift_BaseIO_EIO (ε := IO.Error) x (fun r v => r = a → v = t → x s = .mk a t)
    (fun _ _ => True)).le_wp s (by
      rw [BaseIO.wp_apply_eq]
      cases hx : x s with
      | mk r v => intro hr hv; subst hr hv; rfl)

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {handle : DispatchHandle} {s t : Token}

/-- A pending retirement reply reads this pending cache entry under lock
and observes a claimed dispatch at the configured managed worker. -/
public def DeferredRevoke (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s t : Token) : Prop :=
  ∃ a rows u i row launches v,
    worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, u⟩ ∧
    findExact rows handle = some (i, row) ∧ row.phase = .pending ∧
    worker.launches = some launches ∧ worker.managed.isSome ∧
    launches.retire handle.key handle.dispatch u = .ok .claimed v ∧
    (worker.entries.mutex.unlock v).state = t

private theorem revoked_ne_pending {α : Type} {ref : IO.Ref α} {update : Std.AtomicT α IO Unit}
    {phase : Phase} {s t : Token}
    (h : Atomic (update >>= fun _ => pure (some (phase.advance (.revoke : Event Unit))))
      ref s (some .pending) t) : False := by
  obtain ⟨_, w, _, last⟩ := atomic_bind h
  obtain ⟨heq, _⟩ := atomic_pure_ok last
  cases phase <;> cases heq

/-- A pending reply requires a managed worker and a reported claim. Retirement
of an unused permission would have returned a different phase. -/
public theorem revoke_pending (ok : worker.revoke handle s = .ok (some .pending) t) :
    worker.DeferredRevoke handle s t := by
  unfold revoke at ok
  obtain ⟨v, locked, released⟩ := atomic_ok ok
  obtain ⟨_, a, verified, read⟩ := atomic_bind locked
  obtain ⟨rows, u, got, branch⟩ := atomic_bind read
  split at branch
  case h_2 => cases (atomic_pure_ok branch).1
  rename_i _ i row found
  dsimp only at branch
  split at branch
  case h_1 journal present =>
    obtain ⟨retired, w, retiredAt, outcome⟩ := atomic_bind branch
    cases retired with
    | unavailable => cases (atomic_pure_ok outcome).1
    | claimed =>
      simp only at outcome
      split at outcome
      · rename_i managed
        obtain ⟨same, rfl⟩ := atomic_pure_ok outcome
        exact ⟨a, rows, u, i, row, journal, w, atomic_lift_io_ok verified, read_ok got, found,
          Option.some.inj same, present, managed, atomic_lift_io_ok retiredAt, released⟩
      · split at outcome
        · cases (atomic_pure_ok outcome).1
        · exact (revoked_ne_pending (phase := row.phase) outcome).elim
    | unused => exact (revoked_ne_pending (phase := row.phase) outcome).elim
  case h_2 => exact (revoked_ne_pending (phase := row.phase) branch).elim

/-- The initial phase read by the confirmation for this handle.
The final cache update is a separate critical section. -/
public def ConfirmationRead (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s v : Token) (phase : Phase) : Prop :=
  ∃ u row, worker.verify s = .ok () u ∧
    worker.observeLocal handle u = ⟨some row, v⟩ ∧ row.phase = phase

/-- The initial locked observation of this confirmation read pending. -/
public abbrev PendingConfirmation (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s v : Token) : Prop :=
  worker.ConfirmationRead handle s v .pending

/-- A confirmation returning a phase made an exact local read. -/
public theorem confirmation_read {phase}
    (ok : worker.confirmQuiescence handle s = .ok (some phase) t) :
    ∃ v p, worker.ConfirmationRead handle s v p := by
  unfold confirmQuiescence at ok
  obtain ⟨_, u, verified, rest⟩ := eio_bind_ok ok
  obtain ⟨seen, v, read, branch⟩ := eio_bind_ok rest
  cases seen with
  | none => cases (eio_pure_ok branch).1
  | some row =>
    refine ⟨v, row.phase, u, row, verified, base_lift_ok read, rfl⟩

/-- The journal supplied a matching execution identity and either an
existing quiescence string or an exact fresh boundary observation accepted
by recordQuiet. The string's meaning is a deployment obligation. -/
@[expose] public def QuietRead (handle : DispatchHandle)
    (launches : Journal UInt64 UInt64 String) (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output) (v : Token) : Prop :=
  ∃ permission u,
    journal.read handle.key handle.dispatch v = .ok (some permission) u ∧
    permission.identity = boundary.identity handle ∧
    (permission.quiescence.isSome ∨
      (permission.quiescence = none ∧
        ∃ a evidence b c,
          launches.retire handle.key handle.dispatch u = .ok .claimed a ∧
          boundary.quiesce permission.identity handle a = .ok (some evidence) b ∧
          evidence.identity = permission.identity ∧
          journal.recordQuiet handle.key handle.dispatch evidence b = .ok true c))

private theorem permission_read {journal : ManagedJournal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output} {p}
    (ok : managedPermission journal boundary handle s = .ok (some p) t) :
    journal.read handle.key handle.dispatch s = .ok (some p) t ∧
      p.identity = boundary.identity handle := by
  unfold managedPermission at ok
  obtain ⟨seen, u, read, result⟩ := eio_bind_ok ok
  obtain ⟨found, rfl⟩ := eio_pure_ok result
  obtain ⟨rfl, exact⟩ := Option.filter_eq_some_iff.mp found
  exact ⟨read, of_decide_eq_true exact⟩

private theorem optionT_bind_some {α β : Type} {x : OptionT IO α} {k : α → OptionT IO β}
    {v : β} {s t : Token}
    (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  obtain ⟨res, m, hx, hk⟩ := eio_bind_ok ok
  cases res with
  | none => cases (eio_pure_ok hk).1
  | some a => exact ⟨a, m, hx, hk⟩

private theorem optionT_lift_some {α : Type} {x : IO α} {a : α} {s t : Token}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t := by
  obtain ⟨val, m, hx, hp⟩ := eio_bind_ok ok
  obtain ⟨hsome, rfl⟩ := eio_pure_ok hp
  cases hsome
  exact hx

private theorem optionT_guard_some {p : Prop} [Decidable p] {s t : Token}
    (ok : (guard p : OptionT IO Unit).run s = .ok (some ()) t) : p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run] at ok
    change (pure (some ()) : IO (Option Unit)) s = .ok (some ()) t at ok
    obtain ⟨_, rfl⟩ := eio_pure_ok ok
    exact ⟨hp, rfl⟩
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run] at ok
    change (pure none : IO (Option Unit)) s = .ok (some ()) t at ok
    cases (eio_pure_ok ok).1

private theorem optionT_pure_some {α : Type} {o : Option α} {a : α} {s t : Token}
    (ok : (OptionT.mk (pure o) : OptionT IO α).run s = .ok (some a) t) :
    o = some a ∧ s = t := by
  change (pure o : IO (Option α)) s = .ok (some a) t at ok
  exact eio_pure_ok ok

private theorem quiet_read {journal : ManagedJournal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {previous : Phase} (fresh : previous ≠ .quiescent)
    (ok : worker.confirmManaged handle journal boundary previous s = .ok (some .quiescent) t) :
    ∃ launches, worker.launches = some launches ∧ QuietRead handle launches journal boundary s := by
  unfold confirmManaged at ok
  split at ok
  · cases (eio_pure_ok ok).1; exact (fresh rfl).elim
  obtain ⟨done, u', hRec, ok⟩ := eio_bind_ok ok
  cases done with
  | none => exact absurd (Option.some.inj (eio_pure_ok ok).1) fresh
  | some _ =>
    unfold recordManagedQuiescence at hRec
    obtain ⟨launches, s1, hLaunch, hRec⟩ := optionT_bind_some hRec
    obtain ⟨configured, rfl⟩ := optionT_pure_some hLaunch
    obtain ⟨p, u, read, hRec⟩ := optionT_bind_some hRec
    obtain ⟨found, identity⟩ := permission_read read
    refine ⟨launches, configured, p, u, found, identity, ?_⟩
    split at hRec
    · rename_i absent
      right
      refine ⟨by simpa using absent, ?_⟩
      obtain ⟨retired, a, hRet, hRec⟩ := optionT_bind_some hRec
      have retirement := optionT_lift_some hRet
      obtain ⟨_, a', g1, hRec⟩ := optionT_bind_some hRec
      obtain ⟨retiredEq, rfl⟩ := optionT_guard_some g1
      rw [retiredEq] at retirement
      obtain ⟨evidence, b, quiet, hRec⟩ := optionT_bind_some hRec
      obtain ⟨_, b', g2, hRec⟩ := optionT_bind_some hRec
      obtain ⟨same, rfl⟩ := optionT_guard_some g2
      obtain ⟨recorded, c, hCommit, hRec⟩ := optionT_bind_some hRec
      have committed := optionT_lift_some hCommit
      obtain ⟨recordedEq, rfl⟩ := optionT_guard_some hRec
      rw [recordedEq] at committed
      exact ⟨a, evidence, b, c, retirement, quiet, same, committed⟩
    · rename_i retained
      left
      cases h : p.quiescence <;> simp [h] at retained ⊢

/-- The launch journal, managed interface and execution boundary configured
on this worker. Their common protected history is a deployment premise. -/
public def RetirementRoute (worker : Worker UInt64 UInt64 String Output Decision)
    (launches : Journal UInt64 UInt64 String) (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output) : Prop :=
  worker.launches = some launches ∧ worker.managed = some (journal, boundary)

private theorem confirmation_evidence {v : Token} {previous : Phase}
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t)
    (observedPhase : worker.ConfirmationRead handle s v previous)
    (uncached : previous ≠ .quiescent)
    (ordinary : worker.managed = none → previous = .pending) :
    ∃ launches journal boundary, worker.RetirementRoute launches journal boundary ∧
      QuietRead handle launches journal boundary v := by
  obtain ⟨u, row, checked, observed, phase⟩ := observedPhase
  unfold confirmQuiescence at ok
  obtain ⟨_, a, check, rest⟩ := eio_bind_ok ok
  rw [checked] at check
  cases check
  obtain ⟨seen, b, read, result⟩ := eio_bind_ok rest
  have readBase := base_lift_ok read
  rw [observed] at readBase
  cases readBase
  simp only [phase] at result
  cases route : worker.managed with
  | none => rw [route, ordinary route] at result; cases (eio_pure_ok result).1
  | some pair =>
    obtain ⟨journal, boundary⟩ := pair
    rw [route] at result
    obtain ⟨launches, configured, quiet⟩ := quiet_read uncached result
    exact ⟨launches, journal, boundary, ⟨configured, route⟩, quiet⟩

/-- A confirmation that observed pending and returned quiescent used a
managed execution and its matching evidence. This conclusion does not
require the cache itself to have revoked or started the execution. -/
public theorem confirm_pending_quiescent {v : Token}
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t)
    (pending : worker.PendingConfirmation handle s v) :
    ∃ launches journal boundary, worker.RetirementRoute launches journal boundary ∧
      QuietRead handle launches journal boundary v := by
  exact confirmation_evidence ok pending (by decide) (fun _ => rfl)

/-- A managed confirmation returning quiescent either read a quiescent
cache entry or consulted the exact managed journal. This includes active
and stopping replacements whose cache never observed a local result. -/
public theorem RetirementRoute.confirmed {launches journal boundary}
    (route : worker.RetirementRoute launches journal boundary)
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t) :
    ∃ v phase, worker.ConfirmationRead handle s v phase ∧
      (phase = .quiescent ∨ QuietRead handle launches journal boundary v) := by
  obtain ⟨v, phase, read⟩ := confirmation_read ok
  refine ⟨v, phase, read, ?_⟩
  by_cases cached : phase = .quiescent
  · exact .inl cached
  obtain ⟨_, _, _, found, quiet⟩ := confirmation_evidence ok read cached (by
    rw [route.2]
    intro impossible
    cases impossible)
  cases Option.some.inj (found.1.symm.trans route.1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (found.2.symm.trans route.2))
  exact .inr quiet

/-- Recover the configured route from the actual managed worker constructor. -/
public theorem RetirementRoute.opened {Read : Type}
    {store : Hydra.Completion.ReservedStore UInt64 UInt64 String Decision Read}
    {launches : Journal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    (ok : openManagedWorker store launches boundary s = .ok worker t) :
    ∃ journal, launches.managed = some journal ∧ worker.RetirementRoute launches journal boundary := by
  obtain ⟨journal, found, installed, route, _⟩ := ManagedLaunch.opened ok
  exact ⟨journal, found, installed, route⟩

/-- Project the retirement call to the configured journal. A reported
claim alone does not identify a managed occurrence. -/
public theorem DeferredRevoke.claimed (deferred : worker.DeferredRevoke handle s t)
    {launches journal boundary} (route : worker.RetirementRoute launches journal boundary) :
    ∃ u v, launches.retire handle.key handle.dispatch u = .ok .claimed v := by
  obtain ⟨_, _, u, _, _, _, v, _, _, _, _, configured, _, call, _⟩ := deferred
  cases Option.some.inj (configured.symm.trans route.1)
  exact ⟨u, v, call⟩

/-- Apply the positive observation to this worker's own route. In particular,
an absent or differently identified claim cannot suffice. -/
public theorem RetirementRoute.quiet {launches journal boundary v}
    (route : worker.RetirementRoute launches journal boundary)
    (pending : worker.PendingConfirmation handle s v)
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t) :
    QuietRead handle launches journal boundary v := by
  obtain ⟨_, _, _, found, quiet⟩ := confirm_pending_quiescent ok pending
  cases Option.some.inj (found.1.symm.trans route.1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (found.2.symm.trans route.2))
  exact quiet

end Hydra.Agent.ExecutionAuthority.Worker
