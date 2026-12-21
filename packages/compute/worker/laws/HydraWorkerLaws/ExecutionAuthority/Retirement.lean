module
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraFoundationProof.WP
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

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {handle : DispatchHandle} {s t : World}

/-- A pending retirement reply reads this pending cache entry under lock
and observes a claimed dispatch at the configured managed worker. -/
public def DeferredRevoke (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s t : World) : Prop :=
  ∃ a rows u i row launches v,
    worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, u⟩ ∧
    findExact rows handle = some (i, row) ∧ row.phase = .pending ∧
    worker.launches = some launches ∧ worker.managed.isSome ∧
    launches.retire handle.key handle.dispatch u = .ok .claimed v ∧
    (worker.entries.mutex.unlock v).state = t

section
set_option experimental.vcgen true

/-- A pending reply requires a managed worker and a reported claim. Retirement
of an unused permission would have returned a different phase. -/
public theorem revoke_pending (ok : worker.revoke handle s = .ok (some .pending) t) :
    worker.DeferredRevoke handle s t := by
  apply Triple.of_ok ok
  unfold revoke
  vcgen
  all_goals try contradiction
  all_goals simp only [Option.some.injEq] at *
  all_goals subst_vars
  · exact ⟨_, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, rfl⟩
  all_goals
    have hadv : (‹Entry UInt64 UInt64 String Output›).phase.advance (.revoke : Event Unit) = .pending :=
      ‹_ = Phase.pending›
    cases hphase : (‹Entry UInt64 UInt64 String Output›).phase <;>
      simp [Phase.advance, hphase] at hadv

/-- The initial phase read by the confirmation for this handle.
The final cache update is a separate critical section. -/
public def ConfirmationRead (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s v : World) (phase : Phase) : Prop :=
  ∃ u row, worker.verify s = .ok () u ∧
    worker.observeLocal handle u = ⟨some row, v⟩ ∧ row.phase = phase

/-- The initial locked observation of this confirmation read pending. -/
public abbrev PendingConfirmation (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s v : World) : Prop :=
  worker.ConfirmationRead handle s v .pending

/-- A confirmation returning a phase made an exact local read. -/
public theorem confirmation_read {phase}
    (ok : worker.confirmQuiescence handle s = .ok (some phase) t) :
    ∃ v p, worker.ConfirmationRead handle s v p := by
  apply Triple.of_ok ok; unfold confirmQuiescence; vcgen
  all_goals try contradiction
  all_goals subst_vars; exact ⟨_, _, _, _, ‹_›, ‹_›, rfl⟩

/-- The journal supplied a matching execution identity and either an
existing quiescence string or an exact fresh boundary observation accepted
by recordQuiet. The string's meaning is a deployment obligation. -/
@[expose] public def QuietRead (handle : DispatchHandle)
    (launches : Journal UInt64 UInt64 String) (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output) (v : World) : Prop :=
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
  change id _; apply Triple.of_ok ok; unfold managedPermission; vcgen
  subst_vars
  cases hread : ‹Option _› with
  | none => simp_all
  | some _ =>
    rw [hread] at *; obtain ⟨rfl, exact⟩ := Option.filter_eq_some_iff.mp ‹_ = some p›
    exact ⟨‹_›, of_decide_eq_true exact⟩

private theorem recordManagedQuiescence_ok {journal : ManagedJournal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    (ok : (worker.recordManagedQuiescence handle journal boundary).run s = .ok (some ()) t) :
    ∃ launches, worker.launches = some launches ∧ QuietRead handle launches journal boundary s := by
  change id _; apply Triple.of_OptionT_some ok; unfold recordManagedQuiescence; vcgen
  repeat cases ‹Unit›
  all_goals simp only [OptionT.guard_some_iff, OptionT.lift_some_iff, OptionT.pure_some_iff] at *
  · rename_i hl _ _ hrec _ hid hclaim
    obtain ⟨hl, rfl⟩ := hl; obtain ⟨hrec_ok, rfl⟩ := hrec
    obtain ⟨hid, rfl⟩ := hid; obtain ⟨hclaim_ok, rfl⟩ := hclaim; subst_vars
    obtain ⟨found, identity⟩ := permission_read ‹managedPermission _ _ _ _ = _›
    exact ⟨_, hl, _, _, found, identity,
      .inr ⟨Option.isNone_iff_eq_none.mp (by assumption), _, _, _, _, ‹_›, ‹_›, hid, ‹_›⟩⟩
  · rename_i hl; obtain ⟨hl, rfl⟩ := hl; subst_vars
    obtain ⟨found, identity⟩ := permission_read ‹managedPermission _ _ _ _ = _›
    exact ⟨_, hl, _, _, found, identity, .inl (by cases hq : ‹Recovery.ManagedPermission›.quiescence <;> simp_all)⟩

private theorem quiet_read {journal : ManagedJournal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {previous : Phase} (fresh : previous ≠ .quiescent)
    (ok : worker.confirmManaged handle journal boundary previous s = .ok (some .quiescent) t) :
    ∃ launches, worker.launches = some launches ∧ QuietRead handle launches journal boundary s := by
  unfold confirmManaged at ok; split at ok
  · have heq := Option.some.inj (EIO.pure_ok ok).1.symm; simp_all
  · obtain ⟨done, _, hRec, ok⟩ := EIO.bind_ok ok
    cases done with
    | none => simp only [Option.isNone_none] at ok; exact absurd (Option.some.inj (EIO.pure_ok ok).1) fresh
    | some _ => exact recordManagedQuiescence_ok hRec

/-- The launch journal, managed interface and execution boundary configured
on this worker. Their common protected history is a deployment premise. -/
public def RetirementRoute (worker : Worker UInt64 UInt64 String Output Decision)
    (launches : Journal UInt64 UInt64 String) (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output) : Prop :=
  worker.launches = some launches ∧ worker.managed = some (journal, boundary)

private theorem confirmation_evidence {v : World} {previous : Phase}
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t)
    (observedPhase : worker.ConfirmationRead handle s v previous)
    (uncached : previous ≠ .quiescent)
    (ordinary : worker.managed = none → previous = .pending) :
    ∃ launches journal boundary, worker.RetirementRoute launches journal boundary ∧
      QuietRead handle launches journal boundary v := by
  obtain ⟨u, row, checked, observed, rfl⟩ := observedPhase
  change id _; apply Triple.of_ok ok; unfold confirmQuiescence; vcgen
  all_goals try contradiction
  all_goals
    subst_vars
    cases checked.symm.trans ‹worker.verify _ = .ok () _›
    cases observed.symm.trans ‹worker.observeLocal _ _ = { val := some _, state := _ }›
  · obtain ⟨launches, configured, quiet⟩ := quiet_read uncached (by assumption)
    exact ⟨launches, _, _, ⟨configured, ‹_›⟩, quiet⟩
  all_goals
    have hnone : worker.managed = none := Option.eq_none_iff_forall_ne_some.mpr fun p h =>
      ‹∀ j b, worker.managed = some (j, b) → False› p.1 p.2 h
    have hp := ordinary hnone; simp_all

end

/-- A confirmation that observed pending and returned quiescent used a
managed execution and its matching evidence. This conclusion does not
require the cache itself to have revoked or started the execution. -/
public theorem confirm_pending_quiescent {v : World}
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t)
    (pending : worker.PendingConfirmation handle s v) :
    ∃ launches journal boundary, worker.RetirementRoute launches journal boundary ∧
      QuietRead handle launches journal boundary v :=
  confirmation_evidence ok pending (by decide) (fun _ => rfl)

/-- A managed confirmation returning quiescent either read a quiescent
cache entry or consulted the exact managed journal. This includes active
and stopping replacements whose cache never observed a local result. -/
public theorem RetirementRoute.confirmed {launches journal boundary}
    (route : worker.RetirementRoute launches journal boundary)
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t) :
    ∃ v phase, worker.ConfirmationRead handle s v phase ∧
      (phase = .quiescent ∨ QuietRead handle launches journal boundary v) := by
  obtain ⟨v, phase, read⟩ := confirmation_read ok; refine ⟨v, phase, read, ?_⟩
  by_cases cached : phase = .quiescent; · exact .inl cached
  obtain ⟨_, _, _, found, quiet⟩ := confirmation_evidence ok read cached (by rw [route.2]; intro h; cases h)
  cases Option.some.inj (found.1.symm.trans route.1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (found.2.symm.trans route.2)); exact .inr quiet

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
  cases Option.some.inj (configured.symm.trans route.1); exact ⟨u, v, call⟩

/-- Apply the positive observation to this worker's own route. In particular,
an absent or differently identified claim cannot suffice. -/
public theorem RetirementRoute.quiet {launches journal boundary v}
    (route : worker.RetirementRoute launches journal boundary)
    (pending : worker.PendingConfirmation handle s v)
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t) :
    QuietRead handle launches journal boundary v := by
  obtain ⟨_, _, _, found, quiet⟩ := confirm_pending_quiescent ok pending
  cases Option.some.inj (found.1.symm.trans route.1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (found.2.symm.trans route.2)); exact quiet

end Hydra.Agent.ExecutionAuthority.Worker
