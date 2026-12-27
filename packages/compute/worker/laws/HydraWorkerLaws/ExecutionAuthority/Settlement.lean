module

public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorkerSession.Protocol.WorkerControl
public import HydraFoundationProof.WP
import HydraFoundationProof.Mutex
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorkerLaws.ExecutionAuthority.Observation
import all HydraWorker.ExecutionAuthority.Core
import all HydraAuthority.WorkerExecution
import all HydraWorkerSession.Protocol.WorkerControl

/-! Retirement, terminal failure recovery, settlement and managed sweep
reconciliation. A cache bound before a shared launch can remain pending after
revoke; positive confirmation must recover or record evidence for the exact
execution identity before settlement releases the ledger hold. -/

namespace Hydra.Agent.ExecutionAuthority.Worker
open Hydra.Completion
open Hydra.WorkerExecution (Phase Event)
open Hydra.Agent.Recovery (Journal ManagedJournal ManagedBinding ManagedCursor ExecutionIdentity)
open Hydra.Protocol.WorkerControl (Step)
open Hydra.WP Std.WP

variable {OperationId Claimant Descriptor Output Decision : Type}
  [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
  {worker : Worker OperationId Claimant Descriptor Output Decision}
  {handle h : Handle OperationId Claimant Descriptor} {s t : World}

section
set_option experimental.vcgen true

/-- The initial phase read by the confirmation for this handle.
The final cache update is a separate critical section. -/
public def ConfirmationRead (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) (s v : World) (phase : Phase) : Prop :=
  ∃ u row, worker.verify s = .ok () u ∧
    worker.observeLocal handle u = ⟨some row, v⟩ ∧ row.phase = phase

/-- The initial locked observation of this confirmation read pending. -/
public abbrev PendingConfirmation (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor) (s v : World) : Prop :=
  worker.ConfirmationRead handle s v .pending

/-- A confirmation returning a phase made an exact local read. -/
private theorem confirmation_read {phase}
    (ok : worker.confirmQuiescence handle s = .ok (some phase) t) :
    ∃ v p, worker.ConfirmationRead handle s v p := by
  apply Triple.of_ok ok; unfold confirmQuiescence; vcgen
  all_goals try contradiction
  all_goals subst_vars; exact ⟨_, _, _, _, ‹_›, ‹_›, rfl⟩

/-- The journal supplied a matching execution identity and either an
existing quiescence string or an exact fresh boundary observation accepted
by recordQuiet. The string's meaning is a deployment obligation. -/
@[expose] public def QuietRead (handle : Handle OperationId Claimant Descriptor)
    (launches : Journal OperationId Claimant Descriptor) (journal : ManagedJournal OperationId Claimant Descriptor)
    (boundary : ManagedExecution OperationId Claimant Descriptor Output) (v : World) : Prop :=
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

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
private theorem permission_read {journal : ManagedJournal OperationId Claimant Descriptor}
    {boundary : ManagedExecution OperationId Claimant Descriptor Output} {p}
    (ok : managedPermission journal boundary handle s = .ok (some p) t) :
    journal.read handle.key handle.dispatch s = .ok (some p) t ∧
      p.identity = boundary.identity handle := by
  change id _; apply Triple.of_ok ok; unfold managedPermission; vcgen; subst_vars
  cases hread : ‹Option _› <;> simp_all [Option.filter_eq_some_iff]

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
private theorem recordManagedQuiescence_ok {journal : ManagedJournal OperationId Claimant Descriptor}
    {boundary : ManagedExecution OperationId Claimant Descriptor Output}
    (ok : (worker.recordManagedQuiescence handle journal boundary).run s = .ok (some ()) t) :
    ∃ launches, worker.launches = some launches ∧ QuietRead handle launches journal boundary s := by
  change id _; apply Triple.of_OptionT_some ok; unfold recordManagedQuiescence; vcgen
  repeat cases ‹Unit›
  all_goals simp only [OptionT.guard_some_iff, OptionT.lift_some_iff, OptionT.pure_some_iff] at *
  · rename_i hl _ _ hrec _ hid hclaim
    obtain ⟨hl, rfl⟩ := hl; obtain ⟨_, rfl⟩ := hrec; obtain ⟨hid, rfl⟩ := hid; obtain ⟨_, rfl⟩ := hclaim; subst_vars
    obtain ⟨found, identity⟩ := permission_read ‹managedPermission _ _ _ _ = _›
    exact ⟨_, hl, _, _, found, identity, .inr ⟨Option.isNone_iff_eq_none.mp ‹_›, _, _, _, _, ‹_›, ‹_›, hid, ‹_›⟩⟩
  · rename_i hl; obtain ⟨hl, rfl⟩ := hl; subst_vars
    obtain ⟨found, identity⟩ := permission_read ‹managedPermission _ _ _ _ = _›
    exact ⟨_, hl, _, _, found, identity, .inl (by cases hq : ‹Recovery.ManagedPermission›.quiescence <;> simp_all)⟩

/-- The launch journal, managed interface and execution boundary configured
on this worker. Their common protected history is a deployment premise. -/
public def RetirementRoute (worker : Worker OperationId Claimant Descriptor Output Decision)
    (launches : Journal OperationId Claimant Descriptor) (journal : ManagedJournal OperationId Claimant Descriptor)
    (boundary : ManagedExecution OperationId Claimant Descriptor Output) : Prop :=
  worker.launches = some launches ∧ worker.managed = some (journal, boundary)

private theorem confirmation_evidence {v : World} {previous : Phase}
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t)
    (observedPhase : worker.ConfirmationRead handle s v previous)
    (uncached : previous ≠ .quiescent) (ordinary : worker.managed = none → previous = .pending) :
    ∃ launches journal boundary, worker.RetirementRoute launches journal boundary ∧
      QuietRead handle launches journal boundary v := by
  obtain ⟨u, row, checked, observed, rfl⟩ := observedPhase
  change id _; apply Triple.of_ok ok; unfold confirmQuiescence; vcgen
  all_goals try contradiction
  all_goals
    subst_vars; cases checked.symm.trans ‹worker.verify _ = .ok () _›
    cases observed.symm.trans ‹worker.observeLocal _ _ = { val := some _, state := _ }›
  · have hcm : worker.confirmManaged handle _ _ row.phase v = .ok (some .quiescent) _ := ‹_›
    unfold confirmManaged at hcm; split at hcm
    · exact absurd (Option.some.inj (EIO.pure_ok hcm).1) (by simp_all)
    · obtain ⟨_ | _, _, hRec, hdone⟩ := EIO.bind_ok hcm
      · simp only [Option.isNone_none] at hdone; exact absurd (Option.some.inj (EIO.pure_ok hdone).1) uncached
      · obtain ⟨launches, configured, quiet⟩ := recordManagedQuiescence_ok hRec
        exact ⟨launches, _, _, ⟨configured, ‹_›⟩, quiet⟩
  all_goals
    have hp := ordinary (Option.eq_none_iff_forall_ne_some.mpr fun p h => ‹∀ j b, worker.managed = some (j, b) → False› p.1 p.2 h)
    simp_all
end

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
private theorem route_eq {l1 l2 : Journal OperationId Claimant Descriptor}
    {j1 j2 : ManagedJournal OperationId Claimant Descriptor} {b1 b2 : ManagedExecution OperationId Claimant Descriptor Output}
    (h1 : worker.RetirementRoute l1 j1 b1) (h2 : worker.RetirementRoute l2 j2 b2) : l1 = l2 ∧ j1 = j2 ∧ b1 = b2 := by
  cases Option.some.inj (h1.1.symm.trans h2.1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.2.symm.trans h2.2)); exact ⟨rfl, rfl, rfl⟩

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
  obtain ⟨rfl, rfl, rfl⟩ := route_eq found route; exact .inr quiet

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
/-- Recover the configured route from the actual managed worker constructor. -/
public theorem RetirementRoute.opened {Read : Type}
    {store : Hydra.Completion.ReservedStore OperationId Claimant Descriptor Decision Read}
    {launches : Journal OperationId Claimant Descriptor}
    {boundary : ManagedExecution OperationId Claimant Descriptor Output}
    (ok : openManagedWorker store launches boundary s = .ok worker t) :
    ∃ journal, launches.managed = some journal ∧ worker.RetirementRoute launches journal boundary := by
  obtain ⟨journal, found, installed, route, _⟩ := ManagedLaunch.opened ok
  exact ⟨journal, found, installed, route⟩

/-- Apply the positive observation to this worker's own route. In particular,
an absent or differently identified claim cannot suffice. -/
public theorem RetirementRoute.quiet {launches journal boundary v}
    (route : worker.RetirementRoute launches journal boundary)
    (pending : worker.PendingConfirmation handle s v)
    (ok : worker.confirmQuiescence handle s = .ok (some .quiescent) t) :
    QuietRead handle launches journal boundary v := by
  obtain ⟨_, _, _, found, quiet⟩ := confirm_pending_quiescent ok pending
  obtain ⟨rfl, rfl, rfl⟩ := route_eq found route; exact quiet

section
set_option experimental.vcgen true

/-- The optional policy for reporting joined failures can defer settlement
of the current dispatch. On that path only a retired unused grant passes. -/
private def SettlementGate (worker : Worker OperationId Claimant Descriptor Output Decision)
    (h : Handle OperationId Claimant Descriptor) (s t : World) : Prop :=
  (worker.terminalFailure = none ∧ s = t) ∨
  ∃ owner decision current u,
    worker.terminalFailure = some (owner, decision) ∧ h.dispatch.claimant = owner ∧
    (worker.execution h).dispatch h.key s = .ok current u ∧
    ((current ≠ some h.dispatch ∧ u = t) ∨
      (current = some h.dispatch ∧ ∃ journal, worker.launches = some journal ∧
        journal.read h.key h.dispatch u = .ok .retiredUnused t))

/-- The verified critical section on this exact cache entry. The release
callback may return false even when this invocation writes a new tombstone. -/
public def SettlementEffect (worker : Worker OperationId Claimant Descriptor Output Decision)
    (h : Handle OperationId Claimant Descriptor) (released : Bool) (s t : World) : Prop :=
  ∃ a rows b i row,
    worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧
    findExact rows h = some (i, row) ∧
    ((row.phase = .settled ∧ released = false ∧ (worker.entries.mutex.unlock b).state = t ∧
        ∀ confirmed : Prop, Step confirmed row.phase .settle row.phase) ∨
      (row.phase = .quiescent ∧ ∃ u v written,
        worker.SettlementGate h b u ∧
        worker.release h u = .ok released v ∧
        let next := rows.set! i { row with phase := .settled }
        findExact next h = some (i, { row with phase := .settled }) ∧
        (set next : Std.AtomicT _ IO Unit) (Hydra.WP.Mutex.ref worker.entries) v = .ok () written ∧
        (worker.entries.mutex.unlock written).state = t ∧
        (released = true → ∀ confirmed : Prop, Step confirmed row.phase .settle Phase.settled)))

/-- The worker installed a settlement tombstone or returned the cached
negative receipt after any configured ledger check and an exact match. -/
public theorem settlement_effect {released : Bool} (ok : worker.settle h s = .ok (.settled released) t) :
    worker.SettlementEffect h released s t := by
  apply Triple.of_ok ok; unfold settle; vcgen; all_goals try contradiction
  all_goals simp only [Settlement.settled.injEq] at *; subst_vars
  · exact ⟨_, _, _, _, _, ‹_›, ‹_›, ‹_›, .inl ⟨‹_›, rfl, rfl, fun _ => .retained _⟩⟩
  all_goals
    have hquiet : _ = Phase.quiescent := ‹_›; have hfound : findExact _ h = some (_, _) := ‹_›
    have hset : (ST.Ref.set (Mutex.ref worker.entries) _ : BaseIO Unit) _ = .mk () _ := ‹_›
    refine ⟨_, _, _, _, _, ‹_›, ‹_›, hfound, .inr ⟨hquiet, _, _, _, ?_, ‹worker.release h _ = .ok _ _›,
      post_exact hfound _ rfl, by
        rw [AtomicT.set_EIO_eq, Array.set!_eq_setIfInBounds]
        dsimp +zetaDelta only [Phase.advance] at hset; rw [hquiet] at hset; rw [hset],
      rfl, fun _ _ => by rw [hquiet]; exact .released _ rfl⟩⟩
  · exact .inr ⟨_, _, _, _, ‹_›, rfl, ‹_›, .inr ⟨rfl, _, ‹_›, ‹_›⟩⟩
  · exact .inr ⟨_, _, _, _, ‹_›, rfl, ‹_›, .inl ⟨‹_›, rfl⟩⟩
  · exact .inl ⟨by cases htf : worker.terminalFailure with | none => rfl | some p =>
      exact (‹∀ (c : Claimant) (d : Decision), worker.terminalFailure = some (c, d) → False› p.1 p.2 htf).elim, rfl⟩
end

/-- Failure policy returned a guarded receipt for the exact claim and launch occurrence. -/
public def FailureReceipt (worker : Worker OperationId Claimant Descriptor Output)
    (journal : ManagedJournal OperationId Claimant Descriptor)
    (boundary : ManagedExecution OperationId Claimant Descriptor Output)
    (h : Handle OperationId Claimant Descriptor) (s t : World) : Prop :=
  ∃ permission a recover b receipt,
    journal.read h.key h.dispatch s = .ok (some permission) a ∧
    permission.identity = boundary.identity h ∧
    boundary.recoverJoinedFailure = some recover ∧
    recover (boundary.identity h) h a = .ok true b ∧
    (worker.execution h).resolve h.key h.dispatch.claimant h.dispatch.assignment .failed b =
      .ok receipt t ∧ (receipt = .committed ∨ receipt = .alreadyCommitted)

end Hydra.Agent.ExecutionAuthority.Worker
