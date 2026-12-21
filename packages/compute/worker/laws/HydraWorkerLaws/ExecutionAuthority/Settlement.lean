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
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (Journal ManagedJournal ManagedBinding ManagedCursor ExecutionIdentity)
open Hydra.Protocol.WorkerControl (Step)
open Hydra.WP Std.WP

variable {Output Decision : Type} {worker : Worker UInt64 UInt64 String Output Decision}
  {handle h : DispatchHandle} {s t : World}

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
  apply Triple.of_ok ok; unfold revoke; vcgen
  all_goals try contradiction
  all_goals simp only [Option.some.injEq] at *; subst_vars
  · exact ⟨_, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, rfl⟩
  all_goals
    have hadv : (‹Entry UInt64 UInt64 String Output›).phase.advance (.revoke : Event Unit) = .pending := ‹_›
    cases hphase : (‹Entry UInt64 UInt64 String Output›).phase <;> simp [Phase.advance, hphase] at hadv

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
  change id _; apply Triple.of_ok ok; unfold managedPermission; vcgen; subst_vars
  cases hread : ‹Option _› <;> simp_all [Option.filter_eq_some_iff]

private theorem recordManagedQuiescence_ok {journal : ManagedJournal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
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
public def RetirementRoute (worker : Worker UInt64 UInt64 String Output Decision)
    (launches : Journal UInt64 UInt64 String) (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output) : Prop :=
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

private theorem route_eq {l1 l2 : Journal UInt64 UInt64 String}
    {j1 j2 : ManagedJournal UInt64 UInt64 String} {b1 b2 : ManagedExecution UInt64 UInt64 String Output}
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
  obtain ⟨rfl, rfl, rfl⟩ := route_eq found route; exact quiet

section
set_option experimental.vcgen true

/-- The optional policy for reporting joined failures can defer settlement
of the current dispatch. On that path only a retired unused grant passes. -/
public def SettlementGate (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (s t : World) : Prop :=
  (worker.terminalFailure = none ∧ s = t) ∨
  ∃ owner decision current u,
    worker.terminalFailure = some (owner, decision) ∧ h.dispatch.claimant = owner ∧
    (worker.execution h).dispatch h.key s = .ok current u ∧
    ((current ≠ some h.dispatch ∧ u = t) ∨
      (current = some h.dispatch ∧ ∃ journal, worker.launches = some journal ∧
        journal.read h.key h.dispatch u = .ok .retiredUnused t))

/-- The verified critical section on this exact cache entry. The release
callback may return false even when this invocation writes a new tombstone. -/
public def SettlementEffect (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (released : Bool) (s t : World) : Prop :=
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
      exact (‹∀ (c : UInt64) (d : Decision), worker.terminalFailure = some (c, d) → False› p.1 p.2 htf).elim, rfl⟩
end

/-- A positive return from the installed callback on the full handle. -/
public def Released (worker : Worker UInt64 UInt64 String Output Decision) (h : DispatchHandle) (s t : World) : Prop :=
  worker.release h s = .ok true t

/-- A true result came from the release callback for this handle. The
settlement step starts at the verified quiescent cache entry. This local
step does not supply the evidence that established quiescence. -/
public theorem SettlementEffect.released_now {Confirmed : Prop} (effect : worker.SettlementEffect h true s t) :
    ∃ u v, worker.Released h u v ∧ Step Confirmed .quiescent .settle .settled := by
  obtain ⟨_, _, _, _, _, _, _, _, cached | ⟨phase, u, v, _, _, call, _, _, _, step⟩⟩ := effect
  · cases cached.2.1
  · exact ⟨u, v, call, phase ▸ step rfl Confirmed⟩

variable {Read : Type} {ledger : Hydra.Completion.ReservedStore UInt64 UInt64 String Decision Read}

/-- Identify the adapter that projects a full handle to the reservation
key and assignment. Its provider must protect the grant history. -/
public def ReleasesTo (worker : Worker UInt64 UInt64 String Output Decision)
    (ledger : Hydra.Completion.ReservedStore UInt64 UInt64 String Decision Read) : Prop :=
  worker.release = fun h => ledger.release h.key h.dispatch.assignment

/-- A direct worker opened on a reserved ledger delegates its release. -/
public theorem ReleasesTo.opened {execute trust launches}
    (opened : openWorker ledger execute trust launches s = .ok worker t) : worker.ReleasesTo ledger := by
  obtain ⟨_, rfl⟩ := openDirectWorker_eq opened; rfl

/-- The managed constructor delegates to the same ledger operation. -/
public theorem ReleasesTo.managed {launches boundary}
    (opened : openManagedWorker ledger launches boundary s = .ok worker t) : worker.ReleasesTo ledger := by
  obtain ⟨_, _, _, rfl⟩ := openManagedWorkerAt_eq opened; rfl

/-- Adding launch preflight leaves release unchanged. -/
public theorem ReleasesTo.withLaunchCheck (route : worker.ReleasesTo ledger) (check) :
    (worker.withLaunchCheck check).ReleasesTo ledger := route

/-- Recover the exact positive ledger invocation and both local IO boundaries. -/
public theorem Released.at_ledger (route : worker.ReleasesTo ledger) (released : worker.Released h s t) :
    ledger.release h.key h.dispatch.assignment s = .ok true t := by
  unfold Released at released; rwa [route] at released

/-- The verified Bind read had no entry for this key and assignment.
The launch journal is consulted at the resulting token. -/
public def BindMiss (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (s b : World) : Prop :=
  ∃ a rows, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ findEntry rows h = none

/-- The phase selected by the launch and managed reads on a cold cache.
A claimed permission needs the same execution identity, even on replay. -/
@[expose] public def Restore (h : DispatchHandle)
    (launches : Journal UInt64 UInt64 String) (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output) (b : World) (phase : Phase) : Prop :=
  ∃ kind u, launches.read h.key h.dispatch b = .ok kind u ∧
    match kind with
    | .unknown => False
    | .unrecorded => phase = .pending
    | .retiredUnused => phase = .quiescent
    | .claimed | .retiredClaimed => ∃ permission v,
      journal.read h.key h.dispatch u = .ok (some permission) v ∧
      permission.identity = boundary.identity h ∧
      phase = if permission.quiescence.isSome then .quiescent else .active

variable {launches : Journal UInt64 UInt64 String} {journal : ManagedJournal UInt64 UInt64 String}
  {boundary : ManagedExecution UInt64 UInt64 String Output} {b : World}

private theorem attach_miss {a u z : World} {rows : Array (Entry UInt64 UInt64 String Output)} {p : Phase}
    (verified : worker.verify (worker.entries.mutex.lock s).state = .ok () a)
    (fetched : ((Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩)
    (miss : findEntry rows h = none) (hp : p = .pending ∨ p = .active ∨ p = .quiescent)
    (written : ST.Ref.set (m := BaseIO) (Mutex.ref worker.entries) (rows.push ⟨h, p, none⟩) u = ⟨(), z⟩) :
    worker.Attachment h s (worker.entries.mutex.unlock z).state true p :=
  ⟨a, rows, b, _, verified, fetched, rfl, by
    rw [miss]; refine ⟨rfl, hp, u, ?_⟩
    rw [AtomicT.set_EIO_eq]; exact congrArg (fun x : ST.Out IO.RealWorld Unit => EST.Out.ok () x.state) written⟩

section
set_option experimental.vcgen true

/-- A cold managed Bind installs the phase selected by its own reads. -/
public theorem RetirementRoute.restored
    (route : worker.RetirementRoute launches journal boundary)
    (cold : worker.BindMiss h s b) (bound : worker.bind h s = .ok .bound t) :
    ∃ phase, worker.Attachment h s t true phase ∧ Restore h launches journal boundary b phase := by
  obtain ⟨a, rows, verified, fetched, miss⟩ := cold
  change id _; apply Triple.of_ok bound; unfold bind; vcgen; all_goals try contradiction
  all_goals
    cases verified.symm.trans ‹worker.verify _ = .ok () _›
    cases fetched.symm.trans ‹((Mutex.ref worker.entries).get : BaseIO _) _ = _›
    try (rw [miss] at *; contradiction)
  all_goals
    simp only [route.1, route.2, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at *
    try obtain ⟨_, rfl, _⟩ := ‹∃ a, _ = some a ∧ _›
    try obtain ⟨rfl, rfl⟩ := ‹journal = _ ∧ boundary = _›
    subst_vars
    obtain ⟨_, hreq, hread⟩ := AtomicT.some_mapM_lift_EIO_ok (x := launches.read h.key h.dispatch)
      (‹ReaderT.run (Option.mapM (fun journal : Journal UInt64 UInt64 String =>
        (monadLift (journal.read h.key h.dispatch) : Std.AtomicT _ IO _)) (some launches)) (Mutex.ref worker.entries) b = _›)
    cases hreq
  · exact ⟨_, attach_miss verified fetched miss (.inr (.inr rfl)) ‹_›, _, _, hread, rfl⟩
  · have hif := ‹(if current = some h.dispatch then some Phase.pending else none) = some _›
    split at hif <;> cases hif; exact ⟨_, attach_miss verified fetched miss (.inl rfl) ‹_›, _, _, hread, rfl⟩
  all_goals
    have facts := permission_read (journal := journal) (boundary := boundary) (handle := h) ‹_›
    exact ⟨_, attach_miss verified fetched miss (.inr (by split <;> simp)) ‹_›, _, _, hread, _, _, facts.1, facts.2, rfl⟩
end

/-- An insertion witness fixes the verified miss, without assuming that
arbitrary insertion witnesses identify the same phase. -/
public theorem Attachment.miss {phase} (installed : worker.Attachment h s t true phase) : ∃ b, worker.BindMiss h s b := by
  obtain ⟨a, rows, b, _, ok, got, _, fresh⟩ := installed; refine ⟨b, a, rows, ok, got, ?_⟩
  cases found : findEntry rows h <;> simp_all

/-- Phase of the entry actually read under the settlement lock. -/
public def SettleRead (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (x u : World) (phase : Phase) : Prop :=
  ∃ a rows i row, worker.verify (worker.entries.mutex.lock x).state = .ok () a ∧
    ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, u⟩ ∧
    findExact rows h = some (i, row) ∧ row.phase = phase

/-- If Settle sees the phase recovered on a cold Bind, a settled response
requires a quiescent insertion and a ledger callback, even for false.
A cache hit on a prior settlement cannot witness this path. -/
public theorem RetirementRoute.reattached {x y : World} {released : Bool}
    (route : worker.RetirementRoute launches journal boundary)
    (releases : worker.ReleasesTo ledger)
    (cold : worker.BindMiss h s b) (bound : worker.bind h s = .ok .bound t)
    (settled : worker.settle h x = .ok (.settled released) y)
    (kept : ∀ p q u, worker.Attachment h s t true p → Restore h launches journal boundary b p →
      worker.SettleRead h x u q → p = q) :
    worker.Attachment h s t true .quiescent ∧ Restore h launches journal boundary b .quiescent ∧
    ∃ u v w, worker.SettleRead h x u .quiescent ∧ worker.SettlementGate h u v ∧
      ledger.release h.key h.dispatch.assignment v = .ok released w := by
  obtain ⟨p, inserted, source⟩ := route.restored cold bound
  obtain ⟨a, rows, u, i, row, verified, fetched, found, hit | ⟨quiet, v, w, _, gate, call, _⟩⟩ :=
    settlement_effect settled
  · cases kept p .settled u inserted source ⟨a, rows, i, row, verified, fetched, found, hit.1⟩
    obtain ⟨kind, _, _, choice⟩ := source; cases kind <;> simp only [reduceCtorEq] at choice
    all_goals obtain ⟨_, _, _, _, impossible⟩ := choice; split at impossible <;> contradiction
  · have sample : worker.SettleRead h x u .quiescent := ⟨a, rows, i, row, verified, fetched, found, quiet⟩
    cases kept p .quiescent u inserted source sample; rw [releases] at call
    exact ⟨inserted, source, u, v, w, sample, gate, call⟩

private theorem mapM_append_singleton {α β : Type} {f : α → IO β} {xs : List α} {ys : List β}
    {x : α} {y : β} {s u v : World}
    (hxs : xs.mapM f s = .ok ys u) (hx : f x u = .ok y v) :
    (xs ++ [x]).mapM f s = .ok (ys ++ [y]) v := by
  rw [List.mapM_append, EIO.bind_of_ok _ hxs, List.mapM_cons, bind_assoc,
    EIO.bind_of_ok _ hx, List.mapM_nil, pure_bind, pure_bind, EIO.pure_eq]

private theorem mapped_mem {α β : Type} {f : α → IO β} {xs : List α} {ys : List β}
    {s t : World} {y : β} (run : xs.mapM f s = .ok ys t) (mem : y ∈ ys) :
    ∃ x ∈ xs, ∃ a b left right prior later,
      f x a = .ok y b ∧ xs = left ++ x :: right ∧ ys = prior ++ y :: later ∧
      left.mapM f s = .ok prior a ∧ right.mapM f b = .ok later t := by
  induction xs generalizing s ys with
  | nil => rw [List.mapM_nil, EIO.pure_eq] at run; cases run; cases mem
  | cons x tail ih =>
    rw [List.mapM_cons] at run
    obtain ⟨z, a, fz, rest⟩ := EIO.bind_ok run; obtain ⟨zs, b, tail_ok, done⟩ := EIO.bind_ok rest
    obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok done
    rcases List.mem_cons.mp mem with rfl | mem_tail
    · exact ⟨x, .head _, s, a, [], tail, [], zs, fz, rfl, rfl, by simp [EIO.pure_eq], tail_ok⟩
    · obtain ⟨x', hmem, a', b', l, r, p, lat, hx, hxs, hzs, hl, hr⟩ := ih tail_ok mem_tail
      exact ⟨x', .tail _ hmem, a', b', x :: l, r, z :: p, lat, hx, congrArg (x :: ·) hxs,
        congrArg (z :: ·) hzs, by rw [List.mapM_cons, EIO.bind_of_ok _ fz, EIO.bind_of_ok _ hl, EIO.pure_eq], hr⟩

section
variable {plain : Worker UInt64 UInt64 String Output}
  {binding : ManagedBinding UInt64 UInt64 String}
  {claimant : UInt64} {released : Bool}

/-- Failure policy returned a guarded receipt for the exact claim and launch occurrence. -/
public def FailureReceipt (worker : Worker UInt64 UInt64 String Output)
    (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output)
    (h : DispatchHandle) (s t : World) : Prop :=
  ∃ permission a recover b receipt,
    journal.read h.key h.dispatch s = .ok (some permission) a ∧
    permission.identity = boundary.identity h ∧
    boundary.recoverJoinedFailure = some recover ∧
    recover (boundary.identity h) h a = .ok true b ∧
    (worker.execution h).resolve h.key h.dispatch.claimant h.dispatch.assignment .failed b =
      .ok receipt t ∧ (receipt = .committed ∨ receipt = .alreadyCommitted)

/-- The dispatch recheck precedes retirement. A nonmatching or absent dispatch
uses the same IO token. A matching dispatch must have a failure receipt. -/
public def TerminalRow (worker : Worker UInt64 UInt64 String Output)
    (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output)
    (binding : ManagedBinding UInt64 UInt64 String)
    (h : DispatchHandle) (claimant : UInt64) (released : Bool) (s t : World) : Prop :=
  h = ⟨binding.key, binding.dispatch⟩ ∧ binding.occurrence = (boundary.identity h).occurrence ∧
  h.dispatch.claimant = claimant ∧ ∃ seen a b c,
    (worker.execution h).dispatch h.key s = .ok seen a ∧
    (if seen = some h.dispatch then worker.FailureReceipt journal boundary h a b else a = b) ∧
    journal.retireUnsettled h.key h.dispatch (boundary.identity h) b = .ok true c ∧
    worker.finishRetirement h c = .ok (.settled released) t

section
set_option experimental.vcgen true

private theorem row (policy : plain.terminalFailure = some (claimant, .failed))
    (run : plain.recoverBinding journal boundary binding true s = .ok (h, .ok (.settled released)) t) :
    plain.TerminalRow journal boundary binding h claimant released s t := by
  apply Triple.of_ok run; unfold recoverBinding; simp only [policy]; vcgen
  all_goals simp only [Prod.mk.injEq, Except.ok.injEq, Option.isSome_some, reduceCtorEq, not_true_eq_false, and_false] at *
  all_goals obtain ⟨rfl, hset⟩ := (‹_› : _ = h ∧ _); cases hset; subst_vars
  all_goals
    refine ⟨rfl, ‹_›, rfl, _, _, _, _, ‹_›, ?_, ‹_›, ‹_›⟩
    first | rw [ite_eq_right ‹_›] |
      (rw [ite_eq_left rfl]; obtain ⟨p, got⟩ := Option.isSome_iff_exists.mp ‹_›
       have hmp : managedPermission journal boundary ⟨binding.key, binding.dispatch⟩ _ = EST.Out.ok _ _ := ‹_›
       rw [got] at hmp; have read := permission_read hmp
       exact ⟨p, _, _, _, _, read.1, read.2, ‹_›, ‹_›, ‹_›, by first | exact .inl rfl | exact .inr rfl⟩)

end

/-- The managed journal and execution boundary selected by this worker. -/
public def ManagedSource (worker : Worker UInt64 UInt64 String Output)
    (journal : ManagedJournal UInt64 UInt64 String) (boundary : ManagedExecution UInt64 UInt64 String Output) : Prop :=
  worker.managed = some (journal, boundary)

private theorem page_binding {Decision : Type} {current : Worker UInt64 UInt64 String Output Decision}
    {after next : Option ManagedCursor} {limit : Nat} {results}
    (run : current.reconcileManagedPage after limit s = .ok (next, results) t)
    (settled : (h, .ok (.settled released)) ∈ results) :
    ∃ journal boundary bindings u, current.managed = some (journal, boundary) ∧
      journal.unsettled boundary.scope { after, limit := some limit } s = .ok bindings u ∧
      ∃ binding ∈ bindings, ∃ a b, current.recoverBinding journal boundary binding true a =
        .ok (h, .ok (.settled released)) b ∧
        ∃ left right prior later, bindings.toList = left ++ binding :: right ∧
          results.toList = prior ++ (h, .ok (.settled released)) :: later ∧
          left.mapM (fun row => current.recoverBinding journal boundary row true) u = .ok prior a ∧
          right.mapM (fun row => current.recoverBinding journal boundary row true) b = .ok later t := by
  change id _; apply Triple.of_ok run; unfold reconcileManagedPage; set_option experimental.vcgen true in vcgen
  case inv1 =>
    rename_i journal boundary _ u _
    exact fun pref _ acc v => pref.mapM (fun row => current.recoverBinding journal boundary row true) u = .ok acc.toList v
  · simp [EIO.pure_eq]
  · subst_vars; obtain ⟨_, rfl⟩ := Prod.mk.inj ‹(next, _) = (_, results)›
    obtain ⟨x, mem, a, b, left, right, prior, later, call, hxs, hys, hl, hr⟩ := mapped_mem ‹_› (by simpa using settled)
    exact ⟨_, _, _, _, ‹_›, ‹_›, x, by simpa using mem, a, b, by simpa using call, left, right, prior, later, hxs, hys, hl, hr⟩
  · simpa using mapM_append_singleton ‹_› ‹_›
  · obtain ⟨_, hres⟩ := Prod.mk.inj ‹(none, #[]) = (_, results)›; simp [← hres] at settled

/-- Extract the actual inventory and matching handler for one returned
settlement. The dispatch test is local to that handler, before retirement.
A repeated settlement need not release a hold. Positive callback answers
are evidence at this interface only. -/
public theorem terminal_page {after next : Option ManagedCursor} {limit : Nat} {results}
    (run : (plain.withTerminalJoinedFailure claimant).reconcileManagedPage after limit s = .ok (next, results) t)
    (settled : (h, .ok (.settled released)) ∈ results) :
    ∃ journal boundary bindings u, plain.ManagedSource journal boundary ∧
      journal.unsettled boundary.scope { after, limit := some limit } s = .ok bindings u ∧
      ∃ binding ∈ bindings, ∃ a b,
        (plain.withTerminalJoinedFailure claimant).TerminalRow journal boundary binding h claimant released a b :=
  let ⟨journal, boundary, bindings, u, managed, listed, binding, member, a, b, called, _⟩ := page_binding run settled
  ⟨journal, boundary, bindings, u, managed, listed, binding, member, a, b, row rfl called⟩
end

section
variable {binding : ManagedBinding UInt64 UInt64 String} {u v : World} {release : DispatchHandle → IO Bool}

/-- A positive sweep row on the worker without a terminal failure policy.
The callback starts at the cache read's successor token under the lock.
The confirmation result itself need not establish whole-attempt closure. -/
public def Reconciled (worker : Worker UInt64 UInt64 String Output Decision)
    (release : DispatchHandle → IO Bool) (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output)
    (binding : ManagedBinding UInt64 UInt64 String) (h : DispatchHandle) (s t u v : World) : Prop :=
  h = ⟨binding.key, binding.dispatch⟩ ∧ binding.occurrence = (boundary.identity h).occurrence ∧
  release h u = .ok true v ∧
  ∃ ready attached phase confirm verified rows,
    (journal.retireUnsettled h.key h.dispatch (boundary.identity h) s = .ok true ready ∨
      ∃ earlier recover,
        journal.retireUnsettled h.key h.dispatch (boundary.identity h) s = .ok false earlier ∧
        boundary.recoverJoinedFailure = some recover ∧
        recover (boundary.identity h) h earlier = .ok true ready) ∧
    worker.bind h ready = .ok .bound attached ∧
    worker.confirmQuiescence h attached = .ok phase confirm ∧
    worker.settle h confirm = .ok (.settled true) t ∧
    worker.SettlementEffect h true confirm t ∧
    worker.verify (worker.entries.mutex.lock confirm).state = .ok () verified ∧
    ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) verified = ⟨rows, u⟩

section
set_option experimental.vcgen true

private theorem finish (policy : worker.terminalFailure = none) (rel : worker.release = release)
    (done : worker.finishRetirement h s = .ok (.settled true) t) :
    ∃ u v, release h u = .ok true v ∧ ∃ attached phase confirm verified rows,
      worker.bind h s = .ok .bound attached ∧ worker.confirmQuiescence h attached = .ok phase confirm ∧
      worker.settle h confirm = .ok (.settled true) t ∧ worker.SettlementEffect h true confirm t ∧
      worker.verify (worker.entries.mutex.lock confirm).state = .ok () verified ∧
      ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) verified = ⟨rows, u⟩ := by
  apply Triple.of_ok done; unfold finishRetirement; vcgen; all_goals try contradiction
  subst_vars; have settled : worker.settle h _ = .ok (.settled true) _ := ‹_›
  obtain ⟨verified, rows, _, _, _, pin, get, _, cached | ⟨_, u, v, _, gate, call, _⟩⟩ := settlement_effect settled
  · cases cached.2.1
  · rcases gate with ⟨_, rfl⟩ | ⟨_, _, _, _, configured, _⟩
    · exact ⟨_, v, call, _, _, _, verified, rows, ‹_›, ‹_›, settled, settlement_effect settled, pin, get⟩
    · simp [policy] at configured

private theorem reconcile_row (policy : worker.terminalFailure = none) (rel : worker.release = release)
    (run : worker.recoverBinding journal boundary binding true s = .ok (h, .ok (.settled true)) t) :
    ∃ u v, worker.Reconciled release journal boundary binding h s t u v := by
  apply Triple.of_ok run; unfold recoverBinding; simp only [policy]; vcgen
  all_goals simp only [Prod.mk.injEq, Except.ok.injEq, Option.isSome_none,
    reduceCtorEq, Bool.false_eq_true, Bool.not_eq_true, and_false] at *
  all_goals obtain ⟨rfl, hset⟩ := (‹_› : _ = h ∧ _); cases hset; subst_vars
  all_goals obtain ⟨u, v, call, a, p, b, c, rows, tail⟩ := finish policy rfl ‹_›
  · exact ⟨u, v, rfl, ‹_›, call, _, a, p, b, c, rows, .inl ‹_›, tail⟩
  · exact ⟨u, v, rfl, ‹_›, call, _, a, p, b, c, rows, .inr ⟨_, _, ‹_›, ‹_›, ‹_›⟩, tail⟩
end

/-- A row's position in this successful page. The scan consumes the inventory
in order, including the calls before and after the reported release. -/
public def PagePosition (worker : Worker UInt64 UInt64 String Output Decision)
    (journal : ManagedJournal UInt64 UInt64 String) (boundary : ManagedExecution UInt64 UInt64 String Output)
    (bindings : Array (ManagedBinding UInt64 UInt64 String)) (results : Array (DispatchHandle × Except IO.Error Settlement))
    (member : ManagedBinding UInt64 UInt64 String) (h : DispatchHandle) (read a b t : World) : Prop :=
  let visit := fun row => worker.recoverBinding journal boundary row true
  visit member a = .ok (h, .ok (.settled true)) b ∧
    ∃ left right prior later, bindings.toList = left ++ member :: right ∧
      results.toList = prior ++ (h, .ok (.settled true)) :: later ∧
      left.mapM visit read = .ok prior a ∧ right.mapM visit b = .ok later t

/-- Invert the opened worker's sweep through the selected journal, exact
inventory member, matched occurrence and verified positive release callback. -/
public theorem reconciled_page {lineage execution launches check}
    {after next : Option ManagedCursor} {limit : Nat} {results} {initial openedAt : World}
    (opened : openManagedWorkerAt lineage execution release launches boundary initial = .ok worker openedAt)
    (run : (worker.withLaunchCheck check).reconcileManagedPage after limit s = .ok (next, results) t)
    (settled : (h, .ok (.settled true)) ∈ results) :
    ∃ journal bindings read, launches.managed = some journal ∧
      journal.unsettled boundary.scope { after, limit := some limit } s = .ok bindings read ∧
      ∃ member ∈ bindings, ∃ a b u v,
        (worker.withLaunchCheck check).PagePosition journal boundary bindings results member h read a b t ∧
        (worker.withLaunchCheck check).Reconciled release journal boundary member h a b u v := by
  obtain ⟨journal, selected, bindings, read, managed, listed, member, mem, a, b, called⟩ := page_binding run settled
  obtain ⟨_, _, found, rfl⟩ := openManagedWorkerAt_eq opened; cases managed
  obtain ⟨u, v, recovered⟩ := reconcile_row (release := release) rfl rfl called.1
  exact ⟨_, bindings, read, found, listed, member, mem, a, b, u, v, called, recovered⟩

open Hydra.Protocol.WorkerControl.Managed

private theorem retained_suffix {A O : Type} {owner : Binding A O}
    {required : Set O} {closed : Quiescence A O → Prop} {first last : State A O} {labels} {e : Quiescence A O}
    (tail : (session owner required closed).MTr first labels last) (settled : first.retained = .settled e) :
    last.retained = .settled e ∧ .settlement (.settled true) ∉ labels := by
  induction tail with
  | refl => exact ⟨settled, by simp⟩
  | @stepL _ label middle _ _ step _ ih =>
    have one : middle.retained = .settled e ∧ label ≠ .settlement (.settled true) := by cases step <;> simp_all
    exact ⟨(ih one.1).1, by simp [(ih one.1).2, Ne.symm one.2]⟩

/-- Match the extracted callback to the receipt of this invocation in the
ordered recovery session. Every subsequent finite trace keeps its exact
evidence, even through attachment loss, and excludes a fresh start or release. -/
public theorem Reconciled.retained
    {epoch : Nat} {required : Set ExecutionIdentity} {closed : Quiescence DispatchHandle ExecutionIdentity → Prop}
    {before after last : State DispatchHandle ExecutionIdentity} {earlier later}
    (row : worker.Reconciled release journal boundary binding h s t u v)
    (history : (session ⟨h, boundary.identity h, epoch⟩ required closed).MTr .initial earlier before)
    (paired : ∀ released, release h u = .ok released v →
      (session ⟨h, boundary.identity h, epoch⟩ required closed).Tr before (.settlement (.settled released)) after)
    (suffix : (session ⟨h, boundary.identity h, epoch⟩ required closed).MTr after later last) :
    ∃ e : Quiescence DispatchHandle ExecutionIdentity,
      e.Exact ⟨h, boundary.identity h, epoch⟩ required (closed e) ∧
      last.retained = .settled e ∧ .settlement (.settled true) ∉ later ∧ .start .started ∉ later := by
  have actual := paired true row.2.2.1; have through := Cslib.LTS.MTr.stepR _ history actual
  cases actual
  obtain ⟨e, found, eligible⟩ := settlement_requires_exact_evidence through (by simp [Retained.phase, Hydra.WorkerExecution.Phase.holds])
  cases Option.some.inj found; obtain ⟨kept, once⟩ := retained_suffix suffix rfl
  exact ⟨_, eligible, kept, once, (consumed_never_rearms suffix).2⟩
end
end Hydra.Agent.ExecutionAuthority.Worker
