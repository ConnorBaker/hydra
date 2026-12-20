module

public import HydraWorkerLaws.ExecutionAuthority.Retirement
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerSession.Protocol.WorkerControl
import all HydraWorkerLaws.ExecutionAuthority.Retirement
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Core
import all HydraAuthority.WorkerExecution
public import HydraFoundationProof.WP
import HydraFoundationProof.Mutex
import all HydraWorkerLaws.ExecutionAuthority.Observation

/-! Distinguish a settled cache hit from a release callback and the
subsequent write. The callback observes the full handle, but a ledger
adapter can project that handle to its key and assignment. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase)
open Hydra.Protocol.WorkerControl (Step)
open Hydra.WP Std.WP

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {h : DispatchHandle} {s t : World} {released : Bool}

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
public theorem settlement_effect (ok : worker.settle h s = .ok (.settled released) t) :
    worker.SettlementEffect h released s t := by
  apply Triple.of_ok ok
  unfold settle
  vcgen
  all_goals try contradiction
  all_goals simp only [Settlement.settled.injEq] at *
  all_goals subst_vars
  · exact ⟨_, _, _, _, _, ‹_›, ‹_›, ‹_›, .inl ⟨‹_›, rfl, rfl, fun _ => .retained _⟩⟩
  all_goals
    have hquiet : _ = Phase.quiescent := ‹_ = Phase.quiescent›
    have hfound : findExact _ h = some (_, _) := ‹findExact _ h = some _›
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
public def Released (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (s t : World) : Prop :=
  worker.release h s = .ok true t

/-- A true result came from the release callback for this handle. The
settlement step starts at the verified quiescent cache entry. This local
step does not supply the evidence that established quiescence. -/
public theorem SettlementEffect.released_now {Confirmed : Prop}
    (effect : worker.SettlementEffect h true s t) :
    ∃ u v, worker.Released h u v ∧
      Step Confirmed .quiescent .settle .settled := by
  obtain ⟨_, _, _, _, _, _, _, _, cached | ⟨phase, u, v, _, _, call, _, _, _, step⟩⟩ := effect
  · cases cached.2.1
  · exact ⟨u, v, call, phase ▸ step rfl Confirmed⟩

variable {Read : Type}
  {ledger : Hydra.Completion.ReservedStore UInt64 UInt64 String Decision Read}

/-- Identify the adapter that projects a full handle to the reservation
key and assignment. Its provider must protect the grant history. -/
public def ReleasesTo (worker : Worker UInt64 UInt64 String Output Decision)
    (ledger : Hydra.Completion.ReservedStore UInt64 UInt64 String Decision Read) : Prop :=
  worker.release = fun h => ledger.release h.key h.dispatch.assignment

/-- A direct worker opened on a reserved ledger delegates its release. -/
public theorem ReleasesTo.opened {execute trust launches}
    (opened : openWorker ledger execute trust launches s = .ok worker t) :
    worker.ReleasesTo ledger := by
  obtain ⟨_, rfl⟩ := openDirectWorker_eq opened; rfl

/-- The managed constructor delegates to the same ledger operation. -/
public theorem ReleasesTo.managed {launches boundary}
    (opened : openManagedWorker ledger launches boundary s = .ok worker t) :
    worker.ReleasesTo ledger := by
  obtain ⟨_, _, _, rfl⟩ := openManagedWorkerAt_eq opened; rfl

/-- Adding launch preflight leaves release unchanged. -/
public theorem ReleasesTo.withLaunchCheck (route : worker.ReleasesTo ledger) (check) :
    (worker.withLaunchCheck check).ReleasesTo ledger := route

/-- Recover the exact positive ledger invocation and both local IO boundaries. -/
public theorem Released.at_ledger (route : worker.ReleasesTo ledger) (released : worker.Released h s t) :
    ledger.release h.key h.dispatch.assignment s = .ok true t := by
  unfold Released at released
  rw [route] at released
  exact released

open Hydra.Agent.Recovery (Journal ManagedJournal)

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
  {boundary : ManagedExecution UInt64 UInt64 String Output} {b x y : World}

section
set_option experimental.vcgen true

/-- A cold managed Bind installs the phase selected by its own reads. -/
public theorem RetirementRoute.restored
    (route : worker.RetirementRoute launches journal boundary)
    (cold : worker.BindMiss h s b) (bound : worker.bind h s = .ok .bound t) :
    ∃ phase, worker.Attachment h s t true phase ∧ Restore h launches journal boundary b phase := by
  obtain ⟨a, rows, verified, fetched, miss⟩ := cold
  apply Triple.of_ok (P := id (∃ phase, worker.Attachment h s t true phase ∧
      Restore h launches journal boundary b phase)) bound
  unfold bind
  vcgen
  all_goals try contradiction
  all_goals
    have hchk : worker.verify _ = .ok () _ := ‹_›
    cases verified.symm.trans hchk
    have hread : ((Mutex.ref worker.entries).get : BaseIO _) _ = _ := ‹_›
    cases fetched.symm.trans hread
    try (rw [miss] at *; contradiction)
  all_goals
    simp only [route.1, route.2, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at *
    try (obtain ⟨_, rfl, _⟩ := ‹∃ a, _ = some a ∧ _›)
    try (obtain ⟨rfl, rfl⟩ := ‹journal = _ ∧ boundary = _›)
    subst_vars
    have hr := ‹ReaderT.run (Option.mapM (fun journal : Journal UInt64 UInt64 String =>
      (monadLift (journal.read h.key h.dispatch) : Std.AtomicT _ IO _)) (some launches))
      (Mutex.ref worker.entries) b = _›
    obtain ⟨_, hreq, hread⟩ := AtomicT.some_mapM_lift_EIO_ok (x := launches.read h.key h.dispatch) hr
    cases hreq
  all_goals
    have href := congrArg
      (fun x : ST.Out IO.RealWorld Unit => (EST.Out.ok () x.state : EST.Out IO.Error IO.RealWorld Unit))
      ‹ST.Ref.set (m := BaseIO) (Mutex.ref worker.entries) _ _ = _›
  · exact ⟨_, ⟨a, rows, b, _, verified, fetched, rfl,
        by rw [miss]; exact ⟨rfl, .inr (.inr rfl), _, by rw [AtomicT.set_EIO_eq]; exact href⟩⟩,
      _, _, hread, rfl⟩
  · have heq := ‹(if current = some h.dispatch then some Phase.pending else none) = some _›
    by_cases hc : current = some h.dispatch
    · simp only [hc, ↓reduceIte] at heq; cases heq
      exact ⟨_, ⟨a, rows, b, _, verified, fetched, rfl,
          by rw [miss]; exact ⟨rfl, .inl rfl, _, by rw [AtomicT.set_EIO_eq]; exact href⟩⟩,
        _, _, hread, rfl⟩
    · simp only [hc, ↓reduceIte] at heq; cases heq
  all_goals
    have hmp := ‹managedPermission journal boundary h _ = .ok (some _) _›
    have facts := permission_read (journal := journal) (boundary := boundary) (handle := h) hmp
    exact ⟨_, ⟨a, rows, b, _, verified, fetched, rfl,
        by rw [miss]; exact ⟨rfl, .inr (by split <;> simp), _, by rw [AtomicT.set_EIO_eq]; exact href⟩⟩,
      _, _, hread, _, _, facts.1, facts.2, rfl⟩

end

/-- An insertion witness fixes the verified miss, without assuming that
arbitrary insertion witnesses identify the same phase. -/
public theorem Attachment.miss {phase}
    (installed : worker.Attachment h s t true phase) : ∃ b, worker.BindMiss h s b := by
  obtain ⟨a, rows, b, _, ok, got, _, fresh⟩ := installed
  refine ⟨b, a, rows, ok, got, ?_⟩
  cases found : findEntry rows h with
  | none => rfl
  | some _ => rw [found] at fresh; cases fresh.1

/-- Phase of the entry actually read under the settlement lock. -/
public def SettleRead (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (x u : World) (phase : Phase) : Prop :=
  ∃ a rows i row, worker.verify (worker.entries.mutex.lock x).state = .ok () a ∧
    ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, u⟩ ∧
    findExact rows h = some (i, row) ∧ row.phase = phase

/-- If Settle sees the phase recovered on a cold Bind, a settled response
requires a quiescent insertion and a ledger callback, even for false.
A cache hit on a prior settlement cannot witness this path. -/
public theorem RetirementRoute.reattached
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
  · have same := kept p .settled u inserted source ⟨a, rows, i, row, verified, fetched, found, hit.1⟩
    subst p
    obtain ⟨kind, _, _, choice⟩ := source
    cases kind <;> simp only [reduceCtorEq] at choice
    all_goals obtain ⟨_, _, _, _, impossible⟩ := choice; split at impossible <;> contradiction
  · have sample : worker.SettleRead h x u .quiescent := ⟨a, rows, i, row, verified, fetched, found, quiet⟩
    have same := kept p .quiescent u inserted source sample
    subst p; unfold ReleasesTo at releases; rw [releases] at call
    exact ⟨inserted, source, u, v, w, sample, gate, call⟩

end Hydra.Agent.ExecutionAuthority.Worker
