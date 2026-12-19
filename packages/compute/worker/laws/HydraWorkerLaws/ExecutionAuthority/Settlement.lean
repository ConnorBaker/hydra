module

public import HydraWorkerLaws.ExecutionAuthority.Retirement
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerSession.Protocol.WorkerControl
import all HydraWorkerLaws.ExecutionAuthority.Retirement
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Core
import all HydraAuthority.WorkerExecution
import HydraFoundationProof.WP
import HydraFoundationProof.Mutex

/-! Distinguish a settled cache hit from a release callback and the
subsequent write. The callback observes the full handle, but a ledger
adapter can project that handle to its key and assignment. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase)
open Hydra.Protocol.WorkerControl (Step)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {h : DispatchHandle} {s t : Token} {released : Bool}

private theorem atomic_some_lift_io_ok {α β} {x : IO β} {r : IO.Ref α} {p : Option β} {s t : Token}
    (h : (Option.mapM (fun x' => liftM x') (some x) : Std.AtomicT α IO (Option β)) r s = .ok p t) :
    ∃ b, p = some b ∧ x s = .ok b t := by
  change (some <$> (liftM x : Std.AtomicT α IO β)) r s = .ok p t at h
  apply Triple.of_ok h
  refine Triple.intro fun u hu => ?_
  rw [hu, ← AtomicT.wp_apply_eq (x := some <$> (liftM x : Std.AtomicT α IO β))
    (post := fun p' _ u' => p' = p → u' = t → ∃ b, p = some b ∧ x s = .ok b t)
    (eposts := fun _ _ => True)]
  apply WPMonad.map_le_wp_map some (liftM x : Std.AtomicT α IO β)
    (fun p' _ u' => p' = p → u' = t → ∃ b, p = some b ∧ x s = .ok b t)
    (fun _ _ => True) r s
  apply (Spec.monadLift_AtomicT (β := α) x
    (fun b _ u' => some b = p → u' = t → ∃ b', p = some b' ∧ x s = .ok b' t)
    (fun _ _ => True)).le_wp r s
  rw [EIO.wp_apply_eq]
  cases hx' : x s with
  | ok b u' => exact fun hp hu' => ⟨b, hp.symm, hu' ▸ rfl⟩
  | error _ _ => trivial

/-- The optional policy for reporting joined failures can defer settlement
of the current dispatch. On that path only a retired unused grant passes. -/
public def SettlementGate (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (s t : Token) : Prop :=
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
    (h : DispatchHandle) (released : Bool) (s t : Token) : Prop :=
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
  unfold settle at ok
  obtain ⟨written, locked, unlocked⟩ := atomic_ok ok
  obtain ⟨⟨⟩, a, checked, rest⟩ := atomic_bind locked
  obtain ⟨rows, b, got, branch⟩ := atomic_bind rest
  split at branch
  case h_2 => cases (atomic_pure_ok branch).1
  rename_i i row found
  refine ⟨a, rows, b, i, row, atomic_lift_io_ok checked, read_ok got, found, ?_⟩
  split at branch
  case h_3 => cases (atomic_pure_ok branch).1
  case h_1 phase =>
    obtain ⟨heq, rfl⟩ := atomic_pure_ok branch
    cases heq
    exact .inl ⟨phase, rfl, unlocked, fun _ => .retained _⟩
  rename_i phase
  right
  refine ⟨phase, ?_⟩
  simp only [phase] at branch
  suffices ∃ u, worker.SettlementGate h b u ∧
      Atomic (do
        let result ← worker.release h
        set (rows.set! i { row with phase := .settled })
        return .settled result) (Hydra.WP.Mutex.ref worker.entries) u (Settlement.settled released) written by
    obtain ⟨u, gate, invoked⟩ := this
    obtain ⟨_, v, release, rest⟩ := atomic_bind invoked
    obtain ⟨⟨⟩, endWrite, put, done⟩ := atomic_bind rest
    obtain ⟨heq, rfl⟩ := atomic_pure_ok done
    cases heq
    exact ⟨u, v, _, gate, atomic_lift_io_ok release, post_exact found _ rfl, put, unlocked,
      fun _ _ => by rw [phase]; exact .released _ rfl⟩
  cases policy : worker.terminalFailure with
  | none =>
    rw [policy] at branch
    exact ⟨b, .inl ⟨policy, rfl⟩, branch⟩
  | some pair =>
    rcases pair with ⟨owner, decision⟩
    rw [policy] at branch
    dsimp only at branch
    split at branch
    case isFalse => cases (atomic_pure_ok branch).1
    rename_i same
    obtain ⟨current, u, read, branch⟩ := atomic_bind branch
    split at branch
    case isFalse other =>
      exact ⟨u, .inr ⟨owner, decision, current, u, policy, same, atomic_lift_io_ok read, .inl ⟨other, rfl⟩⟩, branch⟩
    rename_i original
    split at branch
    case h_2 => cases (atomic_pure_ok branch).1
    rename_i journal installed
    obtain ⟨permission, v, status, branch⟩ := atomic_bind branch
    split at branch
    case isFalse => cases (atomic_pure_ok branch).1
    rename_i retired
    subst permission
    exact ⟨v, .inr ⟨owner, decision, current, u, policy, same, atomic_lift_io_ok read,
      .inr ⟨original, journal, installed, atomic_lift_io_ok status⟩⟩, branch⟩

/-- A positive return from the installed callback on the full handle. -/
public def Released (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (s t : Token) : Prop :=
  worker.release h s = .ok true t

/-- A true result came from the release callback for this handle. The
settlement step starts at the verified quiescent cache entry. This local
step does not supply the evidence that established quiescence. -/
public theorem SettlementEffect.released_now {Confirmed : Prop}
    (effect : worker.SettlementEffect h true s t) :
    ∃ u v, worker.Released h u v ∧
      Step Confirmed .quiescent .settle .settled := by
  obtain ⟨_, _, _, _, _, _, _, _, cached | written⟩ := effect
  · cases cached.2.1
  · obtain ⟨phase, u, v, _, _, call, _, _, _, step⟩ := written
    exact ⟨u, v, call, phase ▸ step rfl Confirmed⟩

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
  unfold openWorker openDirectWorker at opened
  obtain ⟨_, _, _, rest⟩ := eio_bind_ok opened
  obtain ⟨_, _, _, done⟩ := eio_bind_ok rest
  obtain ⟨rfl, rfl⟩ := eio_pure_ok done
  rfl

/-- The managed constructor delegates to the same ledger operation. -/
public theorem ReleasesTo.managed {launches boundary}
    (opened : openManagedWorker ledger launches boundary s = .ok worker t) :
    worker.ReleasesTo ledger := by
  unfold openManagedWorker openManagedWorkerAt at opened
  obtain ⟨_, _, _, rest⟩ := eio_bind_ok opened
  cases journal : launches.managed with
  | none => rw [journal] at rest; exact False.elim (eio_throw_absurd rest)
  | some log =>
    rw [journal] at rest
    obtain ⟨_, _, _, opened⟩ := eio_bind_ok rest
    obtain ⟨_, _, _, done⟩ := eio_bind_ok opened
    obtain ⟨rfl, rfl⟩ := eio_pure_ok done
    rfl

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
    (h : DispatchHandle) (s b : Token) : Prop :=
  ∃ a rows, worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    ((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) a = ⟨rows, b⟩ ∧ findEntry rows h = none

/-- The phase selected by the launch and managed reads on a cold cache.
A claimed permission needs the same execution identity, even on replay. -/
@[expose] public def Restore (h : DispatchHandle)
    (launches : Journal UInt64 UInt64 String) (journal : ManagedJournal UInt64 UInt64 String)
    (boundary : ManagedExecution UInt64 UInt64 String Output) (b : Token) (phase : Phase) : Prop :=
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
  {boundary : ManagedExecution UInt64 UInt64 String Output} {b x y : Token}

/-- A cold managed Bind installs the phase selected by its own reads. -/
public theorem RetirementRoute.restored
    (route : worker.RetirementRoute launches journal boundary)
    (cold : worker.BindMiss h s b) (bound : worker.bind h s = .ok .bound t) :
    ∃ phase, worker.Attachment h s t true phase ∧ Restore h launches journal boundary b phase := by
  obtain ⟨a, rows, verified, fetched, miss⟩ := cold
  unfold bind at bound
  obtain ⟨z, locked, released⟩ := atomic_ok bound
  obtain ⟨value, aa, checked, rest⟩ := atomic_bind locked
  have checkedIO := atomic_lift_io_ok checked
  rw [verified] at checkedIO
  cases checkedIO
  obtain ⟨_, _, got, branch⟩ := atomic_bind rest
  have read := read_ok got
  rw [fetched] at read
  cases read
  rw [miss] at branch
  simp only [route.1, route.2] at branch
  obtain ⟨perm, c, status, consider⟩ := atomic_bind branch
  obtain ⟨kind, rfl, looked⟩ := atomic_some_lift_io_ok status
  have inserted (p : Phase) (adm : p = .pending ∨ p = .active ∨ p = .quiescent)
      (v : Token) (done : Atomic (do
        set (rows.push ⟨h, p, none⟩)
        pure BindResult.bound) (Hydra.WP.Mutex.ref worker.entries) v .bound z) :
      worker.Attachment h s t true p := by
    obtain ⟨_, _, put, done⟩ := atomic_bind done
    obtain ⟨_, hw⟩ := atomic_pure_ok done
    rw [hw] at put
    refine ⟨a, rows, b, z, verified, fetched, released, ?_⟩
    rw [miss]
    exact ⟨rfl, adm, v, put⟩
  cases kind with
  | unknown =>
    simp only [Atomic, atomic_pure_bind] at consider
    cases (atomic_pure_ok consider).1
  | unrecorded =>
    obtain ⟨current, v, _, rest⟩ := atomic_bind consider
    by_cases now : current = some h.dispatch
    · simp only [now, ↓reduceIte, Atomic, atomic_pure_bind] at rest
      exact ⟨_, inserted _ (.inl rfl) v rest, _, _, looked, rfl⟩
    · simp only [now, ↓reduceIte, Atomic, atomic_pure_bind] at rest
      cases (atomic_pure_ok rest).1
  | retiredUnused =>
    simp only [Atomic, atomic_pure_bind] at consider
    exact ⟨_, inserted _ (.inr (.inr rfl)) c consider, _, _, looked, rfl⟩
  | claimed | retiredClaimed =>
    obtain ⟨permission, v, read, rest⟩ := atomic_bind consider
    cases permission with
    | none =>
      simp only [Option.map_none, Atomic, atomic_pure_bind] at rest
      cases (atomic_pure_ok rest).1
    | some claim =>
      simp only [Option.map_some, Atomic, atomic_pure_bind] at rest
      have facts := permission_read (journal := journal) (boundary := boundary) (handle := h)
        (s := c) (t := v) (p := claim) (atomic_lift_io_ok read)
      exact ⟨_, inserted (if claim.quiescence.isSome then .quiescent else .active)
        (.inr (by split <;> simp)) v rest, _, _, looked, claim, v, facts.1, facts.2, rfl⟩

/-- An insertion witness fixes the verified miss, without assuming that
arbitrary insertion witnesses identify the same phase. -/
public theorem Attachment.miss {phase}
    (installed : worker.Attachment h s t true phase) : ∃ b, worker.BindMiss h s b := by
  obtain ⟨a, rows, b, _, ok, got, _, fresh⟩ := installed
  refine ⟨b, a, rows, ok, got, ?_⟩
  cases found : findEntry rows h with
  | none => rfl
  | some pair =>
    rw [found] at fresh
    cases fresh.1

/-- Phase of the entry actually read under the settlement lock. -/
public def SettleRead (worker : Worker UInt64 UInt64 String Output Decision)
    (h : DispatchHandle) (x u : Token) (phase : Phase) : Prop :=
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
  obtain ⟨a, rows, u, i, row, verified, fetched, found, hit | write⟩ := settlement_effect settled
  · have same := kept p .settled u inserted source ⟨a, rows, i, row, verified, fetched, found, hit.1⟩
    subst p
    obtain ⟨kind, _, _, choice⟩ := source
    cases kind <;> simp only [reduceCtorEq] at choice
    all_goals
      obtain ⟨_, _, _, _, impossible⟩ := choice
      split at impossible <;> contradiction
  · obtain ⟨quiet, v, w, _, gate, call, _⟩ := write
    have sample : worker.SettleRead h x u .quiescent :=
      ⟨a, rows, i, row, verified, fetched, found, quiet⟩
    have same := kept p .quiescent u inserted source sample
    subst p
    unfold ReleasesTo at releases
    rw [releases] at call
    exact ⟨inserted, source, u, v, w, sample, gate, call⟩

end Hydra.Agent.ExecutionAuthority.Worker
