module
public import HydraWorkerLaws.ExecutionAuthority.Launch
import HydraFoundation.EST
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Core
import all Init.System.ST
import all Init.System.IO
import all Init.Control.StateRef
import all Std.Sync.Mutex
import all HydraAuthority.WorkerExecution

/-! A cache bound before a shared launch can remain pending after revoke.
A positive managed confirmation must recover or record evidence for the
exact execution identity. Trust in that evidence belongs to the boundary.
-/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.WorkerExecution (Phase Event)
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (Journal ManagedJournal)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {handle : DispatchHandle} {s t : Token}

/-- A pending retirement reply reads this pending cache entry under lock
and observes a claimed dispatch at the configured managed worker. -/
public def DeferredRevoke (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (s t : Token) : Prop :=
  ∃ a rows u i row launches v,
    worker.verify (worker.entries.mutex.lock s).state = .ok () a ∧
    (worker.entries.ref.get : BaseIO _) a = ⟨rows, u⟩ ∧
    findExact rows handle = some (i, row) ∧ row.phase = .pending ∧
    worker.launches = some launches ∧ worker.managed.isSome ∧
    launches.retire handle.key handle.dispatch u = .ok .claimed v ∧
    (worker.entries.mutex.unlock v).state = t

private theorem revoked_ne_pending {α : Type} {ref : IO.Ref α} {update : Std.AtomicT α IO Unit}
    {phase : Phase} {s t : Token}
    (h : Atomic (update >>= fun _ => pure (some (phase.advance (.revoke : Event Unit))))
      ref s (some .pending) t) : False := by
  obtain ⟨_, w, _, last⟩ := atomic_bind h
  change EST.Out.ok (some (phase.advance (.revoke : Event Unit))) w =
    EST.Out.ok (some Phase.pending) t at last
  cases phase <;> cases last

/-- A pending reply requires a managed worker and a reported claim. Retirement
of an unused permission would have returned a different phase. -/
public theorem revoke_pending (ok : worker.revoke handle s = .ok (some .pending) t) :
    worker.DeferredRevoke handle s t := by
  unfold revoke at ok
  obtain ⟨v, locked, released⟩ := atomic_ok ok
  obtain ⟨_, a, verified, read⟩ := atomic_bind locked
  obtain ⟨rows, u, got, branch⟩ := atomic_bind read
  split at branch
  case h_2 => cases branch
  rename_i _ i row found
  dsimp only at branch
  split at branch
  case h_1 journal present =>
    obtain ⟨retired, w, retiredAt, outcome⟩ := atomic_bind branch
    cases retired with
    | unavailable => cases outcome
    | claimed =>
      simp only at outcome
      split at outcome
      · rename_i managed
        change EST.Out.ok (some row.phase) w = EST.Out.ok (some Phase.pending) v at outcome
        obtain ⟨same, rfl⟩ := EST.Out.ok.inj outcome
        exact ⟨a, rows, u, i, row, journal, w, verified, read_ok got, found,
          Option.some.inj same, present, managed, retiredAt, released⟩
      · split at outcome
        · cases outcome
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
  obtain ⟨_, u, verified, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨seen, v, read, branch⟩ := EST.bind_ok.mp rest
  cases seen with
  | none => cases branch
  | some row =>
    refine ⟨v, row.phase, u, row, verified, ?_, rfl⟩
    change EST.Out.ok (worker.observeLocal handle u).val (worker.observeLocal handle u).state =
      EST.Out.ok (some row) v at read
    obtain ⟨value, rfl⟩ := EST.Out.ok.inj read
    rw [← value]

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
  obtain ⟨seen, u, read, result⟩ := EST.bind_ok.mp ok
  change EST.Out.ok (seen.filter _) u = EST.Out.ok (some p) t at result
  obtain ⟨found, rfl⟩ := EST.Out.ok.inj result
  obtain ⟨rfl, exact⟩ := Option.filter_eq_some_iff.mp found
  exact ⟨read, of_decide_eq_true exact⟩

private theorem quiet_read {journal : ManagedJournal UInt64 UInt64 String}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {previous : Phase} (fresh : previous ≠ .quiescent)
    (ok : worker.confirmManaged handle journal boundary previous s = .ok (some .quiescent) t) :
    ∃ launches, worker.launches = some launches ∧ QuietRead handle launches journal boundary s := by
  unfold confirmManaged at ok
  split at ok
  · cases ok; exact (fresh rfl).elim
  cases configured : worker.launches <;> rw [configured] at ok
  case none => cases ok; contradiction
  rename_i launches
  dsimp only at ok
  obtain ⟨permission, u, read, rest⟩ := EST.bind_ok.mp ok
  cases permission with
  | none => cases rest; contradiction
  | some p =>
    obtain ⟨found, identity⟩ := permission_read read
    refine ⟨launches, rfl, p, u, found, identity, ?_⟩
    dsimp only at rest
    split at rest
    · rename_i absent
      right
      refine ⟨by simpa using absent, ?_⟩
      obtain ⟨retired, a, retirement, second⟩ := EST.bind_ok.mp rest
      split at second
      case isFalse => cases second; contradiction
      subst retired
      obtain ⟨observed, b, quiet, check⟩ := EST.bind_ok.mp second
      cases observed with
      | none => cases check; contradiction
      | some evidence =>
        simp only at check
        split at check
        case isFalse => cases check; contradiction
        rename_i same
        obtain ⟨recorded, c, committed, branch⟩ := EST.bind_ok.mp check
        split at branch
        case isFalse => cases branch; contradiction
        subst recorded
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
  obtain ⟨_, a, check, rest⟩ := EST.bind_ok.mp ok
  rw [checked] at check
  cases check
  obtain ⟨seen, b, read, result⟩ := EST.bind_ok.mp rest
  change EST.Out.ok (worker.observeLocal handle u).val (worker.observeLocal handle u).state =
    EST.Out.ok seen b at read
  rw [observed] at read
  cases read
  simp only [phase] at result
  cases route : worker.managed with
  | none => rw [route, ordinary route] at result; cases result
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
  unfold openManagedWorker at ok
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp ok
  cases found : launches.managed <;> simp only [found] at rest
  · cases rest
  · rename_i journal
    obtain ⟨_, _, _, post⟩ := EST.bind_ok.mp rest
    obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp post
    cases done
    exact ⟨journal, rfl, rfl, rfl⟩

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
