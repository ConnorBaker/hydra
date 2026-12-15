module

public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorker.Protocol.WorkerControl
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Core
import all Init.System.ST
import all Init.System.IO
import all Init.Control.StateRef
import all Std.Sync.Mutex
import all HydraAuthority.WorkerExecution
import HydraFoundation.EST

/-! Distinguish a settled cache hit from a release callback and the
subsequent write. The callback observes the full handle, but a ledger
adapter can project that handle to its key and assignment. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase)
open Hydra.Protocol.WorkerControl (Step)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Output Decision : Type}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {h : DispatchHandle} {s t : Token} {released : Bool}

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
    (worker.entries.ref.get : BaseIO _) a = ⟨rows, b⟩ ∧
    findExact rows h = some (i, row) ∧
    ((row.phase = .settled ∧ released = false ∧ (worker.entries.mutex.unlock b).state = t ∧
        ∀ confirmed : Prop, Step confirmed row.phase .settle row.phase) ∨
      (row.phase = .quiescent ∧ ∃ u v written,
        worker.SettlementGate h b u ∧
        worker.release h u = .ok released v ∧
        let next := rows.set! i { row with phase := .settled }
        findExact next h = some (i, { row with phase := .settled }) ∧
        (set next : Std.AtomicT _ IO Unit) worker.entries.ref v = .ok () written ∧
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
  case h_2 => cases branch
  rename_i i row found
  refine ⟨a, rows, b, i, row, checked, read_ok got, found, ?_⟩
  split at branch
  case h_3 => cases branch
  case h_1 phase =>
    cases branch
    exact .inl ⟨phase, rfl, unlocked, fun _ => .retained _⟩
  rename_i phase
  right
  refine ⟨phase, ?_⟩
  simp only [phase] at branch
  suffices ∃ u, worker.SettlementGate h b u ∧
      Atomic (do
        let result ← worker.release h
        set (rows.set! i { row with phase := .settled })
        return .settled result) worker.entries.ref u (Settlement.settled released) written by
    obtain ⟨u, gate, invoked⟩ := this
    obtain ⟨_, v, release, rest⟩ := atomic_bind invoked
    obtain ⟨⟨⟩, endWrite, put, done⟩ := atomic_bind rest
    cases done
    exact ⟨u, v, _, gate, release, post_exact found _ rfl, put, unlocked,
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
    case isFalse => cases branch
    rename_i same
    obtain ⟨current, u, read, branch⟩ := atomic_bind branch
    split at branch
    case isFalse other =>
      exact ⟨u, .inr ⟨owner, decision, current, u, policy, same, read, .inl ⟨other, rfl⟩⟩, branch⟩
    rename_i original
    split at branch
    case h_2 => cases branch
    rename_i journal installed
    obtain ⟨permission, v, status, branch⟩ := atomic_bind branch
    split at branch
    case isFalse => cases branch
    rename_i retired
    subst permission
    exact ⟨v, .inr ⟨owner, decision, current, u, policy, same, read,
      .inr ⟨original, journal, installed, status⟩⟩, branch⟩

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
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp rest
  cases done
  rfl

/-- The managed constructor delegates to the same ledger operation. -/
public theorem ReleasesTo.managed {launches boundary}
    (opened : openManagedWorker ledger launches boundary s = .ok worker t) :
    worker.ReleasesTo ledger := by
  unfold openManagedWorker at opened
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp opened
  cases journal : launches.managed with
  | none => rw [journal] at rest; cases rest
  | some log =>
    rw [journal] at rest
    obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp rest
    obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp opened
    cases done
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

end Hydra.Agent.ExecutionAuthority.Worker
