module

public import HydraWorkerRecovery.WorkerInstance

/-! A serial, per-identity controller for a bounded warm pool. The grant
authority owns demand and the launch gate. The replica provider owns desired
state and readiness. Closing gates launches, never grants or settlement. -/

namespace Hydra.Controller.WarmPool

open Hydra.Agent (WorkerInstance)

/-- A stable identity and the operator's warm floor. -/
public structure Worker where
  /-- Unique within the protected reservation history. -/
  claimant : UInt64
  /-- Keep this worker provisioned even without a charged assignment. -/
  baseline : Bool
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- One atomic observation from the protected grant history. -/
public structure Demand where
  /-- Any retained charge for this identity, including superseded work. -/
  charged : Bool
  /-- Executor lifetime eligible for a new launch permit, if any. -/
  admitted : Option WorkerInstance
  /-- Monotone count of successful grants, including released assignments. -/
  generation : Nat
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- The gate has an admitted executor. -/
@[expose] public def Demand.openForLaunch (d : Demand) : Bool := d.admitted.isSome

/-- All operations use one pinned history. The caller serializes gate
writers for each claimant. New gates start closed. Re-enrollment preserves
existing bindings. A failed call raises an error. -/
public structure Ledger where
  /-- Read the gate, charge presence and grant count together. -/
  observe : UInt64 → IO Demand
  /-- Atomically close only if the grant count still matches and no
  assignment is charged. False means the check failed. -/
  closeIdle : UInt64 → Nat → IO Bool
  /-- Permit launches after the provider confirms this identity ready. -/
  reopen : UInt64 → WorkerInstance → IO Unit

/-- A coherent provider observation of one configured worker. -/
public structure View where
  /-- Opaque version including resource identity. -/
  version : String
  /-- A single replica is requested. -/
  desired : Bool
  /-- A current replica is ready to serve this claimant. -/
  serving : Option WorkerInstance
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- The provider reports a serving executor. -/
@[expose] public def View.ready (v : View) : Bool := v.serving.isSome

/-- A conditional writer for an identified replica. Even writing the same
desired state must consume the observed version. Reads respect completed
writes. Conflicts and unobserved replies raise errors. -/
public structure Provider where
  /-- Read the configured identity's current version, intent and readiness. -/
  observe : UInt64 → IO View
  /-- Set one or zero replicas conditional on claimant and version. -/
  set : UInt64 → String → Bool → IO Unit

/-- Volatile idle evidence. Keep only the result of the last successful
turn for this worker. Forget it on failed observations, restart or rebinding. -/
public structure Idle where
  private mk ::
  /-- Identity whose grants were counted. -/
  claimant : UInt64
  /-- Successful grant count at the idle observation. -/
  generation : Nat
  /-- First sample of this uninterrupted idle interval. -/
  start : Nat
  /-- Last monotonic sample in this interval. -/
  last : Nat
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- The outcome of one successful reconciliation. -/
public inductive Action where
  /-- The desired worker has yet to confirm readiness. -/
  | warming
  /-- A fresh readiness check allowed the controller to reopen launches. -/
  | activated
  /-- Demand is covered by an open gate and a ready replica. -/
  | running
  /-- Accumulating idle evidence for a provisioned worker. -/
  | waiting
  /-- A concurrent grant prevented contraction. -/
  | raced
  /-- The provider accepted a conditional request for zero replicas. -/
  | scaledDown
  /-- A closed and unneeded worker is already at zero desired replicas. -/
  | cold
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- Ignore prior samples for other workers or histories of grants. A clock
regression or an inconsistent interval likewise starts a new interval. -/
private def sample (worker : Worker) (demand : Demand) (now : Nat)
    (since : Option Idle) : Idle :=
  match since with
  | some old =>
    if old.claimant = worker.claimant ∧ old.generation = demand.generation ∧
        old.start ≤ old.last ∧ old.last ≤ now then
      { old with last := now }
    else ⟨worker.claimant, demand.generation, now, now⟩
  | none => ⟨worker.claimant, demand.generation, now, now⟩

private abbrev Result := Option Idle × Action

private def activate (ledger : Ledger) (provider : Provider) (key : UInt64)
    (view : View) : IO Result := do
  -- Fence even a timed-out contraction whose effect has not been observed.
  provider.set key view.version true
  let fresh ← provider.observe key
  let some executor := fresh.serving | return (none, .warming)
  if fresh.desired && fresh.version != view.version then
    ledger.reopen key executor
    return (none, .activated)
  return (none, .warming)

private def contract (ledger : Ledger) (provider : Provider) (key : UInt64)
    (generation : Nat) (view : View) : IO Result := do
  unless ← ledger.closeIdle key generation do return (none, .raced)
  -- A failure here leaves launches closed. Later activation must fence.
  provider.set key view.version false
  return (none, .scaledDown)

/-- Reconcile a stable worker using one monotonic clock domain. Observe time
after the demand read so a newly released grant cannot backdate the grace
period. Return the only idle sample to carry forward. The caller must reset
it on errors, process restart, or a change of authority. -/
public def reconcile (ledger : Ledger) (provider : Provider) (graceMs : Nat)
    (clock : IO Nat) (worker : Worker) (since : Option Idle) :
    IO (Option Idle × Action) := do
  let demand ← ledger.observe worker.claimant
  let now ← clock
  let view ← provider.observe worker.claimant
  if worker.baseline || demand.charged then
    if demand.openForLaunch && view.desired &&
        (!view.ready || demand.admitted == view.serving) then
      return (none, if view.ready then .running else .warming)
    activate ledger provider worker.claimant view
  else if !view.desired && !demand.openForLaunch then
    return (none, .cold)
  else
    let idle := sample worker demand now since
    if idle.start + graceMs ≤ now then
      contract ledger provider worker.claimant demand.generation view
    else
      return (some idle, .waiting)

end Hydra.Controller.WarmPool
