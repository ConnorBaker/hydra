module

public import HydraCompletionPostgres.ResourceReserved
public import HydraCompletionPostgres.Evidence
import all HydraCompletionPostgres.Store
import all HydraCompletionPostgres.Reserved
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionPostgres.Launch
import all HydraCompletionPostgres.Evidence

/-! A managed named pool on one protected PostgreSQL writer. All ports
use the same guarded transaction. A public status observation or a retained
permission never grants a fresh launch. -/

namespace Hydra.Completion.ResourceReservedPostgres.Launch

open Hydra.Agent.RecoveryPostgres
open ResourceReservation (Limit Load)

private structure Adapter where
  limits : Array Limit
  lineage : LedgerLineage
  execute : Postgres.Transaction

private opaque representation : Σ carrier : Type, Adapter ≃ carrier := ⟨Adapter, Equiv.refl _⟩

/-- One history for named charges, exact success references and managed permissions. -/
public def Pool := representation.1

private def Pool.adapter (pool : Pool) : Adapter := representation.2.symm pool

/-- Open a new or previously managed pool. Use a protected READ COMMITTED
transaction on one retained writer, with replies after durable commit.
Authenticate callers and validate the evidence of completion and drain. -/
public def openWith (transaction : Postgres.Transaction) (pool : String) (limits : Array Limit) :
    IO Pool := do
  let (limits, lineage, execute) ← provision transaction pool limits (some (schema .named))
  return representation.2 ⟨limits, lineage, execute⟩

/-- Attach an already-pinned transaction adapter without re-provisioning. -/
public def attachWith (limits : Array Limit) (lineage : LedgerLineage)
    (execute : Postgres.Transaction) : Pool :=
  representation.2 ⟨limits, lineage, execute⟩

/-- Completion status and exact result reference survive retirement and settlement. -/
public def Pool.store (pool : Pool) : ReservedEvidenceStore UInt64 UInt64 String ByteArray :=
  let execute := pool.adapter.execute
  {
    lineage := some pool.adapter.lineage
    reserve := Postgres.reserveRecoverable scope execute
    grant := grant execute pool.adapter.limits
    lookupGrantReceipt := ReservedPostgres.lookupGrantReceipt table execute
    dispatch := ReservedPostgres.dispatch scope execute
    discover := ReservedPostgres.discover scope execute
    authority := ReservedPostgres.authority table execute
    resolve := Postgres.Evidence.resolve table execute
    read := Postgres.Evidence.read table execute
    release := release execute
    held := ReservedPostgres.held table execute
  }

/-- One launch permission per exact dispatch. Acquisition requires a
managed execution occurrence. Unmanaged claims are always refused. -/
public def Pool.journal (pool : Pool) : Hydra.Agent.Recovery.Journal UInt64 UInt64 String :=
  launchJournal .named pool.adapter.execute (some pool.adapter.lineage)

/-- Every resource total on the same history as the journal. -/
public def Pool.capacity (pool : Pool) : IO (Array Load) :=
  ResourceReservedPostgres.capacity pool.adapter.execute pool.adapter.limits

/-- Check the exact held assignment and its complete retained charge vector. -/
public def Pool.winnerWhileHeld (pool : Pool) (key : Key) (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) :=
  ResourceReservedPostgres.winnerWhileHeld pool.adapter.execute pool.adapter.limits key dispatch

/-- Observe a consumed permission for the still-held pending winner.
The execution boundary must independently arbitrate entry against drain. -/
public def Pool.readLaunchable (pool : Pool) (key : Key) (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) :
    IO (Option Hydra.Agent.Recovery.ManagedPermission) :=
  readLaunchableIn .named pool.adapter.execute key dispatch "true"

end Hydra.Completion.ResourceReservedPostgres.Launch
