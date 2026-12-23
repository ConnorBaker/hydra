module

public import HydraWorkerRecoveryPostgres.Routing

/-!
# Existing SQLite routing descriptors

Keep the local descriptor readable by already prepared detached executors.
The configured routing adapter interprets the descriptor for each operation.
-/

namespace Hydra.Agent.RecoveryPostgres.SQLiteRoute

open Lean (FromJson ToJson)
open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Agent.Recovery (ManagedPermission)

/-- One trusted libpq service named by the routing authority. -/
public abbrev Writer := Routing.Writer

/-- A local, already provisioned route and the services it can select. This
descriptor contains paths and service names so it can cross detachment. -/
public structure Target where
  /-- Absolute path to the pinned SQLite client. -/
  sqlite : System.FilePath
  /-- Absolute path to the independently retained route ledger. -/
  database : System.FilePath
  /-- The shared authority scope checked by the PostgreSQL gate. -/
  scope : String
  /-- The deployment's mapping from writer identities to libpq services. -/
  writers : Array Writer
  deriving FromJson, ToJson

/-- Interpret the earlier local descriptor through the current provider port. -/
public def Target.routing (target : Target) : Routing.Target :=
  ⟨.sqlite target.sqlite target.database, target.scope, target.writers⟩

/-- Validate the local routing reference and all writer bindings before use. -/
public def Target.validate (target : Target) : IO Unit := target.routing.validate

/-- Re-read the active route for each application transaction, including
observations. A missing route or unmatched service leaves the result unknown. -/
public def Target.transaction (target : Target) : Hydra.Sql.Postgres.Transaction :=
  target.routing.transaction

/-- Open a managed pool and its launch journal behind the same routed
transaction authority. -/
public def openPool (target : Target) (pool : String) (slots : UInt64) :
    IO (ReservedStore × Recovery.Journal UInt64 UInt64 String) :=
  Routing.openPool target.routing pool slots

/-- Observe one exact detached launch claim without initializing the pool
or the SQLite route ledger. -/
public def readClaim (target : Target) (pool : String) (slots : UInt64) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) : IO (Option ManagedPermission) :=
  Routing.readClaim target.routing pool slots key dispatch

/-- Distinguish a retained pending route from any result on a published route.
A missing or invalid local routing observation fails the operation. -/
public abbrev LaunchObservation := Routing.LaunchObservation

/-- Read launch eligibility from the routed writer, or identify a durable
pending route without making any PostgreSQL call. The gate checks the
selected incarnation in the same transaction as the exact grant check. -/
public def observeLaunch (target : Target) (pool : String) (slots : UInt64) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) : IO LaunchObservation :=
  Routing.observeLaunch target.routing pool slots key dispatch

end Hydra.Agent.RecoveryPostgres.SQLiteRoute
