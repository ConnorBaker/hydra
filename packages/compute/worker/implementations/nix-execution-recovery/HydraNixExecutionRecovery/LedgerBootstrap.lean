module

public import HydraCompletionSQLite.History
public import HydraCompletionSQLite.Reserved
public import HydraCompletionSQLite.ResourceReserved
public import HydraNixExecution.ActivityCache
public import HydraNixExecution.ExecutionAuthority
public import HydraNixExecution.LaunchScope.Preparation
public import HydraNixExecution.NixExecutionBoundary.Core
public import HydraNixExecutionRecovery.Boundary
public import HydraWorker.ExecutionAuthority.Core
public import HydraWorkerRecoveryPostgres.Evidence
public import HydraWorkerRecoveryPostgres.RouteConfig
public import HydraWorkerRecoverySQLite.Recovery
public import HydraWorkerRecoverySQLite.ReservationScope

/-! Bootstrap helpers for worker tool paths, SQLite/PostgreSQL recovery
ledgers, launch-authority observations, and managed Nix worker assembly. -/

@[expose] public section

namespace Hydra.Agent.NixExecutionBoundary.LedgerBootstrap

open Hydra Hydra.Completion Hydra.Agent.ExecutionAuthority
open Hydra.Agent.LaunchScope.Preparation

def absoluteTool (configured : Option String) (environment : String) : IO System.FilePath := do
  let some path ← (match configured with | some path => pure (some path) | none => IO.getEnv environment)
    | throw (IO.userError s!"supply the configured tool path or set {environment}")
  let file := System.FilePath.mk path
  unless file.isAbsolute do throw (IO.userError s!"expected an absolute path for {environment}")
  return file

def nixTools (nix nixStore : Option String := none) (managed := true) :
    IO (System.FilePath × System.FilePath) := do
  let suffix := if managed then "LOCAL_NIX" else "NIX"
  return (← absoluteTool nix s!"HYDRA_WORKER_{suffix}", ← absoluteTool nixStore s!"HYDRA_WORKER_{suffix}_STORE")

-- A service manager starts the executor in a fresh environment. The
-- packaged entry point establishes the same pinned tools there.
def detachedWorker : IO System.FilePath := do
  let some executable ← IO.getEnv "HYDRA_WORKER_EXECUTOR" | IO.appPath
  absoluteTool (some executable) "HYDRA_WORKER_EXECUTOR"

structure LedgerOptions where
  backend : Option String := none
  executable : Option String := none
  database : Option String := none
  pool : String
  slots : Option Nat := none
  resourceLimits : Option (Array ResourceReservation.Limit) := none
  claimant : Option UInt64 := none
  trustDirectSuccess : Option Bool := none
  terminalJoinedFailure : Option Bool := none
  durableLaunches : Option Bool := none
  evidencedResults : Option Bool := none
  postgres : Option Agent.RecoveryPostgres.Target := none
  postgresRoute : Option Agent.RecoveryPostgres.Routing.Config := none

structure RouteReader where
  claimant : UInt64
  read : IO (String × Option String)

abbrev Launches :=
  Agent.Recovery.Journal UInt64 UInt64 String × Agent.NixExecutionBoundary.LaunchLedger

def sqliteConfig (config : LedgerOptions)
    (missingDb : String := "configure a named worker database") :
    IO (System.FilePath × System.FilePath) := do
  let sqlite ← absoluteTool config.executable "HYDRA_WORKER_SQLITE"
  let some path := config.database | throw (IO.userError missingDb)
  let database := System.FilePath.mk path
  unless database.isAbsolute do throw (IO.userError "expected an absolute ledger database path")
  return (sqlite, database)

def namedSqliteConfig (ledger : LedgerOptions) :
    IO (Array ResourceReservation.Limit × UInt64 × System.FilePath × System.FilePath) := do
  unless ledger.backend == some "named-sqlite" && ledger.durableLaunches == some true &&
      ledger.slots.isNone && ledger.postgres.isNone && ledger.postgresRoute.isNone do
    throw (IO.userError "named-sqlite requires durable launches without scalar slots or PostgreSQL")
  let some limits := ledger.resourceLimits | throw (IO.userError "configure named resourceLimits")
  let some claimant := ledger.claimant | throw (IO.userError "configure the named worker claimant")
  let (sqlite, database) ← sqliteConfig ledger
  return (limits, claimant, sqlite, database)

def requireSlots (config : LedgerOptions) : IO UInt64 := do
  let slots := config.slots.getD 0
  unless 0 < slots && slots < UInt64.size do
    throw (IO.userError "worker ledger slots must be a positive uint64")
  return slots.toUInt64

def checkPinnedSQLite (sqlite database : System.FilePath) (family : Agent.ReservationScope.Family)
    (history scope err : String) : IO (IO (String × Option String)) := do
  let domain := match family with
    | .evidenced => "hydra_reserved_evidenced" | .named => "hydra_resource_reserved" | .scalar => "hydra_reserved"
  let lineage := SQLiteHistory.atIdentity domain history sqlite database
  let inspect := Agent.ReservationScope.observePinnedSQLite sqlite database family lineage
  unless (← inspect) == (history, some scope) do throw (IO.userError err)
  return inspect

def sqliteAuthority (executable database : System.FilePath)
    (family : Agent.ReservationScope.Family) (lineage? : Option LedgerLineage)
    (claimant : UInt64 := 0) (durableLaunches := true) :
    IO (LedgerLineage × RouteReader) := do
  let some lineage := lineage? | throw (IO.userError "missing SQLite worker ledger identity")
  Agent.ReservationScope.prepareSQLite executable database family lineage
  return (lineage, {
    claimant
    read := do
      let observed ← Agent.ReservationScope.observeSQLite executable database family
      if let .scalar := family then
        if observed.2.isSome && !durableLaunches then
          throw (IO.userError "a scoped worker requires durable launch tracking")
      return observed
  })

def openLedger (config : LedgerOptions) (managed : Bool)
    (openReservedPostgres : System.FilePath → String → UInt64 → IO ReservedStore) :
    IO (ReservedStore × Option Launches × Option RouteReader) := do
  if config.backend == some "named-sqlite" then
    let (limits, claimant, executable, database) ← namedSqliteConfig config
    let store ← ResourceReservedSQLite.openStore executable database config.pool limits
    let (lineage, authority) ← sqliteAuthority executable database .named store.authority.lineage claimant
    let journal ← Agent.Recovery.openNamedSQLite executable database (some lineage)
    return (store.authority, some (journal, .sqliteNamed executable database), some authority)
  let slots ← requireSlots config
  let durableLaunches := config.durableLaunches.getD false
  unless config.postgresRoute.isNone || (config.backend == some "postgres" && config.postgres.isNone &&
      durableLaunches && managed) do
    throw (IO.userError "ledger.postgresRoute requires durable managed PostgreSQL without ledger.postgres")
  match config.backend.getD "sqlite" with
  | "sqlite" =>
    if config.postgres.isSome then
      throw (IO.userError "ledger.postgres requires ledger.backend postgres")
    let (executable, database) ← sqliteConfig config "SQLite requires a ledger database path"
    let store ← ReservedSQLite.openStore executable database config.pool slots
    let (lineage, authority) ← sqliteAuthority executable database .scalar store.lineage 0 durableLaunches
    if durableLaunches then
      let journal ← Agent.Recovery.openSQLite executable database (some lineage)
      return (store, some (journal, .sqlite executable database), some authority)
    if ← Agent.Recovery.isEnabledSQLite executable database (some lineage) then
      throw (IO.userError "the ledger requires durable worker launch tracking")
    return (store, none, some authority)
  | "postgres" =>
    if config.database.isSome then throw (IO.userError "ledger.database requires a SQLite worker ledger")
    let executable ← absoluteTool config.executable "HYDRA_WORKER_PSQL"
    if durableLaunches then
      unless managed do throw (IO.userError "a durable PostgreSQL worker requires managed Nix execution")
      if let some route := config.postgresRoute then
        let target ← route.resolve executable "HYDRA_WORKER_SQLITE"
        let (store, journal) ← Agent.RecoveryPostgres.Routing.openPool target config.pool slots
        return (store, some (journal, .postgresRoutedAuthority target config.pool slots), none)
      let some target := config.postgres
        | throw (IO.userError "a durable PostgreSQL worker requires ledger.postgres or ledger.postgresRoute")
      let service := target.connection executable
      let (store, journal) ← Agent.RecoveryPostgres.openService service config.pool slots
      return (store, some (journal, .postgres service config.pool slots), none)
    if config.postgres.isSome then throw (IO.userError "ledger.postgres requires durable managed PostgreSQL launches")
    return (← openReservedPostgres executable config.pool slots, none, none)
  | _ => throw (IO.userError "worker ledger backend must be sqlite or postgres")

def openEvidenceLedger (config : LedgerOptions) (managed : Bool) :
    IO (ReservedStore (Decision := Evidenced.Decision ByteArray) × Launches × RouteReader) := do
  unless config.durableLaunches == some true do throw (IO.userError "evidenced native results require durable launches")
  let slots ← requireSlots config
  if config.backend == some "postgres" then
    unless managed && config.database.isNone do
      throw (IO.userError "evidenced PostgreSQL requires managedNix and no ledger.database")
    let executable ← absoluteTool config.executable "HYDRA_WORKER_PSQL"
    let (pool, launches) ← match config.postgres, config.postgresRoute with
      | some target, none =>
        let service := target.connection executable
        let (pool, _) ← Agent.RecoveryPostgres.openEvidenceService service config.pool slots
        pure (pool, Agent.NixExecutionBoundary.LaunchLedger.postgresEvidence service config.pool slots)
      | none, some route =>
        let target ← route.resolve executable "HYDRA_WORKER_SQLITE"
        let (pool, _) ← Agent.RecoveryPostgres.Routing.openEvidencePool target config.pool slots
        pure (pool, Agent.NixExecutionBoundary.LaunchLedger.postgresEvidenceRouted target config.pool slots)
      | _, _ => throw (IO.userError "evidenced PostgreSQL requires exactly one of ledger.postgres and ledger.postgresRoute")
    let ledger := pool.pool.store
    let some lineage := ledger.lineage | throw (IO.userError "missing PostgreSQL worker ledger identity")
    -- The gateway activates this history independently. Never treat a missing
    -- activation as a legacy unscoped route, even after the listener starts.
    return (ledger, (pool.journal, launches), {
      claimant := 0
      read := do
        let activation ← pool.readActivation
        unless Agent.ReservationScope.valid activation do throw (IO.userError "invalid PostgreSQL worker activation")
        return (lineage.identity, some activation) })
  unless config.backend.getD "sqlite" == "sqlite" &&
      config.postgres.isNone && config.postgresRoute.isNone do
    throw (IO.userError "evidenced native results require SQLite or managed PostgreSQL")
  let (executable, database) ← sqliteConfig config "SQLite requires a ledger database path"
  let ledger ← ReservedSQLite.openEvidenceStore executable database config.pool slots
  let (lineage, authority) ← sqliteAuthority executable database .evidenced ledger.lineage
  let journal ← Agent.Recovery.openEvidenceSQLite executable database (some lineage)
  return (ledger, (journal, .sqliteEvidence executable database), authority)

structure ManagedOptions where
  directory : System.FilePath
  systemdRun : Option String := none
  retentionDirectory : Option System.FilePath := none

def openManagedExecution (managed : ManagedOptions)
    (nix : System.FilePath) (ledger : Agent.NixExecutionBoundary.LaunchLedger)
    (resolve : String → IO NixSelection) (retain : Bool := managed.retentionDirectory.isSome) :
    IO (ManagedExecution UInt64 UInt64 String Store.Realization.Bundle) := do
  Agent.NixExecutionBoundary.openExecution
    ⟨managed.directory, nix, ← absoluteTool managed.systemdRun "HYDRA_WORKER_SYSTEMD_RUN",
      ← detachedWorker, ledger⟩ resolve retain

def configuredWorker
    (ledger : ReservedStore UInt64 UInt64 String Decision Read) (launches : Option Launches)
    (managedNix : Option ManagedOptions) (nix : System.FilePath) (resolve : String → IO NixSelection)
    (scopes : Std.HashMap String ProvisionedScope)
    (work : String → Except String String) (trustDirectSuccess : Bool)
    (cache : Option Agent.ActivityCache.Cache := none)
    (retain : Option (NixRecorder UInt64 UInt64 String) := none) :
    IO (Worker UInt64 UInt64 String Store.Realization.Bundle Decision) := do
  let worker ← match managedNix with
    | none => openNix ledger nix resolve (fun _ => pure false) (launches.map Prod.fst) trustDirectSuccess
                    (cache.map (·.record)) retain
    | some managed => do
      let some (journal, claimReader) := launches
        | throw (IO.userError "managed Nix launch journal missing")
      let authority ← openManagedExecution managed nix claimReader resolve
      openManagedWorker ledger journal authority
  checkLaunches worker nix scopes work

end Hydra.Agent.NixExecutionBoundary.LedgerBootstrap
