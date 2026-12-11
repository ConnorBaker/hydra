import Hydra.Agent.Grpc
import Hydra.Agent.ReservationScope
import Hydra.Agent.LaunchScope
import Hydra.Agent.NixExecutionBoundary
import Hydra.Agent.RecoveryPostgres.RouteConfig
import Hydra.Completion.ReservedPostgres
import Hydra.Completion.ReservedSQLite
import Grpc.Health
import Std.Data.HashMap

open Lean Hydra
open Hydra.Agent.ExecutionAuthority Hydra.Completion

private structure LedgerConfig where
  backend : Option String := none
  executable : Option String := none
  database : Option String := none
  pool : String
  slots : Nat
  durableLaunches : Option Bool := none
  evidencedResults : Option Bool := none
  postgres : Option Agent.RecoveryPostgres.Target := none
  postgresRoute : Option Agent.RecoveryPostgres.Routing.Config := none
  deriving FromJson

private structure Profile where
  key : String
  originStore : String
  targetStore : String
  storeDir : Option String := none
  derivationPath : String
  outputName : String
  outputPath : Option String := none
  deriving FromJson

private structure ScopeConfig where
  key : String
  originStore : String
  targetStore : String
  storeDir : Option String := none
  systems : Array String
  deriving FromJson

private structure ManagedNixConfig where
  directory : System.FilePath
  systemdRun : Option String := none
  deriving FromJson

private structure Config where
  nix : Option String := none
  nixStore : Option String := none
  ledger : LedgerConfig
  profiles : Option (Array Profile) := none
  launchScopes : Option (Array ScopeConfig) := none
  managedNix : Option ManagedNixConfig := none
  deriving FromJson

private def usage := "usage: hydra-worker CONFIG [HOST:PORT] (default 127.0.0.1:50070)\n" ++
  "       hydra-worker --init-managed-nix DIRECTORY"

private def absoluteTool (configured : Option String) (environment : String) : IO System.FilePath := do
  let some path ← (match configured with | some path => pure (some path) | none => IO.getEnv environment)
    | throw (IO.userError s!"supply the configured tool path or set {environment}")
  let file := System.FilePath.mk path
  unless file.isAbsolute do throw (IO.userError s!"expected an absolute path for {environment}")
  return file

private def listenAddress (bind : String) : IO (String × UInt16) := do
  let [host, portText] := bind.splitOn ":" | throw (IO.userError "expected IPv4 HOST:PORT")
  let some _ := Std.Net.IPv4Addr.ofString host | throw (IO.userError "expected an IPv4 bind address")
  let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
  unless 0 < port && port < UInt16.size do
    throw (IO.userError "expected a port in 1 through 65535")
  return (host, port.toUInt16)

private abbrev Launches :=
  Agent.Recovery.Journal UInt64 UInt64 String × Agent.NixExecutionBoundary.LaunchLedger

private def openLedger (config : LedgerConfig) (managed : Bool) :
    IO (ReservedStore × Option Launches × Option Agent.Grpc.RouteAuthority) := do
  unless 0 < config.slots && config.slots < UInt64.size do
    throw (IO.userError "worker ledger slots must be a positive uint64")
  let slots := config.slots.toUInt64
  let durableLaunches := config.durableLaunches.getD false
  unless config.postgresRoute.isNone || (config.backend == some "postgres" && config.postgres.isNone &&
      durableLaunches && managed) do
    throw (IO.userError "ledger.postgresRoute requires durable managed PostgreSQL without ledger.postgres")
  match config.backend.getD "sqlite" with
  | "sqlite" =>
    let executable ← absoluteTool config.executable "HYDRA_WORKER_SQLITE"
    let some path := config.database | throw (IO.userError "SQLite requires a ledger database path")
    let database := System.FilePath.mk path
    unless database.isAbsolute do throw (IO.userError "expected an absolute ledger database path")
    let store ← ReservedSQLite.openStore executable database config.pool slots
    let readScope ← Agent.ReservationScope.openSQLite executable database
    let authority : Agent.Grpc.RouteAuthority := {
      claimant := 0
      read := do
        let retained ← readScope
        if retained.isSome && !durableLaunches then
          throw (IO.userError "a scoped worker requires durable launch tracking")
        return retained }
    if durableLaunches then
      let journal ← Agent.Recovery.openSQLite executable database
      return (store, some (journal, .sqlite executable database), some authority)
    if ← Agent.Recovery.isEnabledSQLite executable database then
      throw (IO.userError "the ledger requires durable worker launch tracking")
    return (store, none, some authority)
  | "postgres" =>
    let executable ← absoluteTool config.executable "HYDRA_WORKER_PSQL"
    if durableLaunches then
      unless managed do
        throw (IO.userError "a durable PostgreSQL worker requires managed Nix execution")
      if let some route := config.postgresRoute then
        let target ← route.resolve executable "HYDRA_WORKER_SQLITE"
        let (store, journal) ← Agent.RecoveryPostgres.Routing.openPool target config.pool slots
        return (store, some (journal, .postgresRoutedAuthority target config.pool slots), none)
      let some target := config.postgres
        | throw (IO.userError "a durable PostgreSQL worker requires ledger.postgres or ledger.postgresRoute")
      let service := target.connection executable
      let (store, journal) ← Agent.RecoveryPostgres.openService service config.pool slots
      return (store, some (journal, .postgres service config.pool slots), none)
    if config.postgres.isSome then
      throw (IO.userError "ledger.postgres requires durable managed PostgreSQL launches")
    return (← ReservedPostgres.openStore executable config.pool slots, none, none)
  | _ => throw (IO.userError "worker ledger backend must be sqlite or postgres")

private def openEvidenceLedger (config : LedgerConfig) :
    IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray × Launches × Agent.Grpc.RouteAuthority) := do
  unless config.backend.getD "sqlite" == "sqlite" && config.durableLaunches == some true &&
      config.postgres.isNone && config.postgresRoute.isNone do
    throw (IO.userError "evidenced native results require a durable SQLite worker ledger")
  unless 0 < config.slots && config.slots < UInt64.size do
    throw (IO.userError "worker ledger slots must be a positive uint64")
  let executable ← absoluteTool config.executable "HYDRA_WORKER_SQLITE"
  let some path := config.database | throw (IO.userError "SQLite requires a ledger database path")
  let database := System.FilePath.mk path
  unless database.isAbsolute do throw (IO.userError "expected an absolute ledger database path")
  let ledger ← ReservedSQLite.openEvidenceStore executable database config.pool config.slots.toUInt64
  let journal ← Agent.Recovery.openEvidenceSQLite executable database
  let readScope ← Agent.ReservationScope.openEvidencedSQLite executable database
  let authority : Agent.Grpc.RouteAuthority := {
    claimant := 0
    read := do
      let some identity ← readScope | throw (IO.userError "evidenced native route is not activated")
      return some identity
  }
  return (ledger, (journal, .sqliteEvidence executable database), authority)

private def supportedStore (store : String) : Bool :=
  !store.trimAscii.isEmpty && !store.startsWith "-" &&
    !store.startsWith "ssh://" && !store.startsWith "ssh-ng://"

private def selections (profiles : Array Profile) (nixStore : System.FilePath) :
    IO (Std.HashMap String NixSelection) := do
  let mut result : Std.HashMap String NixSelection := {}
  for profile in profiles do
    unless Agent.Grpc.validProfile profile.key && !result.contains profile.key do
      throw (IO.userError s!"invalid or duplicate worker profile {repr profile.key}")
    unless supportedStore profile.originStore && supportedStore profile.targetStore do
      throw (IO.userError "worker profiles require non-SSH Nix store selectors")
    let directory := System.FilePath.mk (profile.storeDir.getD "/nix/store")
    let some basename := (System.FilePath.mk profile.derivationPath).fileName
      | throw (IO.userError "worker profile requires an absolute derivation path")
    unless directory.isAbsolute && (directory / basename).toString == profile.derivationPath &&
        basename.endsWith ".drv" && !profile.derivationPath.contains '^' &&
        !profile.derivationPath.contains '#' do
      throw (IO.userError "worker profile derivation must be in the configured store directory")
    unless !profile.outputName.isEmpty && !profile.outputName.contains ',' &&
        !profile.outputName.contains '^' && !profile.outputName.contains '#' && profile.outputName != "*" do
      throw (IO.userError "worker profile must select one named output")
    let job : Evaluator.Iets.Job := ⟨profile.derivationPath, #[(profile.outputName, profile.outputPath)]⟩
    result := result.insert profile.key
      ⟨⟨nixStore, profile.originStore⟩, ⟨nixStore, profile.targetStore⟩,
        directory, job, profile.outputName⟩
  return result

private def launchScopes (configured : Array ScopeConfig) (nixStore : System.FilePath)
    (profiles : Std.HashMap String NixSelection) : IO (Std.HashMap String Agent.LaunchScope.Scope) := do
  let mut scopes : Std.HashMap String Agent.LaunchScope.Scope := {}
  for policy in configured do
    unless Agent.Grpc.validProfile policy.key && !profiles.contains policy.key &&
        !scopes.contains policy.key do
      throw (IO.userError s!"invalid or duplicate worker launch scope {repr policy.key}")
    let directory := System.FilePath.mk (policy.storeDir.getD "/nix/store")
    unless supportedStore policy.originStore && supportedStore policy.targetStore && directory.isAbsolute &&
        !policy.systems.isEmpty && policy.systems.all (fun system => !system.trimAscii.isEmpty) do
      throw (IO.userError s!"invalid route or eligible systems for worker launch scope {repr policy.key}")
    scopes := scopes.insert policy.key ⟨policy.key, ⟨nixStore, policy.originStore⟩,
      ⟨nixStore, policy.targetStore⟩, directory, policy.systems⟩
  return scopes

private def scopeFor (scopes : Std.HashMap String Agent.LaunchScope.Scope) (descriptor : String) :
    Option Agent.LaunchScope.Scope :=
  if scopes.isEmpty then none else do
    let .exact expected ← (Agent.LaunchDescriptor.decode descriptor).toOption | none
    scopes[expected.profile]?

private def reconcileManaged
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision) : IO Unit := do
  let mut after := none
  while !(← IO.checkCanceled) do
    try
      let (next, outcomes) ← worker.reconcileManagedPage after 32
      after := next
      for (handle, result) in outcomes do
        if let .error error := result then
          IO.eprintln s!"managed reconciliation for {handle.key.request}/{handle.key.generation}: {error}"
    catch error =>
      IO.eprintln s!"managed reconciliation: {error}"
    IO.sleep 1500

private def configuredWorker
    (ledger : ReservedStore UInt64 UInt64 String Decision Read) (launches : Option Launches)
    (managedNix : Option ManagedNixConfig) (nix : System.FilePath) (resolve : String → IO NixSelection)
    (scopes : Std.HashMap String Agent.LaunchScope.Scope) :
    IO (Worker UInt64 UInt64 String Store.Realization.Bundle Decision) := do
  let worker ← match managedNix with
    | none => openNix ledger nix resolve (fun _ => pure false) (launches.map Prod.fst)
    | some managed => do
      let some (journal, claimReader) := launches
        | throw (IO.userError "managed Nix launch journal missing")
      let authority ← Agent.NixExecutionBoundary.openExecution
        ⟨managed.directory, nix, ← absoluteTool managed.systemdRun "HYDRA_WORKER_SYSTEMD_RUN",
          ← IO.appPath, claimReader⟩ resolve
      openManagedWorker ledger journal authority
  if scopes.isEmpty then return worker
  return worker.withLaunchCheck fun handle => do
    let descriptor := handle.dispatch.descriptor
    let some scope := scopeFor scopes descriptor | return true
    let ⟨_, launch⟩ ← IO.ofExcept (Agent.LaunchScope.resolve scope descriptor)
    discard <| launch.prepare nix
    return true

private def serveWorker (host : String) (port : UInt16) (managed : Bool)
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision)
    (server : _root_.Grpc.Server) : IO Unit := do
  if managed then
    let reconciliation ← IO.asTask (reconcileManaged worker) (prio := .dedicated)
    try
      _root_.Grpc.Server.serveH2c server { host, port }
    finally
      IO.cancel reconciliation
  else
    _root_.Grpc.Server.serveH2c server { host, port }

private def serve (file bind : String) : IO Unit := do
  let (host, port) ← listenAddress bind
  let config : Config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind fromJson?)
  let nix ← absoluteTool config.nix
    (if config.managedNix.isSome then "HYDRA_WORKER_LOCAL_NIX" else "HYDRA_WORKER_NIX")
  let nixStore ← absoluteTool config.nixStore
    (if config.managedNix.isSome then "HYDRA_WORKER_LOCAL_NIX_STORE" else "HYDRA_WORKER_NIX_STORE")
  let profiles ← selections (config.profiles.getD #[]) nixStore
  let scopes ← launchScopes (config.launchScopes.getD #[]) nixStore profiles
  unless scopes.isEmpty || config.ledger.durableLaunches == some true do
    throw (IO.userError "dynamic Nix launch scopes require a durable worker ledger")
  if config.managedNix.isSome then
    unless config.ledger.durableLaunches == some true do
      throw (IO.userError "managed Nix execution requires a durable worker ledger")
    for (_, selection) in profiles do
      unless Agent.NixExecutionBoundary.supports selection do
        throw (IO.userError "managed Nix profiles require a prepared local store")
    for (_, scope) in scopes do
      unless scope.origin.store == "local" && scope.target.store == "local" &&
          scope.storeDir == ("/nix/store" : System.FilePath) do
        throw (IO.userError "managed Nix launch scopes require a prepared local store")
  let selection := fun descriptor =>
    if let some scope := scopeFor scopes descriptor then
      (Agent.LaunchScope.resolve scope descriptor).toOption.map fun resolved => resolved.2.selection
    else
      Agent.LaunchDescriptor.resolve (fun profile => profiles[profile]?) descriptor
  let resolve := fun descriptor => do
    let some selected := selection descriptor
      | throw (IO.userError "worker profile or expected selection did not match")
    return selected
  let base := _root_.Grpc.Health.register _root_.Grpc.Server.empty
  let accepts := fun descriptor => (selection descriptor).isSome
  if config.ledger.evidencedResults == some true then
    unless profiles.isEmpty && !scopes.isEmpty do
      throw (IO.userError "evidenced native results require launch scopes without fixed profiles")
    let (ledger, launches, authority) ← openEvidenceLedger config.ledger
    let worker ← configuredWorker ledger (some launches) config.managedNix nix resolve scopes
    let server := Agent.Grpc.registerEvidenced base worker ledger.read nix accepts (some authority)
    serveWorker host port config.managedNix.isSome worker server
  else
    let (ledger, launches, authority) ← openLedger config.ledger config.managedNix.isSome
    let worker ← configuredWorker ledger launches config.managedNix nix resolve scopes
    let server := Agent.Grpc.register base worker accepts authority
    serveWorker host port config.managedNix.isSome worker server

def main : List String → IO UInt32
  | ["--help"] | ["-h"] => IO.println usage *> pure 0
  | ["--init-managed-nix", directory] => do
    discard <| Agent.ExecutionBoundary.Boundary.openNew directory
    return 0
  | ["--execute-managed-nix", request] => do
    match ← Agent.NixExecutionBoundary.execute request with
    | .completed report => IO.print report *> pure 0
    | .retryPendingRoute =>
      IO.eprintln "managed Nix launch route is still pending after the observation budget"
      return Agent.NixExecutionBoundary.retryRouteExitStatus
  | ["--run-managed-nix-build", nix, unit, installable] => do
    IO.print (← Agent.NixExecutionBoundary.runBuildCommand nix unit installable)
    return 0
  | [file] => serve file "127.0.0.1:50070" *> pure 0
  | [file, bind] => serve file bind *> pure 0
  | _ => throw (IO.userError usage)
