import Hydra.Agent.Recovery
import Hydra.Transport.Grpc
import Hydra.Agent.WorkerInstance
import Hydra.Agent.NamedAuthority.Nix
import Hydra.Agent.NamedAuthority.Grpc
import Hydra.Agent.Grpc
import Hydra.Agent.Grpc.Footprint
import Hydra.Store.DerivationFootprint
import Hydra.Agent.LaunchDescriptor.NamedCapacity
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.SQLiteHistory
import Hydra.Controller.NamedRetention
import Hydra.Agent.ReservationScope
import Hydra.Agent.LaunchScope
import Hydra.Agent.NixExecutionBoundary
import Hydra.Agent.RecoveryPostgres.RouteConfig
import Hydra.Completion.ReservedPostgres
import Hydra.Completion.ReservedSQLite
import Hydra.Store.DerivationReplica
import Hydra.Store.NamedReceipt.Handoff
import Grpc.Health
import Std.Data.HashMap

open Lean Hydra
open Hydra.Agent.ExecutionAuthority Hydra.Completion

private structure LedgerConfig where
  backend : Option String := none
  executable : Option String := none
  database : Option String := none
  pool : String
  slots : Option Nat := none
  resourceLimits : Option (Array ResourceReservation.Limit) := none
  claimant : Option UInt64 := none
  trustDirectSuccess : Option Bool := none
  /-- Treat a retained joined nonzero build command as terminal for
  this named claimant. Other worker errors leave the decision open. -/
  terminalJoinedFailure : Option Bool := none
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
  /-- Operator-provisioned binary cache for staging the reported derivation
  into a managed local store. Nix controls signature and trust policy. -/
  derivationCache : Option String := none
  deriving FromJson

private structure ManagedNixConfig where
  directory : System.FilePath
  systemdRun : Option String := none
  /-- Keep a provisional Nix root until the named retention command hands
  protection to the durable registry. Preserve this setting across restarts. -/
  retentionDirectory : Option System.FilePath := none

private instance : FromJson ManagedNixConfig where
  fromJson? value := do
    let fields ← value.getObj?
    for (key, _) in fields do
      unless ["directory", "systemdRun", "retentionDirectory"].contains key do
        throw s!"unknown managedNix field {key}"
    let retentionDirectory ← (fields.get? "retentionDirectory").mapM fun raw => do
      let path ← fromJson? (α := System.FilePath) raw
      unless path.isAbsolute && !path.toString.contains '\x00' &&
          !path.toString.contains '\n' && !path.toString.contains '\r' do
        throw "expected an absolute managedNix.retentionDirectory"
      return path
    return {
      directory := ← value.getObjValAs? System.FilePath "directory"
      systemdRun := ← fromJson? (fields.getD "systemdRun" .null)
      retentionDirectory }

private structure Config where
  nix : Option String := none
  nixStore : Option String := none
  profiles : Option (Array Profile) := none
  launchScopes : Option (Array ScopeConfig) := none
  /-- Enable metadata advice for one operator-pinned destination store on
  a trusted named worker listener. Change on replacement or restore. -/
  footprintScope : Option String := none
  managedNix : Option ManagedNixConfig := none
  deriving FromJson

private def usage := "usage: hydra-worker CONFIG [HOST:PORT] (default 127.0.0.1:50070)\n" ++
  "       hydra-worker --serve-named-authority CONFIG HOST:PORT\n" ++
  "       hydra-worker --init-managed-nix DIRECTORY\n" ++
  "       hydra-worker --retain-named CONFIG REGISTRY REQUEST.json [REFERENCE]\n" ++
  "       hydra-worker --receive-named DIRECTORY CACHE RECEIPT.json SOURCE_REFERENCE\n" ++
  "       hydra-worker --observe-received DIRECTORY RECEIPT.json SOURCE_REFERENCE DEST_REFERENCE\n" ++
  "       hydra-worker --recheck-received DIRECTORY RECEIPT.json SOURCE_REFERENCE SAVED.json"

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

private def onlyFields (json : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in ← json.getObj? do
    unless allowed.contains key do throw s!"unexpected field {key}"

private def namedRoute (json : Json) (claimant : UInt64) : Except String Agent.NamedAuthority.Route := do
  let history ← json.getObjValAs? String "history"
  let scope ← json.getObjValAs? String "scope"
  unless Agent.ReservationScope.valid history && Agent.ReservationScope.valid scope do
    throw "expected 64 lowercase hexadecimal digits each for history and scope"
  return ⟨history, scope, claimant⟩

private structure RemoteConfig where
  route : Agent.NamedAuthority.Route
  endpoint : Transport.Grpc.Endpoint
  trustDirectSuccess : Bool
  source : Agent.NamedAuthority.ClaimSource

-- Read the executor identity once at startup. Never normalize it or
-- fall back to an ordinary claim when the instance is missing.
private def claimSource (warm : Bool) (presented : Option String) :
    Except String Agent.NamedAuthority.ClaimSource :=
  match warm, presented with
  | false, none => .ok .direct
  | false, some _ => .error "HYDRA_WORKER_INSTANCE requires namedAuthority.warmPool"
  | true, none => .error "namedAuthority.warmPool requires HYDRA_WORKER_INSTANCE"
  | true, some text => .bound <$> Agent.WorkerInstance.parse text

private def remoteConfig (json : Json) (presented : Option String) : Except String RemoteConfig := do
  onlyFields json ["namedAuthority", "nix", "nixStore", "profiles", "launchScopes", "footprintScope"]
  let raw ← json.getObjVal? "namedAuthority"
  onlyFields raw ["host", "port", "timeoutMs", "history", "scope", "claimant", "trustDirectSuccess", "warmPool"]
  let fields ← raw.getObj?
  let route ← namedRoute raw (← raw.getObjValAs? UInt64 "claimant")
  let host ← raw.getObjValAs? String "host"
  let port ← raw.getObjValAs? Nat "port"
  let timeoutMs ← fromJson? (α := Nat) (fields.getD "timeoutMs" (toJson (10000 : Nat)))
  unless !host.isEmpty && !host.toList.any (fun c => c.toNat ≤ 32 || c.toNat == 127) &&
      0 < port && port < UInt16.size && 0 < timeoutMs do
    throw "expected a named authority host, port in 1 through 65535 and positive timeoutMs"
  let trust ← fromJson? (α := Bool) (fields.getD "trustDirectSuccess" (toJson false))
  let warm ← fromJson? (α := Bool) (fields.getD "warmPool" (toJson false))
  return ⟨route, ⟨host, port.toUInt16, timeoutMs⟩, trust, ← claimSource warm presented⟩

-- Only this process opens the queue's existing ledger. Never provision a
-- fresh route or follow a replaced database on behalf of a remote worker.
private def serveNamedAuthority (file bind : String) : IO Unit := do
  let (host, port) ← listenAddress bind
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept (onlyFields json ["ledger", "history", "scope", "warmPool"])
  let fields ← IO.ofExcept json.getObj?
  let warm ← IO.ofExcept (fromJson? (α := Bool) (fields.getD "warmPool" (toJson false)))
  let raw ← IO.ofExcept (json.getObjVal? "ledger")
  IO.ofExcept (onlyFields raw ["backend", "executable", "database", "pool", "resourceLimits",
    "claimant", "durableLaunches"])
  let ledger : LedgerConfig ← IO.ofExcept (fromJson? raw)
  unless ledger.backend == some "named-sqlite" && ledger.durableLaunches == some true do
    throw (IO.userError "authority requires named-sqlite with durableLaunches")
  let some claimant := ledger.claimant | throw (IO.userError "configure the named worker claimant")
  let some limits := ledger.resourceLimits | throw (IO.userError "configure named resourceLimits")
  let route ← IO.ofExcept (namedRoute json claimant)
  let sqlite ← absoluteTool ledger.executable "HYDRA_WORKER_SQLITE"
  let some path := ledger.database | throw (IO.userError "configure a named worker database")
  let database := System.FilePath.mk path
  unless database.isAbsolute do throw (IO.userError "expected an absolute ledger database path")
  let lineage := SQLiteHistory.atIdentity "hydra_resource_reserved" route.history sqlite database
  let inspect := Agent.ReservationScope.observePinnedSQLite sqlite database .named lineage
  unless (← inspect) == (route.history, some route.scope) do
    throw (IO.userError "named authority history or scope mismatch")
  let store ← ResourceReservedSQLite.openPinnedStore sqlite database ledger.pool limits lineage
  let journal ← Agent.Recovery.openDirectNamedSQLite sqlite database lineage route.scope
    (if warm then some claimant else none)
  Agent.NamedAuthority.Grpc.serve host port
    (Agent.NamedAuthority.serve route inspect store.authority journal)

private abbrev Launches :=
  Agent.Recovery.Journal UInt64 UInt64 String × Agent.NixExecutionBoundary.LaunchLedger

private def openLedger (config : LedgerConfig) (managed : Bool) :
    IO (ReservedStore × Option Launches × Option Agent.Grpc.RouteAuthority) := do
  if config.backend == some "named-sqlite" then
    unless config.slots.isNone && config.durableLaunches == some true &&
        config.postgres.isNone && config.postgresRoute.isNone do
      throw (IO.userError "named-sqlite requires durable launches without scalar slots or PostgreSQL")
    let some limits := config.resourceLimits | throw (IO.userError "configure named resourceLimits")
    let some claimant := config.claimant | throw (IO.userError "configure the named worker claimant")
    let executable ← absoluteTool config.executable "HYDRA_WORKER_SQLITE"
    let some path := config.database | throw (IO.userError "configure a named worker database")
    let database := System.FilePath.mk path
    unless database.isAbsolute do throw (IO.userError "expected an absolute ledger database path")
    let store ← ResourceReservedSQLite.openStore executable database config.pool limits
    let some lineage := store.authority.lineage
      | throw (IO.userError "missing SQLite worker ledger identity")
    let journal ← Agent.Recovery.openNamedSQLite executable database (some lineage)
    Agent.ReservationScope.prepareSQLite executable database .named lineage
    let authority : Agent.Grpc.RouteAuthority := {
      claimant, read := Agent.ReservationScope.observeSQLite executable database .named }
    return (store.authority, some (journal, .sqliteNamed executable database), some authority)
  let slots := config.slots.getD 0
  unless 0 < slots && slots < UInt64.size do
    throw (IO.userError "worker ledger slots must be a positive uint64")
  let slots := slots.toUInt64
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
    let some lineage := store.lineage
      | throw (IO.userError "missing SQLite worker ledger identity")
    Agent.ReservationScope.prepareSQLite executable database .scalar lineage
    let authority : Agent.Grpc.RouteAuthority := {
      claimant := 0
      read := do
        let observed ← Agent.ReservationScope.observeSQLite executable database .scalar
        if observed.2.isSome && !durableLaunches then
          throw (IO.userError "a scoped worker requires durable launch tracking")
        return observed }
    if durableLaunches then
      let journal ← Agent.Recovery.openSQLite executable database (some lineage)
      return (store, some (journal, .sqlite executable database), some authority)
    if ← Agent.Recovery.isEnabledSQLite executable database (some lineage) then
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
  let slots := config.slots.getD 0
  unless 0 < slots && slots < UInt64.size do
    throw (IO.userError "worker ledger slots must be a positive uint64")
  let executable ← absoluteTool config.executable "HYDRA_WORKER_SQLITE"
  let some path := config.database | throw (IO.userError "SQLite requires a ledger database path")
  let database := System.FilePath.mk path
  unless database.isAbsolute do throw (IO.userError "expected an absolute ledger database path")
  let ledger ← ReservedSQLite.openEvidenceStore executable database config.pool slots.toUInt64
  let some lineage := ledger.lineage
    | throw (IO.userError "missing SQLite worker ledger identity")
  let journal ← Agent.Recovery.openEvidenceSQLite executable database (some lineage)
  Agent.ReservationScope.prepareSQLite executable database .evidenced lineage
  let authority : Agent.Grpc.RouteAuthority := {
    claimant := 0
    read := Agent.ReservationScope.observeSQLite executable database .evidenced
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

private structure ProvisionedScope where
  launch : Agent.LaunchScope.Scope
  cache : Option Store.Nix.Client

private def binaryCache (nixStore : System.FilePath) (field selector : String) :
    IO Store.Nix.Client := do
  unless ["https://", "http://", "file://"].any (fun scheme =>
      selector.startsWith scheme && selector.length > scheme.length) &&
      !selector.contains '?' && !selector.contains '#' do
    throw (IO.userError s!"expected a binary cache URL without store options in {field}")
  return ⟨nixStore, selector⟩

private def launchScopes (configured : Array ScopeConfig) (nixStore : System.FilePath)
    (profiles : Std.HashMap String NixSelection) : IO (Std.HashMap String ProvisionedScope) := do
  let mut scopes : Std.HashMap String ProvisionedScope := {}
  for policy in configured do
    unless Agent.Grpc.validProfile policy.key && !profiles.contains policy.key &&
        !scopes.contains policy.key do
      throw (IO.userError s!"invalid or duplicate worker launch scope {repr policy.key}")
    let directory := System.FilePath.mk (policy.storeDir.getD "/nix/store")
    unless supportedStore policy.originStore && supportedStore policy.targetStore && directory.isAbsolute &&
        !policy.systems.isEmpty && policy.systems.all (fun system => !system.trimAscii.isEmpty) do
      throw (IO.userError s!"invalid route or eligible systems for worker launch scope {repr policy.key}")
    let cache ← policy.derivationCache.mapM (binaryCache nixStore "derivationCache")
    scopes := scopes.insert policy.key ⟨⟨policy.key, ⟨nixStore, policy.originStore⟩,
      ⟨nixStore, policy.targetStore⟩, directory, policy.systems⟩, cache⟩
  return scopes

private def scopeFor (scopes : Std.HashMap String ProvisionedScope) (descriptor : String) :
    Option ProvisionedScope :=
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

/-- The operator vouches that the provisioned cache serves the selected
profile's derivations. A fresh cache observation supplies the origin table
for this transfer. Evaluator attribution is a separate premise. Concurrent
checks may repeat the copy. The guarded claim remains the launch authority. -/
private def prepareLaunch (scope : ProvisionedScope) (descriptor : String)
    (nix : System.FilePath) (handle : Handle UInt64 UInt64 String) : IO Unit := do
  let ⟨_, launch⟩ ← IO.ofExcept (Agent.LaunchScope.resolve scope.launch descriptor)
  if let some cache := scope.cache then
    let route := scope.launch
    let occurrence := s!"{handle.key.request}-{handle.key.generation}-{handle.dispatch.assignment}"
    let source : Store.DerivationReplica.Endpoint :=
      ⟨cache, ⟨s!"{route.profile}/cache", occurrence, route.storeDir⟩⟩
    let target : Store.DerivationReplica.Endpoint :=
      ⟨route.origin, ⟨s!"{route.profile}/local", occurrence, route.storeDir⟩⟩
    discard <| Store.DerivationReplica.observeAndStage nix source target launch.request
  discard <| launch.prepare nix

private def checkLaunches
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision) (nix : System.FilePath)
    (scopes : Std.HashMap String ProvisionedScope) (work : String → Except String String) :
    IO (Worker UInt64 UInt64 String Store.Realization.Bundle Decision) := do
  if scopes.isEmpty then return worker
  return worker.withLaunchCheck fun handle => do
    let descriptor ← IO.ofExcept (work handle.dispatch.descriptor)
    let some scope := scopeFor scopes descriptor | return true
    prepareLaunch scope descriptor nix handle
    return true

private def configuredWorker
    (ledger : ReservedStore UInt64 UInt64 String Decision Read) (launches : Option Launches)
    (managedNix : Option ManagedNixConfig) (nix : System.FilePath) (resolve : String → IO NixSelection)
    (scopes : Std.HashMap String ProvisionedScope)
    (work : String → Except String String) (trustDirectSuccess : Bool) :
    IO (Worker UInt64 UInt64 String Store.Realization.Bundle Decision) := do
  let worker ← match managedNix with
    | none => openNix ledger nix resolve (fun _ => pure false) (launches.map Prod.fst) trustDirectSuccess
    | some managed => do
      let some (journal, claimReader) := launches
        | throw (IO.userError "managed Nix launch journal missing")
      let authority ← Agent.NixExecutionBoundary.openExecution
        ⟨managed.directory, nix, ← absoluteTool managed.systemdRun "HYDRA_WORKER_SYSTEMD_RUN",
          ← IO.appPath, claimReader⟩ resolve managed.retentionDirectory.isSome
      openManagedWorker ledger journal authority
  checkLaunches worker nix scopes work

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

-- Only the original comparison coordinates cross the CLI. Recover the
-- complete descriptor, demand and claimant from the pinned grant inventory.
private structure RetentionRequest where
  history : String
  scope : String
  request : UInt64
  generation : UInt64
  operation : UInt64
  assignment : String
  deriving FromJson, ToJson

private def retainNamed (config : Config) (ledger : LedgerConfig) (nix nixStore : System.FilePath)
    (resolve : String → IO NixSelection) (directory file : System.FilePath)
    (reference : Option String) : IO Unit := do
  unless ledger.backend == some "named-sqlite" && ledger.durableLaunches == some true &&
      ledger.slots.isNone && ledger.postgres.isNone && ledger.postgresRoute.isNone &&
      ledger.evidencedResults != some true && directory.isAbsolute do
    throw (IO.userError "retention requires a managed named-sqlite worker and absolute registry directory")
  let some managed := config.managedNix | throw (IO.userError "retention requires managedNix")
  if let some registered := managed.retentionDirectory then
    unless registered == directory do
      throw (IO.userError "registry must match managedNix.retentionDirectory")
  let some limits := ledger.resourceLimits | throw (IO.userError "configure named resourceLimits")
  let some claimant := ledger.claimant | throw (IO.userError "configure the named worker claimant")
  let sqlite ← absoluteTool ledger.executable "HYDRA_WORKER_SQLITE"
  let some path := ledger.database | throw (IO.userError "configure a named worker database")
  let database := System.FilePath.mk path
  unless database.isAbsolute do throw (IO.userError "expected an absolute ledger database path")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let request : RetentionRequest ← IO.ofExcept (fromJson? json)
  unless json == toJson request do throw (IO.userError "unexpected named retention request fields")
  let inspect := Agent.ReservationScope.observeSQLite sqlite database .named
  unless (← inspect) == (request.history, some request.scope) do
    throw (IO.userError "named retention ledger history or worker scope changed")
  let id : Controller.NamedRealizationConsumer.Identity :=
    ⟨"hydra_resource_reserved", request.history, request.scope⟩
  let lineage := SQLiteHistory.atIdentity id.domain id.history sqlite database
  let grant ← ResourceReservedSQLite.recordedGrant sqlite database
    ⟨request.request, request.generation⟩ request.operation lineage
  unless grant.call.request.claimant == claimant && toString grant.assignment == request.assignment do
    throw (IO.userError "named retention grant claimant or assignment mismatch")
  let store ← ResourceReservedSQLite.openPinnedStore sqlite database ledger.pool limits lineage
  let journal ← Agent.Recovery.openNamedSQLite sqlite database (some lineage) (some id.scope)
  let authority ← Controller.NamedRealizationConsumer.attach id store journal inspect
  let boundary ← Agent.NixExecutionBoundary.openExecution
    ⟨managed.directory, nix, ← absoluteTool managed.systemdRun "HYDRA_WORKER_SYSTEMD_RUN",
      ← IO.appPath, .sqliteNamed sqlite database⟩ resolve managed.retentionDirectory.isSome
  let (registry, _) ← Store.Retention.openLocal nix ⟨nixStore, "local"⟩ directory "local" "/nix/store"
  let handover := if managed.retentionDirectory.isSome then some managed.directory else none
  let retained ← Controller.NamedRetention.retain authority boundary registry grant.call
    (reference.map String.toUTF8) handover
  IO.println (← IO.ofExcept (Store.NamedReceipt.encode retained)).compress

private inductive DestinationAction where
  | receive (selector : String)
  | observe (reference : String)
  | recheck (saved : System.FilePath)

private def destination (directory file : System.FilePath) (source : String)
    (action : DestinationAction) : IO UInt32 := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let claim ← IO.ofExcept (Store.NamedReceipt.decode json source)
  let nix ← absoluteTool none "HYDRA_WORKER_LOCAL_NIX"
  let nixStore ← absoluteTool none "HYDRA_WORKER_LOCAL_NIX_STORE"
  let (registry, _) ← Store.Retention.openLocal nix ⟨nixStore, "local"⟩ directory
    claim.destination "/nix/store"
  let result ← match action with
    | .receive selector =>
      Store.NamedReceipt.receive claim registry (← binaryCache nixStore "CACHE" selector)
    | .observe reference => Store.NamedReceipt.observe claim registry reference
    | .recheck saved =>
      let report ← IO.ofExcept (Json.parse (← IO.FS.readFile saved))
      Store.NamedReceipt.Handoff.recheck claim registry report
  IO.println (← IO.ofExcept (Store.NamedReceipt.encode result.retained)).compress
  return 0

private inductive WorkerSource where
  | ledger (config : LedgerConfig)
  | remote (config : RemoteConfig)

private inductive Action where
  | serve (bind : String)
  | retain (directory file : System.FilePath) (reference : Option String)

private def footprintStore (selector : String) : Bool :=
  selector == "local" ||
    (selector.startsWith "local?root=/" && !selector.toList.any fun c =>
      c == '&' || c == '%' || c == '#' || c == '\x00' || c.isWhitespace)

/-- Only accept exact named work on a provisioned route. There is no RPC
for an arbitrary path list or a store selector chosen by a caller. -/
private def withFootprint (server : _root_.Grpc.Server) (identity : String) (claimant : UInt64)
    (nix : System.FilePath) (scopes : Std.HashMap String ProvisionedScope) :
    IO _root_.Grpc.Server := do
  unless Agent.Grpc.Footprint.validScope identity && !scopes.isEmpty do
    throw (IO.userError "footprintScope requires a valid identity and dynamic launch scopes")
  let mut destination := none
  for (_, route) in scopes do
    let s := route.launch
    unless s.storeDir.toString == "/nix/store" && footprintStore s.origin.store &&
        footprintStore s.target.store && destination.all (· == s.target.store) do
      throw (IO.userError "footprintScope requires local routes and one target store")
    destination := some s.target.store
  return Agent.Grpc.Footprint.register server claimant identity fun encoded => do
    let .ok (descriptor, _) := Agent.LaunchDescriptor.NamedCapacity.interpret encoded | return none
    let some route := scopeFor scopes descriptor | return none
    let .ok ⟨expected, _⟩ := Agent.LaunchScope.resolve route.launch descriptor | return none
    let source := route.cache.getD route.launch.origin
    Store.DerivationFootprint.estimate nix source route.launch.target route.launch.storeDir
      expected.derivationPath

private def runWorker (file : String) (action : Action) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let config : Config ← IO.ofExcept (fromJson? json)
  let fields ← IO.ofExcept json.getObj?
  let presented ← IO.getEnv "HYDRA_WORKER_INSTANCE"
  let source : WorkerSource ← if fields.contains "namedAuthority" then
    WorkerSource.remote <$> IO.ofExcept (remoteConfig json presented)
  else do
    let raw ← IO.ofExcept (json.getObjVal? "ledger")
    if presented.isSome || fields.contains "warmPool" || (← IO.ofExcept raw.getObj?).contains "warmPool" then
      throw (IO.userError "worker instances require namedAuthority.warmPool")
    WorkerSource.ledger <$> IO.ofExcept (fromJson? raw)
  let (named, durable) := match source with
    | .ledger ledger => (ledger.backend == some "named-sqlite", ledger.durableLaunches == some true)
    | .remote _ => (true, true)
  let nix ← absoluteTool config.nix
    (if config.managedNix.isSome then "HYDRA_WORKER_LOCAL_NIX" else "HYDRA_WORKER_NIX")
  let nixStore ← absoluteTool config.nixStore
    (if config.managedNix.isSome then "HYDRA_WORKER_LOCAL_NIX_STORE" else "HYDRA_WORKER_NIX_STORE")
  let profiles ← selections (config.profiles.getD #[]) nixStore
  let scopes ← launchScopes (config.launchScopes.getD #[]) nixStore profiles
  unless scopes.isEmpty || durable do
    throw (IO.userError "dynamic Nix launch scopes require a durable worker ledger")
  if config.managedNix.isSome then
    unless durable do
      throw (IO.userError "managed Nix execution requires a durable worker ledger")
    for (_, selection) in profiles do
      unless Agent.NixExecutionBoundary.supports selection do
        throw (IO.userError "managed Nix profiles require a prepared local store")
    for (_, provisioned) in scopes do
      let scope := provisioned.launch
      unless scope.origin.store == "local" && scope.target.store == "local" &&
          scope.storeDir == ("/nix/store" : System.FilePath) do
        throw (IO.userError "managed Nix launch scopes require a prepared local store")
  else
    for (_, scope) in scopes do
      if scope.cache.isSome then throw (IO.userError "derivationCache requires managed Nix execution")
  let work : String → Except String String := fun descriptor =>
    if named then (·.1) <$> Agent.LaunchDescriptor.NamedCapacity.interpret descriptor else pure descriptor
  let selection := fun encoded => do
    let descriptor ← (work encoded).toOption
    if let some scope := scopeFor scopes descriptor then
      (Agent.LaunchScope.resolve scope.launch descriptor).toOption.map fun resolved => resolved.2.selection
    else
      Agent.LaunchDescriptor.resolve (fun profile => profiles[profile]?) descriptor
  let resolve := fun descriptor => do
    let some selected := selection descriptor
      | throw (IO.userError "worker profile or expected selection did not match")
    return selected
  let base := _root_.Grpc.Health.register _root_.Grpc.Server.empty
  let base ← match config.footprintScope with
    | none => pure base
    | some identity => do
      let claimant := match source with
        | .ledger ledger => ledger.claimant
        | .remote remote => some remote.route.claimant
      let some principal := claimant | throw (IO.userError "footprintScope requires a named claimant")
      unless named do throw (IO.userError "footprintScope requires a named authority")
      withFootprint base identity principal nix scopes
  let accepts := fun descriptor => (selection descriptor).isSome
  let ledgerConfig ← match source with
    | .ledger ledger => pure ledger
    | .remote remote =>
      let .serve bind := action | throw (IO.userError "retention requires a managed named-sqlite worker")
      let (host, port) ← listenAddress bind
      let call := Agent.NamedAuthority.Grpc.client remote.endpoint
      let worker ← Agent.NamedAuthority.openNix remote.route call nix resolve remote.trustDirectSuccess
        remote.source
      let worker ← checkLaunches worker nix scopes work
      let authority : Agent.Grpc.RouteAuthority :=
        ⟨remote.route.observe call, remote.route.claimant⟩
      let server := Agent.Grpc.register base worker accepts (some authority)
      return ← serveWorker host port false worker server
  if config.managedNix.any (·.retentionDirectory.isSome) && !named then
    throw (IO.userError "managedNix.retentionDirectory requires a named-sqlite worker")
  let trust := ledgerConfig.trustDirectSuccess.getD false
  let terminal := ledgerConfig.terminalJoinedFailure.getD false
  if terminal && !(named && config.managedNix.isSome) then
    throw (IO.userError "terminalJoinedFailure requires a named-sqlite worker with managedNix")
  unless named || (ledgerConfig.resourceLimits.isNone && ledgerConfig.claimant.isNone && !trust) do
    throw (IO.userError "named worker options require ledger.backend named-sqlite")
  if trust && config.managedNix.isSome then
    throw (IO.userError "managed Nix requires independent quiescence evidence")
  let (host, port) ← match action with
    | .serve bind => listenAddress bind
    | .retain directory request reference =>
      return ← retainNamed config ledgerConfig nix nixStore resolve directory request reference
  if ledgerConfig.evidencedResults == some true then
    unless profiles.isEmpty && !scopes.isEmpty do
      throw (IO.userError "evidenced native results require launch scopes without fixed profiles")
    let (ledger, launches, authority) ← openEvidenceLedger ledgerConfig
    let worker ← configuredWorker ledger (some launches) config.managedNix nix resolve scopes work trust
    let server := Agent.Grpc.registerEvidenced base worker ledger.read nix accepts (some authority)
    serveWorker host port config.managedNix.isSome worker server
  else
    let (ledger, launches, authority) ← openLedger ledgerConfig config.managedNix.isSome
    let worker ← configuredWorker ledger launches config.managedNix nix resolve scopes work trust
    let worker ← if terminal then do
      let some claimant := ledgerConfig.claimant
        | throw (IO.userError "terminalJoinedFailure requires an exact named claimant")
      pure (worker.withTerminalJoinedFailure claimant)
    else pure worker
    let server := Agent.Grpc.register base worker accepts authority
    serveWorker host port config.managedNix.isSome worker server

def main : List String → IO UInt32
  | ["--help"] | ["-h"] => IO.println usage *> pure 0
  | ["--serve-named-authority", file, bind] => serveNamedAuthority file bind *> pure 0
  | "--serve-named-authority" :: _ => throw (IO.userError usage)
  | ["--init-managed-nix", directory] => do
    discard <| Agent.ExecutionBoundary.Boundary.openNew directory
    return 0
  | ["--execute-managed-nix", request] => do
    match ← Agent.NixExecutionBoundary.execute request with
    | .completed report => IO.print report *> pure 0
    | .retryPendingRoute =>
      IO.eprintln "managed Nix launch route is still pending after the observation budget"
      return Agent.NixExecutionBoundary.retryRouteExitStatus
  | "--retain-named" :: file :: directory :: request :: rest => do
    unless rest.length ≤ 1 do throw (IO.userError usage)
    runWorker file (.retain directory request rest.head?)
    return 0
  | "--retain-named" :: _ => throw (IO.userError usage)
  | ["--receive-named", directory, cache, receipt, source] =>
    destination directory receipt source (.receive cache)
  | ["--observe-received", directory, receipt, source, reference] =>
    destination directory receipt source (.observe reference)
  | ["--recheck-received", directory, receipt, source, saved] =>
    destination directory receipt source (.recheck saved)
  | "--receive-named" :: _ | "--observe-received" :: _ | "--recheck-received" :: _ =>
    throw (IO.userError usage)
  | [file] => runWorker file (.serve "127.0.0.1:50070") *> pure 0
  | [file, bind] => runWorker file (.serve bind) *> pure 0
  | args => do
    let some command := Agent.NixExecutionBoundary.buildHelper? args | throw (IO.userError usage)
    IO.print (toJson (← command)).compress
    return 0
