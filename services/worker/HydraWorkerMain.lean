module

import HydraWorkerServer.Grpc.Joint
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRecoverySQLite.Recovery
import HydraTransport.Grpc
import HydraWorkerRecovery.WorkerInstance
import HydraNixExecution.NamedAuthority
import HydraWorkerRpc.NamedAuthority.Grpc
import HydraWorkerRpc.NamedAuthority.Managed
import HydraWorkerServer.Grpc
import HydraWorkerRpc.Grpc.Activities
import HydraWorkerRpc.Grpc.RouteCheck
import HydraNixExecution.ActivityCache
import HydraWorkerServer.NamedObservationSQLite
import HydraWorkerRpc.Grpc.Footprint
import HydraWorkerRpc.Grpc.Footprint.Group
import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History
import HydraDeliveryNix.NamedRetention
import HydraDeliveryFiles.NamedDelivery.Command
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraDeliveryFiles.NamedDelivery.Issuance
import HydraDeliverySQLite.NamedDelivery.Direct
import HydraDeliverySQLite.NamedDelivery.Registration
import HydraDeliverySQLite.NamedDelivery.Worker
import HydraFoundation.Cli
import HydraDeliveryNix.Store.NamedReceipt.Receiver
import HydraWorkerRecoverySQLite.ReservationScope
import HydraNixExecution.LaunchScope.Footprint
import HydraNixExecution.LaunchScope.Preparation
import HydraNixExecutionRecovery.Boundary
import HydraWorkerRecoveryPostgres.Evidence
import HydraWorkerRecoveryPostgres.RouteConfig
import HydraCompletionPostgres.Reserved
import HydraCompletionSQLite.Reserved
import HydraStore.DerivationReplica
import HydraStore.NamedReceipt.Handoff
import Grpc.Health
import Std.Data.HashMap

open Lean Hydra
open Hydra.Agent.LaunchScope.Preparation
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
  into the worker store. Nix controls signature and trust policy. -/
  derivationCache : Option String := none
  deriving FromJson

private structure ManagedNixConfig where
  directory : System.FilePath
  systemdRun : Option String := none
  /-- Keep a provisional Nix root until the named retention command hands
  protection to the durable registry. Preserve this setting across restarts. -/
  retentionDirectory : Option System.FilePath := none

private def allowFields (fields : Hydra.Config.JsonObj) (allowed : Array String) :
    Hydra.Config.Validate String Unit :=
  fields.foldl (init := .ok ()) fun acc key _ =>
    if allowed.contains key then acc else acc *> .fail s!"unexpected field {key}"

private instance : FromJson ManagedNixConfig where
  fromJson? value := Hydra.Config.decodeObj value fun fields =>
    let allowed := #["directory", "systemdRun", "retentionDirectory"]
    let unknown := fields.foldl (init := .ok ()) fun acc key _ =>
      if allowed.contains key then acc else acc *> .fail s!"unknown managedNix field {key}"
    let retention := Hydra.Config.optField (α := System.FilePath) fields "retentionDirectory" |>.andThen
      fun optPath => match optPath with
        | none => .ok none
        | some path =>
          Hydra.Config.Validate.ensure
            (path.isAbsolute && !path.toString.contains '\x00' &&
              !path.toString.contains '\n' && !path.toString.contains '\r')
            "expected an absolute managedNix.retentionDirectory" (some path)
    (fun directory systemdRun retentionDirectory =>
        { directory, systemdRun, retentionDirectory }) <$>
      (unknown *> Hydra.Config.field fields "directory") <*>
      Hydra.Config.optField fields "systemdRun" <*>
      retention

private structure Config where
  nix : Option String := none
  nixStore : Option String := none
  profiles : Option (Array Profile) := none
  launchScopes : Option (Array ScopeConfig) := none
  /-- Enable metadata advice for one operator-pinned destination store on
  a trusted named worker listener. Change on replacement or restore. -/
  footprintScope : Option String := none
  /-- Allow read-only challenges on this named worker's trusted listener. -/
  enableRouteCheck : Option Bool := none
  /-- Publish the direct build command's observed activities on this named listener. -/
  recordActivities : Option Bool := none
  /-- Preserve checked direct results for the shared named SQLite history. -/
  retainObservations : Option Bool := none
  activityCacheEntries : Option Nat := none
  managedNix : Option ManagedNixConfig := none
  deriving FromJson

private def usage (program : String) : String := s!"usage: {program} CONFIG [HOST:PORT] (default 127.0.0.1:50070)\n" ++
  s!"       {program} --check-route FILE\n" ++
  s!"       {program} --serve-joint CONFIG HOST:PORT\n" ++
  s!"       {program} --serve-named-authority CONFIG HOST:PORT\n" ++
  s!"       {program} --init-managed-nix DIRECTORY\n" ++
  s!"       {program} --issue-direct CONFIG REGISTRY INGRESS.json ISSUE.json RECEIPT.json ORDER.json\n" ++
  s!"       {program} --issue-named CONFIG REGISTRY ISSUE.json RECEIPT.json ORDER.json\n" ++
  s!"       {program} --resume-named CONFIG REGISTRY ORDER.json\n" ++
  s!"       {program} --retain-named CONFIG REGISTRY REQUEST.json [REFERENCE]\n" ++
  s!"       {program} --retain-named-family POLICY.json KEY\n" ++
  s!"       {program} --serve-named-receiver CONFIG ORDER.json\n" ++
  s!"       {program} --deliver-named CONFIG ORDER.json ACK.json\n" ++
  s!"       {program} --reconcile-named INVENTORY.json\n" ++
  s!"       {program} --check-named-delivery CONFIG ORDER.json ACK.json\n" ++
  s!"       {program} --receive-named DIRECTORY CACHE RECEIPT.json SOURCE_REFERENCE\n" ++
  s!"       {program} --observe-received DIRECTORY RECEIPT.json SOURCE_REFERENCE DEST_REFERENCE\n" ++
  s!"       {program} --recheck-received DIRECTORY RECEIPT.json SOURCE_REFERENCE SAVED.json"

private def absoluteTool (configured : Option String) (environment : String) : IO System.FilePath := do
  let some path ← (match configured with | some path => pure (some path) | none => IO.getEnv environment)
    | throw (IO.userError s!"supply the configured tool path or set {environment}")
  let file := System.FilePath.mk path
  unless file.isAbsolute do throw (IO.userError s!"expected an absolute path for {environment}")
  return file

-- A service manager starts the executor in a fresh environment. The
-- packaged entry point establishes the same pinned tools there.
private def detachedWorker : IO System.FilePath := do
  let some executable ← IO.getEnv "HYDRA_WORKER_EXECUTOR" | IO.appPath
  absoluteTool (some executable) "HYDRA_WORKER_EXECUTOR"

private def listenAddress (bind : String) : IO (String × UInt16) := do
  let [host, portText] := bind.splitOn ":" | throw (IO.userError "expected IPv4 HOST:PORT")
  let some _ := Std.Net.IPv4Addr.ofString host | throw (IO.userError "expected an IPv4 bind address")
  let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
  unless 0 < port && port < UInt16.size do
    throw (IO.userError "expected a port in 1 through 65535")
  return (host, port.toUInt16)

private def namedRouteFields (fields : Hydra.Config.JsonObj) (claimant : UInt64) :
    Hydra.Config.Validate String Agent.NamedAuthority.Route :=
  ((fun history scope => (history, scope)) <$>
      Hydra.Config.field fields "history" <*>
      Hydra.Config.field fields "scope").andThen fun (history, scope) =>
    Hydra.Config.Validate.ensure
      (Agent.ReservationScope.valid history && Agent.ReservationScope.valid scope)
      "expected 64 lowercase hexadecimal digits each for history and scope"
      ⟨history, scope, claimant⟩

private def checkRoute (file : String) : IO UInt32 := do
  let (host, port, timeoutMs, claimant, route) ← Hydra.Cli.readJsonWith file fun json =>
    Hydra.Config.decodeObj json fun fields =>
      let topCheck := allowFields fields #["host", "port", "timeoutMs", "history", "scope", "claimant"]
      let hostPortTimeout :=
        ((fun h p t => (h, p, t)) <$>
            Hydra.Config.field (α := String) fields "host" <*>
            Hydra.Config.field (α := Nat) fields "port" <*>
            Hydra.Config.field (α := Nat) fields "timeoutMs").andThen fun (host, port, timeoutMs) =>
          Hydra.Config.Validate.ensure
            (!host.isEmpty && !host.toList.any (fun c => c.toNat ≤ 32 || c.toNat == 127) &&
              0 < port && port < UInt16.size && 0 < timeoutMs && timeoutMs ≤ 60000)
            "expected a worker host, port in 1 through 65535 and timeoutMs in 1 through 60000"
            (host, port, timeoutMs)
      let claimantRoute :=
        (Hydra.Config.field (α := String) fields "claimant").andThen fun claimant =>
          match claimant.toNat? with
          | none => .fail "expected a decimal claimant"
          | some id =>
            (Hydra.Config.Validate.guard (toString id.toUInt64 == claimant)
              "expected a canonical UInt64 claimant") *>
            ((fun route => (claimant, route)) <$> namedRouteFields fields id.toUInt64)
      topCheck *>
        ((fun (h, p, t) (c, r) => (h, p, t, c, r)) <$> hostPortTimeout <*> claimantRoute)
  let responded ← Agent.Grpc.RouteCheck.client ⟨host, port.toUInt16, timeoutMs⟩ route
  IO.println (Json.mkObj [("claimant", toJson claimant), ("responded", toJson responded)]).compress
  return if responded then 0 else 1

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

private def remoteConfig (json : Json) (presented : Option String) : Except String RemoteConfig :=
  Hydra.Config.decodeObj json fun top =>
    let topAllowed := allowFields top #["namedAuthority", "managedNix", "nix", "nixStore",
      "profiles", "launchScopes", "footprintScope", "enableRouteCheck", "recordActivities",
      "activityCacheEntries", "retainObservations"]
    let authCheck := Hydra.Config.fieldWith top "namedAuthority" fun raw =>
      match raw.getObj? with
      | .error err => .fail err
      | .ok fields =>
        let authAllowed := allowFields fields #["host", "port", "timeoutMs", "history",
          "scope", "claimant", "trustDirectSuccess", "warmPool"]
        let route := (Hydra.Config.field (α := UInt64) fields "claimant").andThen
          (namedRouteFields fields)
        let hostPortTimeout :=
          ((fun h p t => (h, p, t)) <$>
              Hydra.Config.field (α := String) fields "host" <*>
              Hydra.Config.field (α := Nat) fields "port" <*>
              Hydra.Config.fieldD (α := Nat) fields "timeoutMs" 10000).andThen
            fun (host, port, timeoutMs) =>
              Hydra.Config.Validate.ensure
                (!host.isEmpty && !host.toList.any (fun c => c.toNat ≤ 32 || c.toNat == 127) &&
                  0 < port && port < UInt16.size && 0 < timeoutMs)
                "expected a named authority host, port in 1 through 65535 and positive timeoutMs"
                (host, port, timeoutMs)
        let source := (Hydra.Config.fieldD fields "warmPool" false).andThen fun warm =>
          Hydra.Config.Validate.ofExcept (claimSource warm presented)
        authAllowed *>
          ((fun r (h, p, t) trust src => ⟨r, ⟨h, p.toUInt16, t⟩, trust, src⟩) <$>
            route <*> hostPortTimeout <*>
            Hydra.Config.fieldD fields "trustDirectSuccess" false <*>
            source)
    topAllowed *> authCheck

-- Only the controller opens registration and ledger files. Recheck
-- the successful assignment and durable managed retirement before
-- returning an execution identity to the configured remote worker.
private def lookupManaged {id : Controller.NamedRealizationConsumer.Identity}
    (authority : Controller.NamedRealizationConsumer.Ledger id)
    (sqlite database ingress : System.FilePath) (lineage : LedgerLineage)
    (claimant : UInt64) (target : Controller.NamedDelivery.Issue.Target)
    (query : Agent.NamedAuthority.Managed.Query) : IO Agent.NamedAuthority.Managed.Answer := do
  match query with
  | .dispatch request generation =>
    let some dispatch ← ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope
        ⟨request, generation⟩ | return .absent
    unless dispatch.claimant == claimant do return .absent
    return .dispatch dispatch.operation dispatch.assignment dispatch.descriptor
  | .retired r =>
    let key : Key := ⟨r.request, r.generation⟩
    let some dispatch ← ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope key
      | throw (IO.userError "missing successful managed dispatch")
    unless dispatch.claimant == claimant && dispatch.operation == r.operation &&
        toString dispatch.assignment == r.assignment do
      throw (IO.userError "managed dispatch differs from the requested winner")
    let retired ← Controller.NamedRetention.readRetired authority
      ⟨key, r.operation, ⟨claimant, none, dispatch.descriptor⟩⟩
    unless retired.target.assignment == dispatch.assignment do
      throw (IO.userError "managed terminal assignment changed")
    return .retired dispatch.descriptor dispatch.assignment retired.quiet.identity.boundary
      retired.quiet.identity.occurrence retired.quiet.evidence
  | .approved r name token build receiver directory =>
    unless receiver == target.receiver && directory == target.directory do
      throw (IO.userError "managed publication route changed")
    let config ← IO.ofExcept (Json.parse (← IO.FS.readFile ingress))
    let (q, offers, evidence) ← Controller.NamedDelivery.SQLite.Direct.registration sqlite database config
      ⟨name, id.history, id.scope, token, r.request, r.generation, r.operation, r.assignment,
        ← IO.ofExcept (Json.parse build), "", receiver, directory⟩
    unless q.grant.operation == r.operation && toString q.grant.assignment == r.assignment do
      throw (IO.userError "direct registration differs from requested grant")
    return .approved q.grant.assignment q.grant.chargeHeld
      (offers.map fun o => (o.operation, o.claimant, o.descriptor)) evidence.compress

-- Only this process opens the queue's existing ledger. Never provision a
-- fresh route or follow a replaced database on behalf of a remote worker.
private def serveNamedAuthority (file bind : String) : IO Unit := do
  let (host, port) ← listenAddress bind
  let (warm, ledger, managedTarget) ← Hydra.Cli.readJsonWith file fun json =>
    Hydra.Config.decodeObj json fun fields =>
      let topCheck := allowFields fields #["ledger", "history", "scope", "warmPool", "managedIngress", "destination"]
      let ledgerCheck := Hydra.Config.fieldWith fields "ledger" fun raw =>
        match raw.getObj? with
        | .error err => .fail err
        | .ok ledgerFields =>
          allowFields ledgerFields #["backend", "executable", "database", "pool",
            "resourceLimits", "claimant", "durableLaunches"] *>
          Hydra.Config.Validate.ofExcept (fromJson? (α := LedgerConfig) raw)
      let routeCheck := ledgerCheck.andThen fun ledger =>
        if ledger.backend == some "named-sqlite" && ledger.durableLaunches == some true then
          match ledger.claimant, ledger.resourceLimits with
          | some claimant, some _ =>
            (namedRouteFields fields claimant).map fun route => (ledger, route)
          | none, _ => .fail "configure the named worker claimant"
          | _, none => .fail "configure named resourceLimits"
        else .fail "authority requires named-sqlite with durableLaunches"
      let managedCheck :=
        if fields.contains "managedIngress" || fields.contains "destination" then
          (fun ingress target => some (ingress, target)) <$>
            Hydra.Config.field (α := System.FilePath) fields "managedIngress" <*>
            Hydra.Config.field (α := Controller.NamedDelivery.Issue.Target) fields "destination"
        else .ok none
      topCheck *>
        ((fun warm (ledger, route) managed => (warm, (ledger, route), managed)) <$>
          Hydra.Config.fieldD fields "warmPool" false <*>
          routeCheck <*>
          managedCheck)
  let (ledger, route) := ledger
  let some claimant := ledger.claimant | throw (IO.userError "configure the named worker claimant")
  let some limits := ledger.resourceLimits | throw (IO.userError "configure named resourceLimits")
  let sqlite ← absoluteTool ledger.executable "HYDRA_WORKER_SQLITE"
  let some path := ledger.database | throw (IO.userError "configure a named worker database")
  let database := System.FilePath.mk path
  unless database.isAbsolute do throw (IO.userError "expected an absolute ledger database path")
  let lineage := SQLiteHistory.atIdentity "hydra_resource_reserved" route.history sqlite database
  let inspect := Agent.ReservationScope.observePinnedSQLite sqlite database .named lineage
  unless (← inspect) == (route.history, some route.scope) do
    throw (IO.userError "named authority history or scope mismatch")
  let store ← ResourceReservedSQLite.openPinnedStore sqlite database ledger.pool limits lineage
  if let some (ingress, target) := managedTarget then
    unless !warm do throw (IO.userError "warmPool does not support managed execution")
    unless ingress.isAbsolute do throw (IO.userError "expected an absolute managed ingress configuration")
    let journal ← Agent.Recovery.openNamedSQLite sqlite database (some lineage) (some route.scope)
    let authority ← Controller.NamedRealizationConsumer.attach
      ⟨lineage.domain, route.history, route.scope⟩ store journal inspect
    return ← Agent.NamedAuthority.Managed.serve host port route authority.verify store.authority journal
      (lookupManaged authority sqlite database ingress lineage claimant target)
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
    if config.postgres.isSome then
      throw (IO.userError "ledger.postgres requires ledger.backend postgres")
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
    if config.database.isSome then
      throw (IO.userError "ledger.database requires a SQLite worker ledger")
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

private def openEvidenceLedger (config : LedgerConfig) (managed : Bool) :
    IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray × Launches × Agent.Grpc.RouteAuthority) := do
  unless config.durableLaunches == some true do
    throw (IO.userError "evidenced native results require durable launches")
  let slots := config.slots.getD 0
  unless 0 < slots && slots < UInt64.size do
    throw (IO.userError "worker ledger slots must be a positive uint64")
  if config.backend == some "postgres" then
    unless managed && config.database.isNone do
      throw (IO.userError "evidenced PostgreSQL requires managedNix and no ledger.database")
    let executable ← absoluteTool config.executable "HYDRA_WORKER_PSQL"
    let (pool, launches) ← match config.postgres, config.postgresRoute with
      | some target, none => do
        let service := target.connection executable
        let (pool, _) ← Agent.RecoveryPostgres.openEvidenceService service config.pool slots.toUInt64
        pure (pool, Agent.NixExecutionBoundary.LaunchLedger.postgresEvidence service config.pool slots.toUInt64)
      | none, some route => do
        let target ← route.resolve executable "HYDRA_WORKER_SQLITE"
        let (pool, _) ← Agent.RecoveryPostgres.Routing.openEvidencePool target config.pool slots.toUInt64
        pure (pool, Agent.NixExecutionBoundary.LaunchLedger.postgresEvidenceRouted target config.pool slots.toUInt64)
      | _, _ => throw (IO.userError "evidenced PostgreSQL requires exactly one of ledger.postgres and ledger.postgresRoute")
    let ledger := pool.pool.store
    let some lineage := ledger.lineage
      | throw (IO.userError "missing PostgreSQL worker ledger identity")
    -- The gateway activates this history independently. Never treat a missing
    -- activation as a legacy unscoped route, even after the listener starts.
    let authority : Agent.Grpc.RouteAuthority := {
      claimant := 0
      read := do
        let activation ← pool.readActivation
        unless Agent.ReservationScope.valid activation do
          throw (IO.userError "invalid PostgreSQL worker activation")
        return (lineage.identity, some activation) }
    return (ledger, (pool.journal, launches), authority)
  unless config.backend.getD "sqlite" == "sqlite" &&
      config.postgres.isNone && config.postgresRoute.isNone do
    throw (IO.userError "evidenced native results require SQLite or managed PostgreSQL")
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

private def binaryCache (nixStore : System.FilePath) (field selector : String) :
    IO Store.Nix.Client := do
  unless binaryCacheSelector selector do
    throw (IO.userError s!"expected a binary cache URL without store options in {field}")
  return ⟨nixStore, selector⟩

private inductive WorkerSource where
  | ledger (config : LedgerConfig)
  | remote (config : RemoteConfig)

-- A remote named worker verifies its own receiving store before asking for
-- permission. A second transfer after claiming would defeat that check.
private def launchCache (policy : ScopeConfig) (nixStore : System.FilePath)
    (source : WorkerSource) (managed : Bool) : IO LaunchCache := do
  let some url := policy.derivationCache | return .none
  let cache ← binaryCache nixStore "derivationCache" url
  if managed then return .managed cache
  let .remote _ := source
    | throw (IO.userError "derivationCache requires managed Nix execution or namedAuthority")
  unless directStores policy.originStore policy.targetStore do
    throw (IO.userError "direct derivationCache requires one local or daemon store")
  return .direct cache

private def launchScopes (configured : Array ScopeConfig) (nixStore : System.FilePath)
    (profiles : Std.HashMap String NixSelection) (source : WorkerSource) (managed : Bool) :
    IO (Std.HashMap String ProvisionedScope) := do
  let mut scopes : Std.HashMap String ProvisionedScope := {}
  for policy in configured do
    unless Agent.Grpc.validProfile policy.key && !profiles.contains policy.key &&
        !scopes.contains policy.key do
      throw (IO.userError s!"invalid or duplicate worker launch scope {repr policy.key}")
    let directory := System.FilePath.mk (policy.storeDir.getD "/nix/store")
    unless supportedStore policy.originStore && supportedStore policy.targetStore && directory.isAbsolute &&
        !policy.systems.isEmpty && policy.systems.all (fun system => !system.trimAscii.isEmpty) do
      throw (IO.userError s!"invalid route or eligible systems for worker launch scope {repr policy.key}")
    let cache ← launchCache policy nixStore source managed
    scopes := scopes.insert policy.key ⟨⟨policy.key, ⟨nixStore, policy.originStore⟩,
      ⟨nixStore, policy.targetStore⟩, directory, policy.systems⟩, cache⟩
  return scopes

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

private abbrev Recorder := NixRecorder UInt64 UInt64 String

-- Use the exact journal and lineage opened for direct named launches.
-- Named scope preparation precedes this read. The writer checks that
-- scope and the claimed grant again in its own transaction.
private def observationRecorder (ledger : ReservedStore) (launches : Option Launches)
    (claimant : Option UInt64) : IO Recorder := do
  let some (_, .sqliteNamed sqlite database) := launches
    | throw (IO.userError "missing named launch journal")
  let some lineage := ledger.lineage | throw (IO.userError "missing named launch history")
  let some principal := claimant | throw (IO.userError "missing named worker claimant")
  let (_, some scope) ← Agent.ReservationScope.observePinnedSQLite sqlite database .named lineage
    | throw (IO.userError "missing named worker scope")
  -- A busy optional table can be prepared again by the first writer.
  discard (Agent.NamedObservationSQLite.prepare sqlite database lineage scope).toBaseIO
  return fun handle bundle rows => do
    unless handle.dispatch.claimant == principal do return
    let some evidence := Agent.NativeResult.evidenceOf bundle | return
    Agent.NamedObservationSQLite.write sqlite database lineage scope handle evidence
      (rows.map Agent.ActivityCache.protocolRows)

private def configuredWorker
    (ledger : ReservedStore UInt64 UInt64 String Decision Read) (launches : Option Launches)
    (managedNix : Option ManagedNixConfig) (nix : System.FilePath) (resolve : String → IO NixSelection)
    (scopes : Std.HashMap String ProvisionedScope)
    (work : String → Except String String) (trustDirectSuccess : Bool)
    (cache : Option Agent.ActivityCache.Cache := none)
    (retain : Option Recorder := none) :
    IO (Worker UInt64 UInt64 String Store.Realization.Bundle Decision) := do
  let worker ← match managedNix with
    | none => openNix ledger nix resolve (fun _ => pure false) (launches.map Prod.fst) trustDirectSuccess
                    (cache.map (·.record)) retain
    | some managed => do
      let some (journal, claimReader) := launches
        | throw (IO.userError "managed Nix launch journal missing")
      let authority ← Agent.NixExecutionBoundary.openExecution
        ⟨managed.directory, nix, ← absoluteTool managed.systemdRun "HYDRA_WORKER_SYSTEMD_RUN",
          ← detachedWorker, claimReader⟩ resolve managed.retentionDirectory.isSome
      openManagedWorker ledger journal authority
  checkLaunches worker nix scopes work

-- H2 resumes a connection on the shared task pool after receiving data.
-- Bind can hold the entries mutex while a nested authority call needs that
-- pool. Run the blocking handler on a dedicated task so a second Bind waiting
-- on the mutex cannot starve the first. Join before reading the next frame.
private def workerHandler (server : _root_.Grpc.Server) : H2.StreamHandler :=
  fun stream headers data ended sent => do
    let handle := server.handlerFor none false stream headers data ended sent
    unless ended do return ← handle
    let task ← IO.asTask (prio := .dedicated) handle
    EIO.ofExcept (← IO.wait task)

private def serveWorker (host : String) (port : UInt16) (managed : Bool)
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision)
    (server : _root_.Grpc.Server) : IO Unit := do
  let listen := H2.Server.listen { host, port } (workerHandler server)
  if managed then
    let reconciliation ← IO.asTask (reconcileManaged worker) (prio := .dedicated)
    try
      listen
    finally
      IO.cancel reconciliation
      discard (IO.wait reconciliation)
  else
    listen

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

private inductive RetentionAction where
  | retain (reference : Option String)
  | direct (ingress request receipt : System.FilePath)
  | issue (inputs : Option (System.FilePath × System.FilePath))

private def remoteNamedResult (remote : RemoteConfig) (managed : ManagedNixConfig)
    (execution : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle)
    (nix nixStore directory file : System.FilePath) (action : RetentionAction) : IO Unit := do
  unless managed.retentionDirectory == some directory do
    throw (IO.userError "registry must match managedNix.retentionDirectory")
  let route := remote.route
  let query := Agent.NamedAuthority.Managed.winner remote.endpoint route
  let some lineage := (route.journal (Agent.NamedAuthority.Grpc.client remote.endpoint)).lineage
    | throw (IO.userError "missing remote ledger lineage")
  let (registry, _) ← Store.Retention.openLocal nix ⟨nixStore, "local"⟩ directory "local" "/nix/store"
  let retain := fun (r : RetentionRequest) (reference : Option String) => do
    unless r.history == route.history && r.scope == route.scope do
      throw (IO.userError "remote reservation route changed")
    let .retired descriptor assignment boundary occurrence evidence ←
        query (.retired ⟨r.request, r.generation, r.operation, r.assignment⟩)
      | throw (IO.userError "missing remote retirement")
    unless toString assignment == r.assignment do
      throw (IO.userError "remote terminal assignment changed")
    let target : Controller.NamedRetention.Target :=
      ⟨⟨"hydra_resource_reserved", route.history, route.scope⟩,
        ⟨⟨r.request, r.generation⟩, r.operation, ⟨route.claimant, none, descriptor⟩⟩, assignment⟩
    let quiet : Agent.Recovery.Quiescence := ⟨⟨boundary, occurrence⟩, evidence⟩
    let retained ← Controller.NamedRetention.retainRemote target ⟨target, quiet⟩ lineage execution registry
      managed.directory (reference.map String.toUTF8)
    let report ← IO.ofExcept (Store.NamedReceipt.encode retained)
    return (descriptor, assignment, report)
  match action with
  | .retain reference =>
    let key : RetentionRequest ← Controller.NamedDelivery.Command.readExact file
    let (_, _, receipt) ← retain key reference
    IO.println receipt.compress
  | .direct policy request receipt =>
    let target : Controller.NamedDelivery.Issue.Target ← Controller.NamedDelivery.Command.readExact policy
    let selected : Controller.NamedDelivery.Direct.Request ← Controller.NamedDelivery.Command.readExact request
    unless selected.receiver == target.receiver && selected.directory == target.directory do
      throw (IO.userError "unexpected managed delivery destination")
    let original ← IO.ofExcept (Json.parse (← IO.FS.readFile receipt))
    Controller.NamedDelivery.Direct.run file selected original {
      registration := fun r => do
        let .approved assignment held offers evidence ← query (.approved
            ⟨r.request, r.generation, r.operation, r.assignment⟩ r.authority r.token
            r.build.compress r.receiver r.directory)
          | throw (IO.userError "missing approved remote registration")
        let build ← IO.ofExcept (Controller.NamedDelivery.SQLite.Direct.approvedBuild r.build)
        let some path := build.expectedPath | throw (IO.userError "missing expected delivery output")
        return (⟨⟨⟨r.authority, r.history, r.scope⟩, r.token⟩, ⟨r.request, r.generation⟩, build,
          ⟨r.operation, assignment, held⟩, path⟩, offers.map (fun (op, c, d) => ⟨op, c, d⟩),
          ← IO.ofExcept (Json.parse evidence))
      worker := fun r => do
        let (descriptor, assignment, current) ← retain ⟨r.history, r.scope, r.request, r.generation,
          r.operation, r.assignment⟩ (some r.source)
        let claim ← IO.ofExcept (Store.NamedReceipt.decode current r.source)
        let (_, work) ← IO.ofExcept (Agent.LaunchDescriptor.NamedCapacity.interpret descriptor)
        return ⟨r.history, r.scope, r.request, r.generation, assignment,
          ⟨r.operation, route.claimant, descriptor⟩, work.derivationPath,
          work.outputName, claim.root.path, current⟩ }
  | .issue _ => throw (IO.userError "remote managed issuance requires a direct registration")

private structure RetentionEnv where
  sqlite : System.FilePath
  database : System.FilePath
  pool : String
  limits : Array ResourceReservation.Limit
  claimant : UInt64
  managed : ManagedNixConfig
  nix : System.FilePath
  nixStore : System.FilePath
  resolve : String → IO NixSelection
  directory : System.FilePath
  inspect : IO (String × Option String)

private structure RetentionSource (id : Controller.NamedRealizationConsumer.Identity) where
  authority : Controller.NamedRealizationConsumer.Ledger id
  boundary : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle
  registry : Store.Retention.Registry

private def pinnedIdentityM (history scope : String) :
    ReaderT RetentionEnv IO Controller.NamedRealizationConsumer.Identity := fun env => do
  unless (← env.inspect) == (history, some scope) do
    throw (IO.userError "named retention ledger history or worker scope changed")
  return ⟨"hydra_resource_reserved", history, scope⟩

private def openRetentionSourceM (id : Controller.NamedRealizationConsumer.Identity) :
    ReaderT RetentionEnv IO (RetentionSource id) := fun env => do
  let lineage := SQLiteHistory.atIdentity id.domain id.history env.sqlite env.database
  let store ← ResourceReservedSQLite.openPinnedStore env.sqlite env.database env.pool env.limits lineage
  let journal ← Agent.Recovery.openNamedSQLite env.sqlite env.database (some lineage) (some id.scope)
  let authority ← Controller.NamedRealizationConsumer.attach id store journal env.inspect
  let boundary ← Agent.NixExecutionBoundary.openExecution
    ⟨env.managed.directory, env.nix, ← absoluteTool env.managed.systemdRun "HYDRA_WORKER_SYSTEMD_RUN",
      ← detachedWorker, .sqliteNamed env.sqlite env.database⟩ env.resolve
    env.managed.retentionDirectory.isSome
  let (registry, _) ← Store.Retention.openLocal env.nix ⟨env.nixStore, "local"⟩ env.directory "local" "/nix/store"
  return ⟨authority, boundary, registry⟩

private def retainNamedM (file : System.FilePath) (reference : Option String) :
    ReaderT RetentionEnv IO Unit := fun env => do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let request : RetentionRequest ← IO.ofExcept (fromJson? json)
  unless json == toJson request do throw (IO.userError "unexpected named retention request fields")
  let id ← (pinnedIdentityM request.history request.scope).run env
  let lineage := SQLiteHistory.atIdentity id.domain id.history env.sqlite env.database
  let grant ← ResourceReservedSQLite.recordedGrant env.sqlite env.database
    ⟨request.request, request.generation⟩ request.operation lineage
  unless grant.call.request.claimant == env.claimant && toString grant.assignment == request.assignment do
    throw (IO.userError "named retention grant claimant or assignment mismatch")
  let src ← (openRetentionSourceM id).run env
  let handover := if env.managed.retentionDirectory.isSome then some env.managed.directory else none
  let retained ← Controller.NamedRetention.retain src.authority src.boundary src.registry grant.call
    (reference.map String.toUTF8) handover
  IO.println (← IO.ofExcept (Store.NamedReceipt.encode retained)).compress

private def directNamedM (file ingress request receipt : System.FilePath) :
    ReaderT RetentionEnv IO Unit := fun env => do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile ingress))
  let selected : Controller.NamedDelivery.Direct.Request ←
    Controller.NamedDelivery.Command.readExact request
  let original ← IO.ofExcept (Json.parse (← IO.FS.readFile receipt))
  Controller.NamedDelivery.Direct.run file selected original {
    registration := Controller.NamedDelivery.SQLite.Direct.registration env.sqlite env.database config
    worker := fun r => do
      let id ← (pinnedIdentityM r.history r.scope).run env
      let src ← (openRetentionSourceM id).run env
      Controller.NamedDelivery.SQLite.Worker.read env.sqlite env.database env.claimant
        src.authority src.boundary src.registry ⟨r.request, r.generation⟩ r.source }

private def issueNamedM (file : System.FilePath) (inputs : Option (System.FilePath × System.FilePath)) :
    ReaderT RetentionEnv IO Unit := fun env => do
  let supplied ← inputs.mapM fun (request, receipt) => do
    let selection : Controller.NamedDelivery.Issuance.Request ←
      Controller.NamedDelivery.Command.readExact request
    let original ← IO.ofExcept (Json.parse (← IO.FS.readFile receipt))
    pure (selection, original)
  Controller.NamedDelivery.Issuance.run file supplied fun request invocation => do
    let id ← (pinnedIdentityM request.history request.scope).run env
    let sel := request.selection
    let read := Controller.NamedDelivery.SQLite.Registration.read env.sqlite sel.registrations env.database
      id.history id.scope env.limits sel.project sel.jobset sel.trigger invocation sel.job sel.output
    return ⟨read, fun key => do
      let src ← (openRetentionSourceM id).run env
      Controller.NamedDelivery.SQLite.Worker.read env.sqlite env.database env.claimant
        src.authority src.boundary src.registry key request.source⟩

private def namedResult (config : Config) (ledger : LedgerConfig) (nix nixStore : System.FilePath)
    (resolve : String → IO NixSelection) (directory file : System.FilePath)
    (action : RetentionAction) : IO Unit := do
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
  let env : RetentionEnv := {
    sqlite, database, pool := ledger.pool, limits, claimant, managed, nix, nixStore, resolve, directory
    inspect := Agent.ReservationScope.observeSQLite sqlite database .named }
  match action with
  | .retain reference => (retainNamedM file reference).run env
  | .direct ingress request receipt => (directNamedM file ingress request receipt).run env
  | .issue inputs => (issueNamedM file inputs).run env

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

private def serveReceiver (file orderFile : System.FilePath) : IO Unit := do
  let (config, order) ← Controller.NamedDelivery.Command.listener file orderFile
  let claim ← IO.ofExcept order.check
  let nix ← absoluteTool none "HYDRA_WORKER_LOCAL_NIX"
  let nixStore ← absoluteTool none "HYDRA_WORKER_LOCAL_NIX_STORE"
  let client : Store.Nix.Client := ⟨nixStore, "local"⟩
  let call ← if config.resumeOnly? == some true then do
    let directory := System.FilePath.mk config.directory
    unless directory.isAbsolute && (← directory.isDir) do
      throw (IO.userError "expected the existing receiving registry")
    unless (← IO.FS.realPath directory) == directory &&
        (← Controller.NamedDelivery.Command.regular (directory / ".lock")) do
      throw (IO.userError "expected the existing receiving registry")
    let (registry, _) ← Store.Retention.openLocal nix client directory claim.destination "/nix/store"
    Store.NamedReceipt.Receiver.resumeOnly order registry
  else do
    let transfer ← config.transfer nix client (binaryCache nixStore "cache")
    let (registry, _) ← Store.Retention.openLocal nix client config.directory claim.destination "/nix/store"
    Store.NamedReceipt.Receiver.openCallWith order registry transfer
  Controller.NamedDelivery.Grpc.serve config.host config.port.toUInt16 config.maxBytes call

private def deliveryCall (config : Controller.NamedDelivery.Command.Sender) :
    Controller.NamedDelivery.Call :=
  Controller.NamedDelivery.Grpc.client
    ⟨config.host, config.port.toUInt16, config.deadlineMs⟩ config.maxBytes

private def deliveryPublish (config : Controller.NamedDelivery.Command.Sender) :
    Controller.NamedDelivery.Publish := fun selected => do
  let nix ← absoluteTool none "HYDRA_WORKER_LOCAL_NIX"
  let nixStore ← absoluteTool none "HYDRA_WORKER_LOCAL_NIX_STORE"
  Controller.NamedDelivery.Command.publish config nix nixStore selected

private def deliverNamed (file orderFile ack : System.FilePath) (observeOnly : Bool) : IO Unit := do
  let report ← Controller.NamedDelivery.Command.runSender file orderFile ack observeOnly
    deliveryCall deliveryPublish
  IO.println report.compress

private def reconcileNamed (inventory : System.FilePath) : IO UInt32 := do
  let counts ← Controller.NamedDelivery.Command.reconcile inventory deliveryCall deliveryPublish
  IO.println (toJson counts).compress
  return if counts.unresolved == 0 then 0 else 1

private inductive Action where
  | serve (bind : String)
  | retained (directory file : System.FilePath) (action : RetentionAction)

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
    unless route.supportsFootprint && destination.all (· == s.target.store) do
      throw (IO.userError
        "footprintScope requires one target and local routes or a single daemon store with derivationCache")
    destination := some s.target.store
  let server := Agent.Grpc.Footprint.register server claimant identity (footprint nix scopes)
  return Agent.Grpc.Footprint.Group.register server claimant identity (footprintGroup nix scopes)

private def withActivities (server : _root_.Grpc.Server) (cache : Option Agent.ActivityCache.Cache)
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (accepts : String → Bool) (authority : Option Agent.Grpc.RouteAuthority) : _root_.Grpc.Server :=
  match cache, authority with
  | some active, some route =>
    Agent.Grpc.Activities.register server worker.ledgerIdentity route accepts active.lookup
  | _, _ => server

private def runWorker (file : String) (action : Action) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let (config, fields) ← IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
    (fun c => (c, fields)) <$> Hydra.Config.Validate.ofExcept (fromJson? (α := Config) json)
  let presented ← IO.getEnv "HYDRA_WORKER_INSTANCE"
  let source : WorkerSource ← if fields.contains "namedAuthority" then
    WorkerSource.remote <$> IO.ofExcept (remoteConfig json presented)
  else do
    let ledger ← IO.ofExcept <| Hydra.Config.decodeObj json fun top =>
      Hydra.Config.fieldWith top "ledger" fun raw =>
        match raw.getObj? with
        | .error err => .fail err
        | .ok rawObj =>
          if presented.isSome || top.contains "warmPool" || rawObj.contains "warmPool" then
            .fail "worker instances require namedAuthority.warmPool"
          else Hydra.Config.Validate.ofExcept (fromJson? (α := LedgerConfig) raw)
    pure (.ledger ledger)
  let (named, durable) := match source with
    | .ledger ledger => (ledger.backend == some "named-sqlite", ledger.durableLaunches == some true)
    | .remote _ => (true, true)
  if config.enableRouteCheck == some true && !named then
    throw (IO.userError "enableRouteCheck requires a named authority")
  if config.retainObservations == some true then
    unless named && durable && config.managedNix.isNone &&
        (match source with
         | .ledger ledger => ledger.claimant.isSome && ledger.evidencedResults != some true
         | .remote _ => false) do
      throw (IO.userError "retainObservations requires a direct named-sqlite worker with durable launches and a claimant")
  let nix ← absoluteTool config.nix
    (if config.managedNix.isSome then "HYDRA_WORKER_LOCAL_NIX" else "HYDRA_WORKER_NIX")
  let nixStore ← absoluteTool config.nixStore
    (if config.managedNix.isSome then "HYDRA_WORKER_LOCAL_NIX_STORE" else "HYDRA_WORKER_NIX_STORE")
  let profiles ← selections (config.profiles.getD #[]) nixStore
  let scopes ← launchScopes (config.launchScopes.getD #[]) nixStore profiles source config.managedNix.isSome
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
  let work : String → Except String String := fun descriptor =>
    if named then (·.1) <$> Agent.LaunchDescriptor.NamedCapacity.interpret descriptor else pure descriptor
  let selection := Agent.LaunchScope.Preparation.selectWork profiles scopes work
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
  let cache ← if config.recordActivities == some true then do
      unless named && config.managedNix.isNone do
        throw (IO.userError "recordActivities requires a direct named worker")
      let limit := config.activityCacheEntries.getD 32
      if limit == 0 then throw (IO.userError "expected a positive activityCacheEntries")
      some <$> Agent.ActivityCache.openCache limit (fun e => Agent.Grpc.Activities.fits e.handle e.evidence e.rows)
    else do
      if config.activityCacheEntries.isSome then
        throw (IO.userError "activityCacheEntries requires recordActivities")
      pure none
  let withCheck := fun server pinned (authority : Option Agent.Grpc.RouteAuthority) =>
    match config.enableRouteCheck, authority with
    | some true, some route => Agent.Grpc.RouteCheck.register server pinned route
    | _, _ => server
  let ledgerConfig ← match source with
    | .ledger ledger => pure ledger
    | .remote remote =>
      if let some managed := config.managedNix then
        unless managed.retentionDirectory.isSome && !remote.trustDirectSuccess && remote.source == .direct do
          throw (IO.userError "remote managed execution requires retention without warmPool or direct trust")
        let route := remote.route
        let endpoint := remote.endpoint
        let launch := Agent.NixExecutionBoundary.LaunchLedger.remoteNamed route.history route.scope
          route.claimant endpoint.host endpoint.port.toNat endpoint.timeoutMs
        let execution ← Agent.NixExecutionBoundary.openExecution
          ⟨managed.directory, nix, ← absoluteTool managed.systemdRun "HYDRA_WORKER_SYSTEMD_RUN",
            ← detachedWorker, launch⟩ resolve true
        match action with
        | .retained directory file op =>
          return ← remoteNamedResult remote managed execution nix nixStore directory file op
        | .serve bind =>
          let (host, port) ← listenAddress bind
          let worker ← Agent.NamedAuthority.Managed.openWorker endpoint route execution
          let worker ← checkLaunches worker nix scopes work
          let authority : Agent.Grpc.RouteAuthority :=
            ⟨route.observe (Agent.NamedAuthority.Grpc.client endpoint), route.claimant⟩
          let winner := fun (scope : String) (key : Key) => OptionT.run do
            unless scope == route.scope do
              OptionT.lift <| throw (IO.userError "remote worker scope changed")
            match ← OptionT.lift <| Agent.NamedAuthority.Managed.winner endpoint route
                (.dispatch key.request key.generation) with
            | .absent => failure
            | .dispatch op assignment descriptor =>
              return GrantRecovery.Dispatch.mk op route.claimant assignment descriptor
            | _ => OptionT.lift <| throw (IO.userError "unexpected remote dispatch reply")
          let server := Agent.Grpc.registerScopedControl base worker.ledgerIdentity
            (Agent.Grpc.managedControl worker winner) accepts (some authority)
          return ← serveWorker host port true worker (withCheck server worker.ledgerIdentity (some authority))
      let .serve bind := action | throw (IO.userError "retention requires a managed named-sqlite worker")
      let (host, port) ← listenAddress bind
      let call := Agent.NamedAuthority.Grpc.client remote.endpoint
      let worker ← Agent.NamedAuthority.openNix remote.route call nix resolve remote.trustDirectSuccess
        remote.source (cache.map (·.record))
      let worker ← checkLaunches worker nix scopes work
      let authority : Agent.Grpc.RouteAuthority :=
        ⟨remote.route.observe call, remote.route.claimant⟩
      let server := Agent.Grpc.register base worker accepts (some authority)
      let server := withCheck server worker.ledgerIdentity (some authority)
      return ← serveWorker host port false worker (withActivities server cache worker accepts (some authority))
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
    | .retained directory request op =>
      return ← namedResult config ledgerConfig nix nixStore resolve directory request op
  if ledgerConfig.evidencedResults == some true then
    if cache.isSome then throw (IO.userError "recordActivities requires ordinary worker control")
    unless profiles.isEmpty && !scopes.isEmpty do
      throw (IO.userError "evidenced native results require launch scopes without fixed profiles")
    let (ledger, launches, authority) ← openEvidenceLedger ledgerConfig config.managedNix.isSome
    let worker ← configuredWorker ledger (some launches) config.managedNix nix resolve scopes work trust
    let server := Agent.Grpc.registerEvidenced base worker ledger.read nix accepts (some authority)
    serveWorker host port config.managedNix.isSome worker server
  else
    let (ledger, launches, authority) ← openLedger ledgerConfig config.managedNix.isSome
    let retain ← if config.retainObservations == some true then
        some <$> observationRecorder ledger launches ledgerConfig.claimant
      else pure none
    let worker ← configuredWorker ledger launches config.managedNix nix resolve scopes work trust cache retain
    let worker ← if terminal then do
      let some claimant := ledgerConfig.claimant
        | throw (IO.userError "terminalJoinedFailure requires an exact named claimant")
      pure (worker.withTerminalJoinedFailure claimant)
    else pure worker
    let server ← match config.managedNix, launches, authority with
      | some _, some (_, .sqliteNamed sqlite database), some route => do
        let some lineage := ledger.lineage | throw (IO.userError "missing named worker lineage")
        let winner := ResourceReservedSQLite.successfulDispatch sqlite database lineage
        pure <| Agent.Grpc.registerScopedControl base worker.ledgerIdentity
          (Agent.Grpc.managedControl worker winner) accepts (some route)
      | _, _, _ => pure <| Agent.Grpc.register base worker accepts authority
    let server := withCheck server worker.ledgerIdentity authority
    serveWorker host port config.managedNix.isSome worker (withActivities server cache worker accepts authority)

private structure JointConfig where
  database : System.FilePath
  pool : String
  slots : UInt64
  directory : System.FilePath
  retentionDirectory : System.FilePath
  destination : String
  history : String
  scope : String
  boundary : String
  claimant : UInt64
  allowed : Array Agent.NixExecutionBoundary.NamedDemand.Work
  deriving FromJson, ToJson

-- A dedicated listener. It never activates the authority or reconciles
-- unrelated grants, and it never registers the legacy worker methods.
private def serveJoint (file bind : String) : IO Unit := do
  let (host, port) ← listenAddress bind
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let config : JointConfig ← IO.ofExcept (fromJson? json)
  unless toJson config == json && config.database.isAbsolute && !config.pool.isEmpty &&
      config.slots > 0 && !config.allowed.isEmpty && Agent.ReservationScope.valid config.history &&
      Agent.ReservationScope.valid config.scope do throw (IO.userError "invalid joint worker configuration")
  let descriptors ← IO.ofExcept (config.allowed.mapM Agent.NixExecutionBoundary.NamedDemand.encode)
  let sqlite ← absoluteTool none "HYDRA_WORKER_SQLITE"
  let lineage := SQLiteHistory.atIdentity "hydra_reserved_evidenced" config.history sqlite config.database
  let inspect := Agent.ReservationScope.observePinnedSQLite sqlite config.database .evidenced lineage
  unless (← inspect) == (config.history, some config.scope) do
    throw (IO.userError "joint authority history or scope mismatch")
  let boundary ← Agent.ExecutionBoundary.Boundary.reopen config.directory
  unless boundary.name == config.boundary && (← IO.FS.realPath config.directory) == config.directory do
    throw (IO.userError "joint execution boundary mismatch")
  let nix ← absoluteTool none "HYDRA_WORKER_LOCAL_NIX"
  let target : Agent.NixExecutionBoundary.NamedDemand.Local :=
    ⟨⟨config.directory, nix, ← absoluteTool none "HYDRA_WORKER_SYSTEMD_RUN", ← detachedWorker, ()⟩,
      ← absoluteTool none "HYDRA_WORKER_LOCAL_NIX_STORE"⟩
  let (registry, _) ← Store.Retention.openLocal nix target.client config.retentionDirectory
    config.destination "/nix/store"
  unless registry.directory == config.retentionDirectory && registry.directory != config.directory do
    throw (IO.userError "expected a separate canonical retention directory")
  let ledger ← ReservedSQLite.openEvidenceStore sqlite config.database config.pool config.slots
  let some opened := ledger.lineage | throw (IO.userError "missing joint authority lineage")
  unless opened.identity == config.history do throw (IO.userError "joint authority changed")
  let launches ← Agent.Recovery.openEvidenceSQLite sqlite config.database ledger.lineage
  let session ← Agent.NixExecutionBoundary.NamedDemand.openSession target ledger launches
  let installed : Agent.Grpc.Joint.Installed := ⟨session, registry,
    ⟨config.history, config.scope, config.boundary, config.claimant⟩, inspect, descriptors⟩
  installed.verify
  let server := Agent.Grpc.Joint.register (_root_.Grpc.Health.register _root_.Grpc.Server.empty)
    (Agent.Grpc.Joint.policy registry.destination registry.directory.toString) installed.perform
  H2.Server.listen { host, port } (workerHandler server)

private inductive WorkerCommand where
  | checkRoute (file : String)
  | serveJoint (file bind : String)
  | serveNamedAuthority (file bind : String)
  | initManagedNix (directory : String)
  | executeManagedWarmNix (request : String)
  | executeManagedNix (request : String)
  | issueDirect (file directory ingress request receipt destination : String)
  | issueNamed (file directory request receipt destination : String)
  | resumeNamed (file directory destination : String)
  | retainNamed (file directory request : String) (reference : Option String)
  | retainNamedFamily (policy key : String)
  | serveNamedReceiver (config order : String)
  | deliverNamed (config order ack : String) (observeOnly : Bool)
  | reconcileNamed (inventory : String)
  | destination (directory receipt source : String) (action : DestinationAction)
  | serve (file bind : String)
  | buildHelper (command : IO Agent.NixExecutionBoundary.CommandExit)

private def parseArgs (usageText : String) : List String → Except String WorkerCommand
  | ["--check-route", file] => .ok (.checkRoute file)
  | "--check-route" :: _ => Hydra.Cli.failUsage usageText
  | ["--serve-joint", file, bind] => .ok (.serveJoint file bind)
  | "--serve-joint" :: _ => Hydra.Cli.failUsage usageText
  | ["--serve-named-authority", file, bind] => .ok (.serveNamedAuthority file bind)
  | "--serve-named-authority" :: _ => Hydra.Cli.failUsage usageText
  | ["--init-managed-nix", directory] => .ok (.initManagedNix directory)
  | ["--execute-managed-warm-nix", request] => .ok (.executeManagedWarmNix request)
  | ["--execute-managed-nix", request] => .ok (.executeManagedNix request)
  | ["--issue-direct", file, directory, ingress, request, receipt, destination] =>
    .ok (.issueDirect file directory ingress request receipt destination)
  | "--issue-direct" :: _ => Hydra.Cli.failUsage usageText
  | ["--issue-named", file, directory, request, receipt, destination] =>
    .ok (.issueNamed file directory request receipt destination)
  | ["--resume-named", file, directory, destination] =>
    .ok (.resumeNamed file directory destination)
  | "--issue-named" :: _ | "--resume-named" :: _ => Hydra.Cli.failUsage usageText
  | "--retain-named" :: file :: directory :: request :: rest =>
    if rest.length ≤ 1 then .ok (.retainNamed file directory request rest.head?)
    else Hydra.Cli.failUsage usageText
  | "--retain-named" :: _ => Hydra.Cli.failUsage usageText
  | ["--retain-named-family", policy, key] => .ok (.retainNamedFamily policy key)
  | "--retain-named-family" :: _ => Hydra.Cli.failUsage usageText
  | ["--serve-named-receiver", config, order] => .ok (.serveNamedReceiver config order)
  | ["--deliver-named", config, order, ack] => .ok (.deliverNamed config order ack false)
  | ["--reconcile-named", inventory] => .ok (.reconcileNamed inventory)
  | "--reconcile-named" :: _ => Hydra.Cli.failUsage usageText
  | ["--check-named-delivery", config, order, ack] => .ok (.deliverNamed config order ack true)
  | "--serve-named-receiver" :: _ | "--deliver-named" :: _ | "--check-named-delivery" :: _ =>
    Hydra.Cli.failUsage usageText
  | ["--receive-named", directory, cache, receipt, source] =>
    .ok (.destination directory receipt source (.receive cache))
  | ["--observe-received", directory, receipt, source, reference] =>
    .ok (.destination directory receipt source (.observe reference))
  | ["--recheck-received", directory, receipt, source, saved] =>
    .ok (.destination directory receipt source (.recheck saved))
  | "--receive-named" :: _ | "--observe-received" :: _ | "--recheck-received" :: _ =>
    Hydra.Cli.failUsage usageText
  | [file] => .ok (.serve file "127.0.0.1:50070")
  | [file, bind] => .ok (.serve file bind)
  | args =>
    match Agent.NixExecutionBoundary.buildHelper? args with
    | some command => .ok (.buildHelper command)
    | none => Hydra.Cli.failUsage usageText

private def execute : WorkerCommand → IO UInt32
  | .checkRoute file => checkRoute file
  | .serveJoint file bind => serveJoint file bind *> pure 0
  | .serveNamedAuthority file bind => serveNamedAuthority file bind *> pure 0
  | .initManagedNix directory => do
    discard <| Agent.ExecutionBoundary.Boundary.openNew directory
    return 0
  | .executeManagedWarmNix request => do
    match ← Agent.NixExecutionBoundary.executeAdmitted request fun host port timeoutMs =>
        Agent.NamedAuthority.ManagedAdmission.Grpc.client ⟨host, port, timeoutMs⟩ with
    | .completed report => IO.print report *> pure 0
    | .retryPendingRoute => throw (IO.userError "instance-bound admission cannot request a route retry")
  | .executeManagedNix request => do
    let read := fun history scope claimant host (port timeoutMs : Nat) =>
      Agent.NamedAuthority.Managed.read ⟨host, port.toUInt16, timeoutMs⟩ ⟨history, scope, claimant⟩
    match ← Agent.NixExecutionBoundary.executeWithReader request read with
    | .completed report => IO.print report *> pure 0
    | .retryPendingRoute =>
      IO.eprintln "managed Nix launch route is still pending after the observation budget"
      return Agent.NixExecutionBoundary.retryRouteExitStatus
  | .issueDirect file directory ingress request receipt destination =>
    runWorker file (.retained directory destination (.direct ingress request receipt)) *> pure 0
  | .issueNamed file directory request receipt destination =>
    runWorker file (.retained directory destination (.issue (some (request, receipt)))) *> pure 0
  | .resumeNamed file directory destination =>
    runWorker file (.retained directory destination (.issue none)) *> pure 0
  | .retainNamed file directory request reference =>
    runWorker file (.retained directory request (.retain reference)) *> pure 0
  | .retainNamedFamily policy key => do
    let nix ← absoluteTool none "HYDRA_WORKER_LOCAL_NIX"
    let store ← absoluteTool none "HYDRA_WORKER_LOCAL_NIX_STORE"
    let report ← Store.NamedReceipt.Receiver.runFamily nix ⟨store, "local"⟩ policy key
    IO.println report.compress
    return 0
  | .serveNamedReceiver config order => serveReceiver config order *> pure 0
  | .deliverNamed config order ack observeOnly => deliverNamed config order ack observeOnly *> pure 0
  | .reconcileNamed inventory => reconcileNamed inventory
  | .destination directory receipt source action => destination directory receipt source action
  | .serve file bind => runWorker file (.serve bind) *> pure 0
  | .buildHelper command => do
    IO.print (toJson (← command)).compress
    return 0

public def main (args : List String) : IO UInt32 := do
  let program := if (← IO.getEnv "HYDRA_CLI_NAME") == some "hydra-realization-worker" then
      "hydra-realization-worker"
    else "hydra-worker"
  let usageText := usage program
  Hydra.Cli.dispatch usageText (parseArgs usageText) execute args
