module

import Grpc.Health
import HydraCompletionPostgres.Reserved
import HydraDeliveryFiles.NamedDelivery.Command
import HydraDeliveryFiles.NamedDelivery.Issuance
import HydraDeliveryNix.NamedRetention
import HydraDeliveryNix.Store.NamedReceipt.Receiver
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraDeliverySQLite.NamedDelivery.Direct
import HydraDeliverySQLite.NamedDelivery.Registration
import HydraDeliverySQLite.NamedDelivery.Worker
import HydraFoundation.Cli
import HydraNixExecution.NamedAuthority
import HydraNixExecutionRecovery.Boundary
import HydraNixExecutionRecovery.LedgerBootstrap
import HydraStore.NamedReceipt.Handoff
import HydraTransport.Grpc
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRecovery.WorkerInstance
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.NamedAuthority.Grpc
import HydraWorkerRpc.NamedAuthority.Managed
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerServer.Grpc
import HydraWorkerServer.Grpc.Joint
import HydraWorkerServer.Runtime.Server

open Lean Hydra
open Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Agent.NixExecutionBoundary.LedgerBootstrap
open Hydra.Agent.WorkerServer.Runtime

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

private def LedgerConfig.toOptions (c : LedgerConfig) : LedgerOptions :=
  { backend := c.backend, executable := c.executable, database := c.database, pool := c.pool
    slots := c.slots, resourceLimits := c.resourceLimits, claimant := c.claimant
    trustDirectSuccess := c.trustDirectSuccess, terminalJoinedFailure := c.terminalJoinedFailure
    durableLaunches := c.durableLaunches, evidencedResults := c.evidencedResults
    postgres := c.postgres, postgresRoute := c.postgresRoute }

private structure Profile where
  key : String
  originStore : String
  targetStore : String
  storeDir : Option String := none
  derivationPath : String
  outputName : String
  outputPath : Option String := none
  deriving FromJson

private def Profile.toSpec (p : Profile) : ProfileSpec :=
  { key := p.key, originStore := p.originStore, targetStore := p.targetStore
    storeDir := p.storeDir, derivationPath := p.derivationPath
    outputName := p.outputName, outputPath := p.outputPath }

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

private def ScopeConfig.toSpec (s : ScopeConfig) : ScopeSpec :=
  { key := s.key, originStore := s.originStore, targetStore := s.targetStore
    storeDir := s.storeDir, systems := s.systems, derivationCache := s.derivationCache }

private structure ManagedNixConfig where
  directory : System.FilePath
  systemdRun : Option String := none
  /-- Keep a provisional Nix root until the named retention command hands
  protection to the durable registry. Preserve this setting across restarts. -/
  retentionDirectory : Option System.FilePath := none

private def ManagedNixConfig.toOptions (m : ManagedNixConfig) : ManagedOptions :=
  { directory := m.directory, systemdRun := m.systemdRun, retentionDirectory := m.retentionDirectory }

private instance : FromJson ManagedNixConfig where
  fromJson? value := Hydra.Config.decodeStrictObj value
    #["directory", "systemdRun", "retentionDirectory"] fun fields =>
      let retention := (Hydra.Config.optField (α := System.FilePath) fields "retentionDirectory").andThen
        fun optPath => match optPath with
          | none => .ok none
          | some path =>
            Hydra.Config.Validate.ensure
              (path.isAbsolute && !path.toString.contains '\x00' &&
                !path.toString.contains '\n' && !path.toString.contains '\r')
              "expected an absolute managedNix.retentionDirectory" (some path)
      (fun directory systemdRun retentionDirectory =>
          { directory, systemdRun, retentionDirectory }) <$>
        Hydra.Config.field fields "directory" <*>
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

private def listenAddress (bind : String) : IO (String × UInt16) := do
  let [host, portText] := bind.splitOn ":" | throw (IO.userError "expected IPv4 HOST:PORT")
  let some _ := Std.Net.IPv4Addr.ofString host | throw (IO.userError "expected an IPv4 bind address")
  let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
  unless 0 < port && port < UInt16.size do
    throw (IO.userError "expected a port in 1 through 65535")
  return (host, port.toUInt16)

private def endpointFields (fields : Hydra.Config.JsonObj) (defaultTimeout : Option Nat := none)
    (maxTimeout : Option Nat := none) (msg : String) :
    Hydra.Config.Validate String Transport.Grpc.Endpoint :=
  let timeout := match defaultTimeout with
    | some d => Hydra.Config.fieldD (α := Nat) fields "timeoutMs" d
    | none => Hydra.Config.field (α := Nat) fields "timeoutMs"
  ((fun h p t => (h, p, t)) <$>
      Hydra.Config.field (α := String) fields "host" <*>
      Hydra.Config.field (α := Nat) fields "port" <*>
      timeout).andThen fun (host, port, timeoutMs) =>
    Hydra.Config.Validate.ensure
      (!host.isEmpty && !host.toList.any (fun c => c.toNat ≤ 32 || c.toNat == 127) &&
        0 < port && port < UInt16.size && 0 < timeoutMs && maxTimeout.all (timeoutMs ≤ ·))
      msg ⟨host, port.toUInt16, timeoutMs⟩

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
  let (endpoint, claimant, route) ← Hydra.Cli.readJsonWith file fun json =>
    Hydra.Config.decodeStrictObj json
      #["host", "port", "timeoutMs", "history", "scope", "claimant"] fun fields =>
        let ep := endpointFields fields none (some 60000)
          "expected a worker host, port in 1 through 65535 and timeoutMs in 1 through 60000"
        let claimantRoute :=
          (Hydra.Config.field (α := String) fields "claimant").andThen fun claimant =>
            match claimant.toNat? with
            | none => .fail "expected a decimal claimant"
            | some id =>
              (Hydra.Config.Validate.guard (toString id.toUInt64 == claimant)
                "expected a canonical UInt64 claimant") *>
              ((claimant, ·) <$> namedRouteFields fields id.toUInt64)
        (fun e (c, r) => (e, c, r)) <$> ep <*> claimantRoute
  let responded ← Agent.Grpc.RouteCheck.client endpoint route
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
  Hydra.Config.decodeStrictObj json #["namedAuthority", "managedNix", "nix", "nixStore",
    "profiles", "launchScopes", "footprintScope", "enableRouteCheck", "recordActivities",
    "activityCacheEntries", "retainObservations"] fun top =>
      Hydra.Config.fieldWith top "namedAuthority" fun raw =>
        (Hydra.Config.onlyFieldsJson raw #["host", "port", "timeoutMs", "history",
          "scope", "claimant", "trustDirectSuccess", "warmPool"]).andThen fun fields =>
            let route := (Hydra.Config.field (α := UInt64) fields "claimant").andThen
              (namedRouteFields fields)
            let ep := endpointFields fields (some 10000) none
              "expected a named authority host, port in 1 through 65535 and positive timeoutMs"
            let source := (Hydra.Config.fieldD fields "warmPool" false).andThen fun warm =>
              Hydra.Config.Validate.ofExcept (claimSource warm presented)
            (fun r e trust src => ⟨r, e, trust, src⟩) <$>
              route <*> ep <*> Hydra.Config.fieldD fields "trustDirectSuccess" false <*> source

private def RouteReader.toAuthority (r : RouteReader) : Agent.Grpc.RouteAuthority :=
  ⟨r.read, r.claimant⟩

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
    let config ← Hydra.Cli.parseJsonFile ingress
    let (q, offers, evidence) ← Controller.NamedDelivery.SQLite.Direct.registration sqlite database config
      ⟨name, id.history, id.scope, token, r.request, r.generation, r.operation, r.assignment,
        ← IO.ofExcept (Json.parse build), "", receiver, directory⟩
    unless q.grant.operation == r.operation && toString q.grant.assignment == r.assignment do
      throw (IO.userError "direct registration differs from requested grant")
    return .approved q.grant.assignment q.grant.chargeHeld
      (offers.map fun o => (o.operation, o.claimant, o.descriptor)) evidence.compress

private def attachNamedAuthority (sqlite database : System.FilePath) (pool : String)
    (limits : Array ResourceReservation.Limit) (history scope : String)
    (inspect : IO (String × Option String)) :
    IO (ReservedStore × Agent.Recovery.Journal UInt64 UInt64 String ×
      Controller.NamedRealizationConsumer.Ledger ⟨"hydra_resource_reserved", history, scope⟩) := do
  let id : Controller.NamedRealizationConsumer.Identity := ⟨"hydra_resource_reserved", history, scope⟩
  let lineage := SQLiteHistory.atIdentity id.domain id.history sqlite database
  let store ← ResourceReservedSQLite.openPinnedStore sqlite database pool limits lineage
  let journal ← Agent.Recovery.openNamedSQLite sqlite database (some lineage) (some scope)
  let authority ← Controller.NamedRealizationConsumer.attach id store journal inspect
  return (store.authority, journal, authority)

-- Only this process opens the queue's existing ledger. Never provision a
-- fresh route or follow a replaced database on behalf of a remote worker.
private def serveNamedAuthority (file bind : String) : IO Unit := do
  let (host, port) ← listenAddress bind
  let (warm, ledger, route, managedTarget) ← Hydra.Cli.readJsonWith file fun json =>
    Hydra.Config.decodeStrictObj json
      #["ledger", "history", "scope", "warmPool", "managedIngress", "destination"] fun fields =>
        let ledgerCheck := Hydra.Config.fieldWith fields "ledger" fun raw =>
          Hydra.Config.onlyFieldsJson raw #["backend", "executable", "database", "pool",
            "resourceLimits", "claimant", "durableLaunches"] *>
          Hydra.Config.Validate.ofExcept (fromJson? (α := LedgerConfig) raw)
        let routeCheck := ledgerCheck.andThen fun ledger =>
          if ledger.backend == some "named-sqlite" && ledger.durableLaunches == some true then
            match ledger.claimant, ledger.resourceLimits with
            | some claimant, some _ => (namedRouteFields fields claimant).map (ledger, ·)
            | none, _ => .fail "configure the named worker claimant"
            | _, none => .fail "configure named resourceLimits"
          else .fail "authority requires named-sqlite with durableLaunches"
        let managedCheck :=
          if fields.contains "managedIngress" || fields.contains "destination" then
            (fun i t => some (i, t)) <$> Hydra.Config.field fields "managedIngress" <*>
              Hydra.Config.field fields "destination"
          else .ok none
        (fun warm (ledger, route) managed => (warm, ledger, route, managed)) <$>
          Hydra.Config.fieldD fields "warmPool" false <*> routeCheck <*> managedCheck
  let (limits, claimant, sqlite, database) ← namedSqliteConfig ledger.toOptions
  let lineage := SQLiteHistory.atIdentity "hydra_resource_reserved" route.history sqlite database
  let inspect ← checkPinnedSQLite sqlite database .named route.history route.scope
    "named authority history or scope mismatch"
  if let some (ingress, target) := managedTarget then
    unless !warm do throw (IO.userError "warmPool does not support managed execution")
    unless ingress.isAbsolute do throw (IO.userError "expected an absolute managed ingress configuration")
    let (store, journal, authority) ← attachNamedAuthority sqlite database ledger.pool limits
      route.history route.scope inspect
    return ← Agent.NamedAuthority.Managed.serve host port route authority.verify store journal
      (lookupManaged authority sqlite database ingress lineage claimant target)
  let store ← ResourceReservedSQLite.openPinnedStore sqlite database ledger.pool limits lineage
  let journal ← Agent.Recovery.openDirectNamedSQLite sqlite database lineage route.scope
    (if warm then some claimant else none)
  Agent.NamedAuthority.Grpc.serve host port (Agent.NamedAuthority.serve route inspect store.authority journal)

private inductive WorkerSource where
  | ledger (config : LedgerConfig)
  | remote (config : RemoteConfig)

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

private def runDirect (file : System.FilePath) (selected : Controller.NamedDelivery.Direct.Request)
    (receipt : System.FilePath) (readers : Controller.NamedDelivery.Direct.Readers) : IO Unit := do
  let original ← Hydra.Cli.parseJsonFile receipt
  Controller.NamedDelivery.Direct.run file selected original readers

private def remoteNamedResult (remote : RemoteConfig) (managed : ManagedNixConfig)
    (execution : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle)
    (nix nixStore directory file : System.FilePath) (action : RetentionAction) : IO Unit := do
  unless managed.retentionDirectory == some directory do
    throw (IO.userError "registry must match managedNix.retentionDirectory")
  let route := remote.route
  let query := Agent.NamedAuthority.Managed.winner remote.endpoint route
  let some lineage := (route.journal (Agent.NamedAuthority.Grpc.client remote.endpoint)).lineage
    | throw (IO.userError "missing remote ledger lineage")
  let registry ← openLocalRetention nix nixStore directory "local"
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
    let retained ← Controller.NamedRetention.retainRemote target
      ⟨target, ⟨⟨boundary, occurrence⟩, evidence⟩⟩ lineage execution registry
      managed.directory (reference.map String.toUTF8)
    return (descriptor, assignment, ← IO.ofExcept (Store.NamedReceipt.encode retained))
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
    runDirect file selected receipt {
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

private def namedResult (config : Config) (ledger : LedgerConfig) (nix nixStore : System.FilePath)
    (resolve : String → IO NixSelection) (directory file : System.FilePath)
    (action : RetentionAction) : IO Unit := do
  let (limits, claimant, sqlite, database) ← namedSqliteConfig ledger.toOptions
  unless ledger.evidencedResults != some true && directory.isAbsolute do
    throw (IO.userError "retention requires a managed named-sqlite worker and absolute registry directory")
  let some managed := config.managedNix | throw (IO.userError "retention requires managedNix")
  if let some registered := managed.retentionDirectory then
    unless registered == directory do
      throw (IO.userError "registry must match managedNix.retentionDirectory")
  let inspect := Agent.ReservationScope.observeSQLite sqlite database .named
  let pinnedIdentity := fun history scope => do
    unless (← inspect) == (history, some scope) do
      throw (IO.userError "named retention ledger history or worker scope changed")
    return (⟨"hydra_resource_reserved", history, scope⟩ : Controller.NamedRealizationConsumer.Identity)
  let openSource := fun (id : Controller.NamedRealizationConsumer.Identity) => do
    let (_, _, authority) ← attachNamedAuthority sqlite database ledger.pool limits id.history id.scope inspect
    return (authority, ← openManagedExecution managed.toOptions nix (.sqliteNamed sqlite database) resolve,
      ← openLocalRetention nix nixStore directory "local")
  match action with
  | .retain reference =>
    let request : RetentionRequest ← Controller.NamedDelivery.Command.readExact file
    let id ← pinnedIdentity request.history request.scope
    let lineage := SQLiteHistory.atIdentity id.domain id.history sqlite database
    let grant ← ResourceReservedSQLite.recordedGrant sqlite database
      ⟨request.request, request.generation⟩ request.operation lineage
    unless grant.call.request.claimant == claimant && toString grant.assignment == request.assignment do
      throw (IO.userError "named retention grant claimant or assignment mismatch")
    let (authority, boundary, registry) ← openSource id
    let retained ← Controller.NamedRetention.retain authority boundary registry grant.call
      (reference.map String.toUTF8) (if managed.retentionDirectory.isSome then some managed.directory else none)
    IO.println (← IO.ofExcept (Store.NamedReceipt.encode retained)).compress
  | .direct ingress request receipt =>
    let config ← Hydra.Cli.parseJsonFile ingress
    let selected : Controller.NamedDelivery.Direct.Request ← Controller.NamedDelivery.Command.readExact request
    runDirect file selected receipt {
      registration := Controller.NamedDelivery.SQLite.Direct.registration sqlite database config
      worker := fun r => do
        let id ← pinnedIdentity r.history r.scope
        let (authority, boundary, registry) ← openSource id
        Controller.NamedDelivery.SQLite.Worker.read sqlite database claimant
          authority boundary registry ⟨r.request, r.generation⟩ r.source }
  | .issue inputs =>
    let supplied ← inputs.mapM fun (request, receipt) => do
      pure (← (Controller.NamedDelivery.Command.readExact request : IO Controller.NamedDelivery.Issuance.Request),
        ← Hydra.Cli.parseJsonFile receipt)
    Controller.NamedDelivery.Issuance.run file supplied fun request invocation => do
      let id ← pinnedIdentity request.history request.scope
      let sel := request.selection
      let read := Controller.NamedDelivery.SQLite.Registration.read sqlite sel.registrations database
        id.history id.scope limits sel.project sel.jobset sel.trigger invocation sel.job sel.output
      return ⟨read, fun key => do
        let (authority, boundary, registry) ← openSource id
        Controller.NamedDelivery.SQLite.Worker.read sqlite database claimant
          authority boundary registry key request.source⟩

private inductive DestinationAction where
  | receive (selector : String)
  | observe (reference : String)
  | recheck (saved : System.FilePath)

private def destination (directory file : System.FilePath) (source : String)
    (action : DestinationAction) : IO UInt32 := do
  let claim ← IO.ofExcept (Store.NamedReceipt.decode (← Hydra.Cli.parseJsonFile file) source)
  let (nix, nixStore) ← nixTools
  let registry ← openLocalRetention nix nixStore directory claim.destination
  let result ← match action with
    | .receive selector => Store.NamedReceipt.receive claim registry (← binaryCache nixStore "CACHE" selector)
    | .observe reference => Store.NamedReceipt.observe claim registry reference
    | .recheck saved => Store.NamedReceipt.Handoff.recheck claim registry (← Hydra.Cli.parseJsonFile saved)
  IO.println (← IO.ofExcept (Store.NamedReceipt.encode result.retained)).compress
  return 0

private def serveReceiver (file orderFile : System.FilePath) : IO Unit := do
  let (config, order) ← Controller.NamedDelivery.Command.listener file orderFile
  let claim ← IO.ofExcept order.check
  let (nix, nixStore) ← nixTools
  let client : Store.Nix.Client := ⟨nixStore, "local"⟩
  let call ← if config.resumeOnly? == some true then do
    let directory := System.FilePath.mk config.directory
    unless directory.isAbsolute && (← directory.isDir) do
      throw (IO.userError "expected the existing receiving registry")
    unless (← IO.FS.realPath directory) == directory &&
        (← Controller.NamedDelivery.Command.regular (directory / ".lock")) do
      throw (IO.userError "expected the existing receiving registry")
    Store.NamedReceipt.Receiver.resumeOnly order (← openLocalRetention nix nixStore directory claim.destination)
  else do
    let transfer ← config.transfer nix client (binaryCache nixStore "cache")
    Store.NamedReceipt.Receiver.openCallWith order
      (← openLocalRetention nix nixStore config.directory claim.destination) transfer
  Controller.NamedDelivery.Grpc.serve config.host config.port.toUInt16 config.maxBytes call

private def deliveryCall (config : Controller.NamedDelivery.Command.Sender) :
    Controller.NamedDelivery.Call :=
  Controller.NamedDelivery.Grpc.client
    ⟨config.host, config.port.toUInt16, config.deadlineMs⟩ config.maxBytes

private def deliveryPublish (config : Controller.NamedDelivery.Command.Sender) :
    Controller.NamedDelivery.Publish := fun selected => do
  let (nix, nixStore) ← nixTools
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
        (match source with | .ledger l => l.claimant.isSome && l.evidencedResults != some true | .remote _ => false) do
      throw (IO.userError "retainObservations requires a direct named-sqlite worker with durable launches and a claimant")
  let (nix, nixStore) ← nixTools config.nix config.nixStore config.managedNix.isSome
  let profiles ← selections ((config.profiles.getD #[]).map (·.toSpec)) nixStore
  let isRemote := match source with | .remote _ => true | .ledger _ => false
  let scopes ← launchScopes ((config.launchScopes.getD #[]).map (·.toSpec)) nixStore profiles isRemote config.managedNix.isSome
  unless scopes.isEmpty || durable do throw (IO.userError "dynamic Nix launch scopes require a durable worker ledger")
  if config.managedNix.isSome then
    unless durable do throw (IO.userError "managed Nix execution requires a durable worker ledger")
    for (_, selection) in profiles do
      unless Agent.NixExecutionBoundary.supports selection do
        throw (IO.userError "managed Nix profiles require a prepared local store")
    for (_, provisioned) in scopes do
      let scope := provisioned.launch
      unless scope.origin.store == "local" && scope.target.store == "local" && scope.storeDir == ("/nix/store" : System.FilePath) do
        throw (IO.userError "managed Nix launch scopes require a prepared local store")
  let work : String → Except String String := fun descriptor =>
    if named then (·.1) <$> Agent.LaunchDescriptor.NamedCapacity.interpret descriptor else pure descriptor
  let selection := Agent.LaunchScope.Preparation.selectWork profiles scopes work
  let resolve := fun descriptor => do
    let some selected := selection descriptor | throw (IO.userError "worker profile or expected selection did not match")
    return selected
  let base := _root_.Grpc.Health.register _root_.Grpc.Server.empty
  let base ← match config.footprintScope with
    | none => pure base
    | some identity => do
      let claimant := match source with | .ledger l => l.claimant | .remote r => some r.route.claimant
      let some principal := claimant | throw (IO.userError "footprintScope requires a named claimant")
      unless named do throw (IO.userError "footprintScope requires a named authority")
      withFootprint base identity principal nix scopes
  let accepts := fun descriptor => (selection descriptor).isSome
  let cache ← if config.recordActivities == some true then do
      unless named && config.managedNix.isNone do throw (IO.userError "recordActivities requires a direct named worker")
      let limit := config.activityCacheEntries.getD 32
      if limit == 0 then throw (IO.userError "expected a positive activityCacheEntries")
      some <$> Agent.ActivityCache.openCache limit (fun e => Agent.Grpc.Activities.fits e.handle e.evidence e.rows)
    else do
      if config.activityCacheEntries.isSome then throw (IO.userError "activityCacheEntries requires recordActivities")
      pure none
  let managedOpts := config.managedNix.map (·.toOptions)
  let ledgerConfig ← match source with
    | .ledger ledger => pure ledger
    | .remote remote =>
      let route := remote.route
      let endpoint := remote.endpoint
      let serveRemote := fun host port managed worker buildServer => do
        let worker ← checkLaunches worker nix scopes work
        let authority : Agent.Grpc.RouteAuthority :=
          ⟨route.observe (Agent.NamedAuthority.Grpc.client endpoint), route.claimant⟩
        serveWorker host port managed worker
          (finishServer (buildServer worker authority) config.enableRouteCheck cache worker accepts (some authority))
      if let some managed := config.managedNix then
        unless managed.retentionDirectory.isSome && !remote.trustDirectSuccess && remote.source == .direct do
          throw (IO.userError "remote managed execution requires retention without warmPool or direct trust")
        let launch := Agent.NixExecutionBoundary.LaunchLedger.remoteNamed route.history route.scope
          route.claimant endpoint.host endpoint.port.toNat endpoint.timeoutMs
        let execution ← openManagedExecution managed.toOptions nix launch resolve true
        match action with
        | .retained directory file op =>
          return ← remoteNamedResult remote managed execution nix nixStore directory file op
        | .serve bind =>
          let (host, port) ← listenAddress bind
          let winner := fun (scope : String) (key : Key) => OptionT.run do
            unless scope == route.scope do OptionT.lift <| throw (IO.userError "remote worker scope changed")
            match ← OptionT.lift <| Agent.NamedAuthority.Managed.winner endpoint route (.dispatch key.request key.generation) with
            | .absent => failure
            | .dispatch op assignment descriptor => return GrantRecovery.Dispatch.mk op route.claimant assignment descriptor
            | _ => OptionT.lift <| throw (IO.userError "unexpected remote dispatch reply")
          return ← serveRemote host port true (← Agent.NamedAuthority.Managed.openWorker endpoint route execution)
            fun worker authority => Agent.Grpc.registerScopedControl base worker.ledgerIdentity
              (Agent.Grpc.managedControl worker winner) accepts (some authority)
      let .serve bind := action | throw (IO.userError "retention requires a managed named-sqlite worker")
      let (host, port) ← listenAddress bind
      let worker ← Agent.NamedAuthority.openNix route (Agent.NamedAuthority.Grpc.client endpoint) nix
        resolve remote.trustDirectSuccess remote.source (cache.map (·.record))
      return ← serveRemote host port false worker fun worker authority =>
        Agent.Grpc.register base worker accepts (some authority)
  if config.managedNix.any (·.retentionDirectory.isSome) && !named then
    throw (IO.userError "managedNix.retentionDirectory requires a named-sqlite worker")
  let trust := ledgerConfig.trustDirectSuccess.getD false
  let terminal := ledgerConfig.terminalJoinedFailure.getD false
  if terminal && !(named && config.managedNix.isSome) then
    throw (IO.userError "terminalJoinedFailure requires a named-sqlite worker with managedNix")
  unless named || (ledgerConfig.resourceLimits.isNone && ledgerConfig.claimant.isNone && !trust) do
    throw (IO.userError "named worker options require ledger.backend named-sqlite")
  if trust && config.managedNix.isSome then throw (IO.userError "managed Nix requires independent quiescence evidence")
  let (host, port) ← match action with
    | .serve bind => listenAddress bind
    | .retained directory request op => return ← namedResult config ledgerConfig nix nixStore resolve directory request op
  if ledgerConfig.evidencedResults == some true then
    if cache.isSome then throw (IO.userError "recordActivities requires ordinary worker control")
    unless profiles.isEmpty && !scopes.isEmpty do
      throw (IO.userError "evidenced native results require launch scopes without fixed profiles")
    let (ledger, launches, reader) ← openEvidenceLedger ledgerConfig.toOptions config.managedNix.isSome
    let worker ← configuredWorker ledger (some launches) managedOpts nix resolve scopes work trust
    serveWorker host port config.managedNix.isSome worker
      (Agent.Grpc.registerEvidenced base worker ledger.read nix accepts (some (RouteReader.toAuthority reader)))
  else
    let (ledger, launches, reader?) ← openLedger ledgerConfig.toOptions config.managedNix.isSome
      (fun exe pool slots => ReservedPostgres.openWith (Hydra.Sql.Postgres.transactionOn { cmd := exe.toString }) pool slots)
    let authority := reader?.map RouteReader.toAuthority
    let retain ← if config.retainObservations == some true then
        let some (_, .sqliteNamed sqlite database) := launches
          | throw (IO.userError "missing named launch journal")
        some <$> observationRecorder sqlite database ledger.lineage ledgerConfig.claimant
      else pure none
    let worker ← configuredWorker ledger launches managedOpts nix resolve scopes work trust cache retain
    let worker ← if terminal then do
        let some claimant := ledgerConfig.claimant | throw (IO.userError "terminalJoinedFailure requires an exact named claimant")
        pure (worker.withTerminalJoinedFailure claimant)
      else pure worker
    let server ← match config.managedNix, launches, authority with
      | some _, some (_, .sqliteNamed sqlite database), some route => do
        let some lineage := ledger.lineage | throw (IO.userError "missing named worker lineage")
        pure <| Agent.Grpc.registerScopedControl base worker.ledgerIdentity
          (Agent.Grpc.managedControl worker (ResourceReservedSQLite.successfulDispatch sqlite database lineage)) accepts (some route)
      | _, _, _ => pure <| Agent.Grpc.register base worker accepts authority
    serveWorker host port config.managedNix.isSome worker
      (finishServer server config.enableRouteCheck cache worker accepts authority)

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
  let config : JointConfig ← Controller.NamedDelivery.Command.readExact file
  unless config.database.isAbsolute && !config.pool.isEmpty &&
      config.slots > 0 && !config.allowed.isEmpty && Agent.ReservationScope.valid config.history &&
      Agent.ReservationScope.valid config.scope do throw (IO.userError "invalid joint worker configuration")
  let descriptors ← IO.ofExcept (config.allowed.mapM Agent.NixExecutionBoundary.NamedDemand.encode)
  let sqlite ← absoluteTool none "HYDRA_WORKER_SQLITE"
  let inspect ← checkPinnedSQLite sqlite config.database .evidenced config.history config.scope
    "joint authority history or scope mismatch"
  let boundary ← Agent.ExecutionBoundary.Boundary.reopen config.directory
  unless boundary.name == config.boundary && (← IO.FS.realPath config.directory) == config.directory do
    throw (IO.userError "joint execution boundary mismatch")
  let (nix, nixStore) ← nixTools
  let target : Agent.NixExecutionBoundary.NamedDemand.Local :=
    ⟨⟨config.directory, nix, ← absoluteTool none "HYDRA_WORKER_SYSTEMD_RUN", ← detachedWorker, ()⟩,
      nixStore⟩
  let registry ← openLocalRetention nix nixStore config.retentionDirectory config.destination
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

private def parseCommand (usageText : String) (args : List String) : Except String (IO UInt32) :=
  let ok0 (x : IO Unit) : Except String (IO UInt32) := .ok (x *> pure 0)
  let runManaged := fun action onRetry => .ok do
    match ← action with | .completed report => IO.print report *> pure 0 | .retryPendingRoute => onRetry
  match args with
  | ["--check-route", file] => .ok (checkRoute file)
  | ["--serve-joint", file, bind] => ok0 (serveJoint file bind)
  | ["--serve-named-authority", file, bind] => ok0 (serveNamedAuthority file bind)
  | ["--init-managed-nix", directory] => ok0 (discard <| Agent.ExecutionBoundary.Boundary.openNew directory)
  | ["--execute-managed-warm-nix", request] =>
    runManaged (Agent.NixExecutionBoundary.executeAdmitted request fun host port timeoutMs =>
        Agent.NamedAuthority.ManagedAdmission.Grpc.client ⟨host, port, timeoutMs⟩)
      (throw (IO.userError "instance-bound admission cannot request a route retry"))
  | ["--execute-managed-nix", request] =>
    runManaged (Agent.NixExecutionBoundary.executeWithReader request fun history scope claimant host port timeoutMs =>
        Agent.NamedAuthority.Managed.read ⟨host, port.toUInt16, timeoutMs⟩ ⟨history, scope, claimant⟩)
      (IO.eprintln "managed Nix launch route is still pending after the observation budget" *>
        pure Agent.NixExecutionBoundary.retryRouteExitStatus)
  | ["--issue-direct", file, directory, ingress, request, receipt, destination] =>
    ok0 (runWorker file (.retained directory destination (.direct ingress request receipt)))
  | ["--issue-named", file, directory, request, receipt, destination] =>
    ok0 (runWorker file (.retained directory destination (.issue (some (request, receipt)))))
  | ["--resume-named", file, directory, destination] =>
    ok0 (runWorker file (.retained directory destination (.issue none)))
  | "--retain-named" :: file :: directory :: request :: rest =>
    if rest.length ≤ 1 then ok0 (runWorker file (.retained directory request (.retain rest.head?)))
    else Hydra.Cli.failUsage usageText
  | ["--retain-named-family", policy, key] => .ok do
    let (nix, nixStore) ← nixTools
    let report ← Store.NamedReceipt.Receiver.runFamily nix ⟨nixStore, "local"⟩ policy key
    IO.println report.compress; return 0
  | ["--serve-named-receiver", config, order] => ok0 (serveReceiver config order)
  | ["--deliver-named", config, order, ack] => ok0 (deliverNamed config order ack false)
  | ["--reconcile-named", inventory] => .ok (reconcileNamed inventory)
  | ["--check-named-delivery", config, order, ack] => ok0 (deliverNamed config order ack true)
  | ["--receive-named", directory, cache, receipt, source] =>
    .ok (destination directory receipt source (.receive cache))
  | ["--observe-received", directory, receipt, source, reference] =>
    .ok (destination directory receipt source (.observe reference))
  | ["--recheck-received", directory, receipt, source, saved] =>
    .ok (destination directory receipt source (.recheck saved))
  | _ =>
    if let some command := Agent.NixExecutionBoundary.buildHelper? args then
      .ok (command >>= fun out => IO.print (toJson out).compress *> pure 0)
    else match args with
      | [file] | [file, _] =>
        if file.startsWith "--" then Hydra.Cli.failUsage usageText
        else ok0 (runWorker file (.serve (args[1]?.getD "127.0.0.1:50070")))
      | _ => Hydra.Cli.failUsage usageText

public def main (args : List String) : IO UInt32 := do
  let program := if (← IO.getEnv "HYDRA_CLI_NAME") == some "hydra-realization-worker" then
      "hydra-realization-worker" else "hydra-worker"
  Hydra.Cli.dispatch (usage program) (parseCommand (usage program)) (fun act =>
    try act
    finally
      try Hydra.Sql.Postgres.closePool
      finally Hydra.Sql.SQLite.closePool) args
