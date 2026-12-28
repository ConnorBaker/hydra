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
import HydraFoundationIo.ServiceCli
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
import HydraWorkerServer.Runtime.Entry

open Lean Hydra
open Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Agent.NixExecutionBoundary.LedgerBootstrap
open Hydra.Agent.WorkerServer.Runtime

private instance : FromJson LedgerOptions where
  fromJson? value := Hydra.Config.decodeObj value fun f =>
    (fun backend executable database pool slots resourceLimits claimant trustDirectSuccess
        terminalJoinedFailure durableLaunches evidencedResults postgres postgresRoute =>
      { backend, executable, database, pool, slots, resourceLimits, claimant, trustDirectSuccess,
        terminalJoinedFailure, durableLaunches, evidencedResults, postgres, postgresRoute }) <$>
      Hydra.Config.optField f "backend" <*> Hydra.Config.optField f "executable" <*>
      Hydra.Config.optField f "database" <*> Hydra.Config.field f "pool" <*>
      Hydra.Config.optField f "slots" <*> Hydra.Config.optField f "resourceLimits" <*>
      Hydra.Config.optField f "claimant" <*> Hydra.Config.optField f "trustDirectSuccess" <*>
      Hydra.Config.optField f "terminalJoinedFailure" <*> Hydra.Config.optField f "durableLaunches" <*>
      Hydra.Config.optField f "evidencedResults" <*> Hydra.Config.optField f "postgres" <*>
      Hydra.Config.optField f "postgresRoute"

private instance : FromJson ManagedOptions where
  fromJson? value :=
    let schema : Hydra.Config.SchemaObj ManagedOptions :=
      (fun directory systemdRun retentionDirectory => { directory, systemdRun, retentionDirectory }) <$>
        Hydra.Config.SchemaObj.field "directory" <*> Hydra.Config.SchemaObj.optField "systemdRun" <*>
        Hydra.Config.SchemaObj.optFieldWith "retentionDirectory" fun raw =>
          (Hydra.Config.Validate.ofExcept (fromJson? (α := System.FilePath) raw)).andThen fun path =>
            Hydra.Config.Validate.ensure (Hydra.Config.isSafeAbsolutePath path (allowNewlines := false))
              "expected an absolute managedNix.retentionDirectory" path
    schema.decode value

private structure Config where
  nix : Option String := none
  nixStore : Option String := none
  profiles : Option (Array ProfileSpec) := none
  launchScopes : Option (Array ScopeSpec) := none
  footprintScope : Option String := none
  enableRouteCheck : Option Bool := none
  recordActivities : Option Bool := none
  retainObservations : Option Bool := none
  activityCacheEntries : Option Nat := none
  managedNix : Option ManagedOptions := none
  deriving FromJson

private def Config.toWorkerConfig (c : Config) : WorkerConfig :=
  ⟨c.nix, c.nixStore, c.profiles, c.launchScopes, c.footprintScope,
    c.enableRouteCheck, c.recordActivities, c.retainObservations, c.activityCacheEntries⟩

private def RouteReader.toAuthority (r : RouteReader) : Agent.Grpc.RouteAuthority := ⟨r.read, r.claimant⟩

private def lookupManaged {id : Controller.NamedRealizationConsumer.Identity}
    (authority : Controller.NamedRealizationConsumer.Ledger id)
    (sqlite database ingress : System.FilePath) (lineage : LedgerLineage) (claimant : UInt64)
    (target : Controller.NamedDelivery.Issue.Target) (query : Agent.NamedAuthority.Managed.Query) :
    IO Agent.NamedAuthority.Managed.Answer := do
  match query with
  | .dispatch request generation =>
    let some d ← ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope ⟨request, generation⟩ | return .absent
    unless d.claimant == claimant do return .absent
    return .dispatch d.operation d.assignment d.descriptor
  | .retired r =>
    let key : Key := ⟨r.request, r.generation⟩
    let some d ← ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope key
      | throw (IO.userError "missing successful managed dispatch")
    unless d.claimant == claimant && d.operation == r.operation && toString d.assignment == r.assignment do
      throw (IO.userError "managed dispatch differs from the requested winner")
    let retired ← Controller.NamedRetention.readRetired authority ⟨key, r.operation, ⟨claimant, none, d.descriptor⟩⟩
    unless retired.target.assignment == d.assignment do throw (IO.userError "managed terminal assignment changed")
    return .retired d.descriptor d.assignment retired.quiet.identity.boundary retired.quiet.identity.occurrence retired.quiet.evidence
  | .approved r name token build receiver directory =>
    unless receiver == target.receiver && directory == target.directory do throw (IO.userError "managed publication route changed")
    let config ← Hydra.Cli.parseJsonFile ingress
    let (q, offers, evidence) ← Controller.NamedDelivery.SQLite.Direct.registration sqlite database config
      ⟨name, id.history, id.scope, token, r.request, r.generation, r.operation, r.assignment, ← IO.ofExcept (Json.parse build), "", receiver, directory⟩
    unless q.grant.operation == r.operation && toString q.grant.assignment == r.assignment do
      throw (IO.userError "direct registration differs from requested grant")
    return .approved q.grant.assignment q.grant.chargeHeld (offers.map fun o => (o.operation, o.claimant, o.descriptor)) evidence.compress

private def attachNamedAuthority (sqlite database : System.FilePath) (pool : String)
    (limits : Array ResourceReservation.Limit) (history scope : String) (inspect : IO (String × Option String)) :
    IO (ReservedStore × Agent.Recovery.Journal UInt64 UInt64 String ×
      Controller.NamedRealizationConsumer.Ledger ⟨"hydra_resource_reserved", history, scope⟩) := do
  let id : Controller.NamedRealizationConsumer.Identity := ⟨"hydra_resource_reserved", history, scope⟩
  let lineage := SQLiteHistory.atIdentity id.domain id.history sqlite database
  let store ← ResourceReservedSQLite.openPinnedStore sqlite database pool limits lineage
  let journal ← Agent.Recovery.openNamedSQLite sqlite database (some lineage) (some scope)
  return (store.authority, journal, ← Controller.NamedRealizationConsumer.attach id store journal inspect)

private def serveNamedAuthority (file bind : String) : IO Unit := do
  let (host, port) ← listenAddress bind
  let (warm, ledger, route, managedTarget) ← Hydra.Cli.readJsonWith file fun json =>
    Hydra.Config.decodeStrictObj json #["ledger", "history", "scope", "warmPool", "managedIngress", "destination"] fun fields =>
      let ledgerCheck := Hydra.Config.fieldWith fields "ledger" fun raw =>
        Hydra.Config.onlyFieldsJson raw #["backend", "executable", "database", "pool", "resourceLimits", "claimant", "durableLaunches"] *>
        Hydra.Config.Validate.ofExcept (fromJson? (α := LedgerOptions) raw)
      let routeCheck := ledgerCheck.andThen fun l =>
        if l.backend == some "named-sqlite" && l.durableLaunches == some true then
          match l.claimant, l.resourceLimits with
          | some c, some _ => (namedRouteFields fields c).map (l, ·)
          | none, _ => .fail "configure the named worker claimant"
          | _, none => .fail "configure named resourceLimits"
        else .fail "authority requires named-sqlite with durableLaunches"
      let managedCheck := if fields.contains "managedIngress" || fields.contains "destination" then
          (fun i t => some (i, t)) <$> Hydra.Config.field fields "managedIngress" <*> Hydra.Config.field fields "destination"
        else .ok none
      (fun w (l, r) m => (w, l, r, m)) <$> Hydra.Config.fieldD fields "warmPool" false <*> routeCheck <*> managedCheck
  let (limits, claimant, sqlite, database) ← namedSqliteConfig ledger
  let lineage := SQLiteHistory.atIdentity "hydra_resource_reserved" route.history sqlite database
  let inspect ← checkPinnedSQLite sqlite database .named route.history route.scope "named authority history or scope mismatch"
  if let some (ingress, target) := managedTarget then
    unless !warm do throw (IO.userError "warmPool does not support managed execution")
    unless ingress.isAbsolute do throw (IO.userError "expected an absolute managed ingress configuration")
    let (store, journal, authority) ← attachNamedAuthority sqlite database ledger.pool limits route.history route.scope inspect
    return ← Agent.NamedAuthority.Managed.serve host port route authority.verify store journal
      (lookupManaged authority sqlite database ingress lineage claimant target)
  let store ← ResourceReservedSQLite.openPinnedStore sqlite database ledger.pool limits lineage
  let journal ← Agent.Recovery.openDirectNamedSQLite sqlite database lineage route.scope (if warm then some claimant else none)
  Agent.NamedAuthority.Grpc.serve host port (Agent.NamedAuthority.serve route inspect store.authority journal)

private inductive WorkerSource | ledger (config : LedgerOptions) | remote (config : RemoteConfig)
private inductive RetentionAction
  | retain (reference : Option String)
  | direct (ingress request receipt : System.FilePath)
  | issue (inputs : Option (System.FilePath × System.FilePath))

private def runDirect (file : System.FilePath) (selected : Controller.NamedDelivery.Direct.Request)
    (receipt : System.FilePath) (readers : Controller.NamedDelivery.Direct.Readers) : IO Unit := do
  Controller.NamedDelivery.Direct.run file selected (← Hydra.Cli.parseJsonFile receipt) readers

private def remoteNamedResult (remote : RemoteConfig) (managed : ManagedOptions)
    (execution : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle)
    (nix nixStore directory file : System.FilePath) (action : RetentionAction) : IO Unit := do
  unless managed.retentionDirectory == some directory do throw (IO.userError "registry must match managedNix.retentionDirectory")
  let route := remote.route
  let query := Agent.NamedAuthority.Managed.winner remote.endpoint route
  let some lineage := (route.journal (Agent.NamedAuthority.Grpc.client remote.endpoint)).lineage | throw (IO.userError "missing remote ledger lineage")
  let registry ← openLocalRetention nix nixStore directory "local"
  let retain := fun (r : RetentionRequest) (reference : Option String) => do
    unless r.history == route.history && r.scope == route.scope do throw (IO.userError "remote reservation route changed")
    let .retired descriptor assignment boundary occurrence evidence ← query (.retired ⟨r.request, r.generation, r.operation, r.assignment⟩)
      | throw (IO.userError "missing remote retirement")
    unless toString assignment == r.assignment do throw (IO.userError "remote terminal assignment changed")
    let target : Controller.NamedRetention.Target :=
      ⟨⟨"hydra_resource_reserved", route.history, route.scope⟩, ⟨⟨r.request, r.generation⟩, r.operation, ⟨route.claimant, none, descriptor⟩⟩, assignment⟩
    let retained ← Controller.NamedRetention.retainRemote target ⟨target, ⟨⟨boundary, occurrence⟩, evidence⟩⟩ lineage execution registry
      managed.directory (reference.map String.toUTF8)
    return (descriptor, assignment, ← IO.ofExcept (Store.NamedReceipt.encode retained))
  match action with
  | .retain reference =>
    let (_, _, receipt) ← retain (← Controller.NamedDelivery.Command.readExact file) reference
    IO.println receipt.compress
  | .direct policy request receipt =>
    let target : Controller.NamedDelivery.Issue.Target ← Controller.NamedDelivery.Command.readExact policy
    let selected : Controller.NamedDelivery.Direct.Request ← Controller.NamedDelivery.Command.readExact request
    unless selected.receiver == target.receiver && selected.directory == target.directory do throw (IO.userError "unexpected managed delivery destination")
    runDirect file selected receipt {
      registration := fun r => do
        let .approved assignment held offers evidence ← query (.approved ⟨r.request, r.generation, r.operation, r.assignment⟩ r.authority r.token r.build.compress r.receiver r.directory)
          | throw (IO.userError "missing approved remote registration")
        let build ← IO.ofExcept (Controller.NamedDelivery.SQLite.Direct.approvedBuild r.build)
        let some path := build.expectedPath | throw (IO.userError "missing expected delivery output")
        return (⟨⟨⟨r.authority, r.history, r.scope⟩, r.token⟩, ⟨r.request, r.generation⟩, build, ⟨r.operation, assignment, held⟩, path⟩,
          offers.map (fun (op, c, d) => ⟨op, c, d⟩), ← IO.ofExcept (Json.parse evidence))
      worker := fun r => do
        let (descriptor, assignment, current) ← retain ⟨r.history, r.scope, r.request, r.generation, r.operation, r.assignment⟩ (some r.source)
        let claim ← IO.ofExcept (Store.NamedReceipt.decode current r.source)
        let (_, work) ← IO.ofExcept (Agent.LaunchDescriptor.NamedCapacity.interpret descriptor)
        return ⟨r.history, r.scope, r.request, r.generation, assignment, ⟨r.operation, route.claimant, descriptor⟩, work.derivationPath, work.outputName, claim.root.path, current⟩ }
  | .issue _ => throw (IO.userError "remote managed issuance requires a direct registration")

private def namedResult (config : Config) (ledger : LedgerOptions) (nix nixStore : System.FilePath)
    (resolve : String → IO NixSelection) (directory file : System.FilePath) (action : RetentionAction) : IO Unit := do
  let (limits, claimant, sqlite, database) ← namedSqliteConfig ledger
  unless ledger.evidencedResults != some true && directory.isAbsolute do
    throw (IO.userError "retention requires a managed named-sqlite worker and absolute registry directory")
  let some managed := config.managedNix | throw (IO.userError "retention requires managedNix")
  if let some reg := managed.retentionDirectory then unless reg == directory do throw (IO.userError "registry must match managedNix.retentionDirectory")
  let inspect := Agent.ReservationScope.observeSQLite sqlite database .named
  let pinnedId := fun h s => do
    unless (← inspect) == (h, some s) do throw (IO.userError "named retention ledger history or worker scope changed")
    return (⟨"hydra_resource_reserved", h, s⟩ : Controller.NamedRealizationConsumer.Identity)
  let openSrc := fun (id : Controller.NamedRealizationConsumer.Identity) => do
    let (_, _, authority) ← attachNamedAuthority sqlite database ledger.pool limits id.history id.scope inspect
    return (authority, ← openManagedExecution managed nix (.sqliteNamed sqlite database) resolve, ← openLocalRetention nix nixStore directory "local")
  match action with
  | .retain reference =>
    let r : RetentionRequest ← Controller.NamedDelivery.Command.readExact file
    let id ← pinnedId r.history r.scope
    let grant ← ResourceReservedSQLite.recordedGrant sqlite database ⟨r.request, r.generation⟩ r.operation (SQLiteHistory.atIdentity id.domain id.history sqlite database)
    unless grant.call.request.claimant == claimant && toString grant.assignment == r.assignment do throw (IO.userError "named retention grant claimant or assignment mismatch")
    let (authority, boundary, registry) ← openSrc id
    let retained ← Controller.NamedRetention.retain authority boundary registry grant.call (reference.map String.toUTF8)
      (if managed.retentionDirectory.isSome then some managed.directory else none)
    IO.println (← IO.ofExcept (Store.NamedReceipt.encode retained)).compress
  | .direct ingress request receipt =>
    let cfg ← Hydra.Cli.parseJsonFile ingress
    runDirect file (← Controller.NamedDelivery.Command.readExact request) receipt {
      registration := Controller.NamedDelivery.SQLite.Direct.registration sqlite database cfg
      worker := fun r => do
        let (a, b, reg) ← openSrc (← pinnedId r.history r.scope)
        Controller.NamedDelivery.SQLite.Worker.read sqlite database claimant a b reg ⟨r.request, r.generation⟩ r.source }
  | .issue inputs =>
    let supplied ← inputs.mapM fun (req, rec) => do pure (← (Controller.NamedDelivery.Command.readExact req : IO Controller.NamedDelivery.Issuance.Request), ← Hydra.Cli.parseJsonFile rec)
    Controller.NamedDelivery.Issuance.run file supplied fun req inv => do
      let id ← pinnedId req.history req.scope; let sel := req.selection
      return ⟨Controller.NamedDelivery.SQLite.Registration.read sqlite sel.registrations database id.history id.scope limits sel.project sel.jobset sel.trigger inv sel.job sel.output,
        fun key => do let (a, b, reg) ← openSrc id; Controller.NamedDelivery.SQLite.Worker.read sqlite database claimant a b reg key req.source⟩

private inductive DestinationAction | receive (sel : String) | observe (ref : String) | recheck (saved : System.FilePath)

private def destination (directory file : System.FilePath) (source : String) (action : DestinationAction) : IO UInt32 := do
  let claim ← IO.ofExcept (Store.NamedReceipt.decode (← Hydra.Cli.parseJsonFile file) source)
  let (nix, nixStore) ← nixTools
  let registry ← openLocalRetention nix nixStore directory claim.destination
  let result ← match action with
    | .receive sel => Store.NamedReceipt.receive claim registry (← binaryCache nixStore "CACHE" sel)
    | .observe ref => Store.NamedReceipt.observe claim registry ref
    | .recheck saved => Store.NamedReceipt.Handoff.recheck claim registry (← Hydra.Cli.parseJsonFile saved)
  IO.println (← IO.ofExcept (Store.NamedReceipt.encode result.retained)).compress; return 0

private def serveReceiver (file orderFile : System.FilePath) : IO Unit := do
  let (config, order) ← Controller.NamedDelivery.Command.listener file orderFile
  let claim ← IO.ofExcept order.check; let (nix, nixStore) ← nixTools
  let call ← if config.resumeOnly? == some true then do
    let dir := System.FilePath.mk config.directory
    unless ← pure dir.isAbsolute <&&> (dir.isDir : IO Bool) <&&>
        (do return (← IO.FS.realPath dir) == dir) <&&> Controller.NamedDelivery.Command.regular (dir / ".lock") do
      throw (IO.userError "expected the existing receiving registry")
    Store.NamedReceipt.Receiver.resumeOnly order (← openLocalRetention nix nixStore dir claim.destination)
  else
    Store.NamedReceipt.Receiver.openCallWith order (← openLocalRetention nix nixStore config.directory claim.destination)
      (← config.transfer nix ⟨nixStore, "local"⟩ (binaryCache nixStore "cache"))
  Controller.NamedDelivery.Grpc.serve config.host config.port.toUInt16 config.maxBytes call

private def deliveryCall (c : Controller.NamedDelivery.Command.Sender) : Controller.NamedDelivery.Call :=
  Controller.NamedDelivery.Grpc.client ⟨c.host, c.port.toUInt16, c.deadlineMs⟩ c.maxBytes
private def deliveryPublish (c : Controller.NamedDelivery.Command.Sender) : Controller.NamedDelivery.Publish := fun sel => do
  let (nix, nixStore) ← nixTools; Controller.NamedDelivery.Command.publish c nix nixStore sel

private inductive Action | serve (bind : String) | retained (directory file : System.FilePath) (action : RetentionAction)

private def runWorker (file : String) (action : Action) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let (config, fields) ← IO.ofExcept <| Hydra.Config.decodeObj json fun f => (·, f) <$> Hydra.Config.Validate.ofExcept (fromJson? (α := Config) json)
  let presented ← IO.getEnv "HYDRA_WORKER_INSTANCE"
  let source : WorkerSource ← if fields.contains "namedAuthority" then WorkerSource.remote <$> IO.ofExcept (remoteConfig json presented)
    else WorkerSource.ledger <$> (IO.ofExcept <| Hydra.Config.decodeObj json fun top =>
      Hydra.Config.fieldWith top "ledger" fun raw => match raw.getObj? with
        | .error e => .fail e
        | .ok o => if presented.isSome || top.contains "warmPool" || o.contains "warmPool" then .fail "worker instances require namedAuthority.warmPool"
          else Hydra.Config.Validate.ofExcept (fromJson? (α := LedgerOptions) raw))
  let (named, durable, isRemote, claimant) := match source with
    | .ledger l => (l.backend == some "named-sqlite", l.durableLaunches == some true, false, l.claimant)
    | .remote r => (true, true, true, some r.route.claimant)
  if config.enableRouteCheck == some true && !named then throw (IO.userError "enableRouteCheck requires a named authority")
  if config.retainObservations == some true then
    unless named && durable && config.managedNix.isNone && (match source with | .ledger l => l.claimant.isSome && l.evidencedResults != some true | .remote _ => false) do
      throw (IO.userError "retainObservations requires a direct named-sqlite worker with durable launches and a claimant")
  let (nix, nixStore) ← nixTools config.nix config.nixStore config.managedNix.isSome
  let (_, scopes, resolve, accepts, base, cache) ← prepareSelectionAndServer
    (_root_.Grpc.Health.register _root_.Grpc.Server.empty)
    config.toWorkerConfig config.managedNix.isSome nix nixStore named durable isRemote claimant
  let work : String → Except String String := fun d => if named then (·.1) <$> Agent.LaunchDescriptor.NamedCapacity.interpret d else pure d
  let ledgerConfig ← match source with
    | .ledger l => pure l
    | .remote remote =>
      let (route, endpoint) := (remote.route, remote.endpoint)
      let serveRemote := fun host port managed worker buildServer => do
        let worker ← checkLaunches worker nix scopes work
        let authority : Agent.Grpc.RouteAuthority := ⟨route.observe (Agent.NamedAuthority.Grpc.client endpoint), route.claimant⟩
        serveWorker host port managed worker (finishServer (buildServer worker authority) config.enableRouteCheck cache worker accepts (some authority))
      if let some managed := config.managedNix then
        unless managed.retentionDirectory.isSome && !remote.trustDirectSuccess && remote.source == .direct do
          throw (IO.userError "remote managed execution requires retention without warmPool or direct trust")
        let execution ← openManagedExecution managed nix (.remoteNamed route.history route.scope route.claimant endpoint.host endpoint.port.toNat endpoint.timeoutMs) resolve true
        match action with
        | .retained dir f op => return ← remoteNamedResult remote managed execution nix nixStore dir f op
        | .serve bind =>
          let (host, port) ← listenAddress bind
          let winner := fun (sc : String) (k : Key) => OptionT.run do
            unless sc == route.scope do OptionT.lift <| throw (IO.userError "remote worker scope changed")
            match ← OptionT.lift <| Agent.NamedAuthority.Managed.winner endpoint route (.dispatch k.request k.generation) with
            | .absent => failure | .dispatch op a d => return GrantRecovery.Dispatch.mk op route.claimant a d
            | _ => OptionT.lift <| throw (IO.userError "unexpected remote dispatch reply")
          return ← serveRemote host port true (← Agent.NamedAuthority.Managed.openWorker endpoint route execution)
            fun w a => Agent.Grpc.registerScopedControl base w.ledgerIdentity (Agent.Grpc.managedControl w winner) accepts (some a)
      let .serve bind := action | throw (IO.userError "retention requires a managed named-sqlite worker")
      let (host, port) ← listenAddress bind
      let worker ← Agent.NamedAuthority.openNix route (Agent.NamedAuthority.Grpc.client endpoint) nix resolve remote.trustDirectSuccess remote.source (cache.map (·.record))
      return ← serveRemote host port false worker fun w a => Agent.Grpc.register base w accepts (some a)
  if config.managedNix.any (·.retentionDirectory.isSome) && !named then throw (IO.userError "managedNix.retentionDirectory requires a named-sqlite worker")
  let (trust, terminal) := (ledgerConfig.trustDirectSuccess.getD false, ledgerConfig.terminalJoinedFailure.getD false)
  if terminal && !(named && config.managedNix.isSome) then throw (IO.userError "terminalJoinedFailure requires a named-sqlite worker with managedNix")
  unless named || (ledgerConfig.resourceLimits.isNone && ledgerConfig.claimant.isNone && !trust) do throw (IO.userError "named worker options require ledger.backend named-sqlite")
  if trust && config.managedNix.isSome then throw (IO.userError "managed Nix requires independent quiescence evidence")
  let (host, port) ← match action with | .serve bind => listenAddress bind | .retained dir req op => return ← namedResult config ledgerConfig nix nixStore resolve dir req op
  if ledgerConfig.evidencedResults == some true then
    if cache.isSome then throw (IO.userError "recordActivities requires ordinary worker control")
    unless (config.profiles.getD #[]).isEmpty && !scopes.isEmpty do throw (IO.userError "evidenced native results require launch scopes without fixed profiles")
    let (ledger, launches, reader) ← openEvidenceLedger ledgerConfig config.managedNix.isSome
    serveWorker host port config.managedNix.isSome (← configuredWorker ledger (some launches) config.managedNix nix resolve scopes work trust)
      (Agent.Grpc.registerEvidenced base (← configuredWorker ledger (some launches) config.managedNix nix resolve scopes work trust) ledger.read nix accepts (some (RouteReader.toAuthority reader)))
  else
    let (ledger, launches, reader?) ← openLedger ledgerConfig config.managedNix.isSome (fun exe pool slots => ReservedPostgres.openWith (Hydra.Sql.Postgres.transactionOn { cmd := exe.toString }) pool slots)
    let authority := reader?.map RouteReader.toAuthority
    let retain ← if config.retainObservations == some true then
        let some (_, .sqliteNamed sqlite db) := launches | throw (IO.userError "missing named launch journal")
        some <$> observationRecorder sqlite db ledger.lineage ledgerConfig.claimant
      else pure none
    let worker ← configuredWorker ledger launches config.managedNix nix resolve scopes work trust cache retain
    let worker ← if terminal then
        pure (worker.withTerminalJoinedFailure (← ledgerConfig.claimant.elim (throw (IO.userError "terminalJoinedFailure requires an exact named claimant")) pure))
      else pure worker
    let server ← match config.managedNix, launches, authority with
      | some _, some (_, .sqliteNamed sqlite db), some route =>
        let some lin := ledger.lineage | throw (IO.userError "missing named worker lineage")
        pure <| Agent.Grpc.registerScopedControl base worker.ledgerIdentity (Agent.Grpc.managedControl worker (ResourceReservedSQLite.successfulDispatch sqlite db lin)) accepts (some route)
      | _, _, _ => pure <| Agent.Grpc.register base worker accepts authority
    serveWorker host port config.managedNix.isSome worker (finishServer server config.enableRouteCheck cache worker accepts authority)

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

private def serveJoint (file bind : String) : IO Unit := do
  let (host, port) ← listenAddress bind
  let c : JointConfig ← Controller.NamedDelivery.Command.readExact file
  unless c.database.isAbsolute && !c.pool.isEmpty && c.slots > 0 && !c.allowed.isEmpty && Agent.ReservationScope.valid c.history && Agent.ReservationScope.valid c.scope do
    throw (IO.userError "invalid joint worker configuration")
  let descriptors ← IO.ofExcept (c.allowed.mapM Agent.NixExecutionBoundary.NamedDemand.encode)
  let sqlite ← absoluteTool none "HYDRA_WORKER_SQLITE"
  let inspect ← checkPinnedSQLite sqlite c.database .evidenced c.history c.scope "joint authority history or scope mismatch"
  let boundary ← Agent.ExecutionBoundary.Boundary.reopen c.directory
  unless boundary.name == c.boundary && (← IO.FS.realPath c.directory) == c.directory do throw (IO.userError "joint execution boundary mismatch")
  let (nix, nixStore) ← nixTools
  let registry ← openLocalRetention nix nixStore c.retentionDirectory c.destination
  unless registry.directory == c.retentionDirectory && registry.directory != c.directory do throw (IO.userError "expected a separate canonical retention directory")
  let ledger ← ReservedSQLite.openEvidenceStore sqlite c.database c.pool c.slots
  let some opened := ledger.lineage | throw (IO.userError "missing joint authority lineage")
  unless opened.identity == c.history do throw (IO.userError "joint authority changed")
  let session ← Agent.NixExecutionBoundary.NamedDemand.openSession ⟨⟨c.directory, nix, ← absoluteTool none "HYDRA_WORKER_SYSTEMD_RUN", ← detachedWorker, ()⟩, nixStore⟩ ledger (← Agent.Recovery.openEvidenceSQLite sqlite c.database ledger.lineage)
  let installed : Agent.Grpc.Joint.Installed := ⟨session, registry, { history := c.history, scope := c.scope, claimant := c.claimant, boundary := c.boundary }, inspect, descriptors⟩
  installed.verify
  H2.Server.listen { host, port } (workerHandler (Agent.Grpc.Joint.register (_root_.Grpc.Health.register _root_.Grpc.Server.empty) (Agent.Grpc.Joint.policy registry.destination registry.directory.toString) installed.perform))

private def usage (program : String) : String :=
  s!"usage: {program} CONFIG [HOST:PORT] (default 127.0.0.1:50070) | --check-route FILE | --serve-joint CONFIG HOST:PORT | --serve-named-authority CONFIG HOST:PORT | --init-managed-nix DIR | --issue-direct CONFIG REG INGRESS REQ REC ORD | --issue-named CONFIG REG REQ REC ORD | --resume-named CONFIG REG ORD | --retain-named CONFIG REG REQ [REF] | --retain-named-family POL KEY | --serve-named-receiver CONFIG ORD | --deliver-named CONFIG ORD ACK | --reconcile-named INV | --check-named-delivery CONFIG ORD ACK | --receive-named DIR CACHE REC SRC | --observe-received DIR REC SRC DST | --recheck-received DIR REC SRC SAVED"

private def parseCommand (usageText : String) (args : List String) : Except String (IO UInt32) :=
  let ok0 (x : IO Unit) : Except String (IO UInt32) := .ok (x *> pure 0)
  let runManaged a onRetry : Except String (IO UInt32) := .ok do match ← a with | .completed r => IO.print r *> pure 0 | .retryPendingRoute => onRetry
  match args with
  | ["--check-route", f] => .ok do let (ep, c, r) ← parseCheckRoute f; let ok ← Agent.Grpc.RouteCheck.client ep r; IO.println (Json.mkObj [("claimant", toJson c), ("responded", toJson ok)]).compress; return if ok then 0 else 1
  | ["--serve-joint", f, b] => ok0 (serveJoint f b)
  | ["--serve-named-authority", f, b] => ok0 (serveNamedAuthority f b)
  | ["--init-managed-nix", d] => ok0 (discard <| Agent.ExecutionBoundary.Boundary.openNew d)
  | ["--execute-managed-warm-nix", r] => runManaged (Agent.NixExecutionBoundary.executeAdmitted r fun h p t => Agent.NamedAuthority.ManagedAdmission.Grpc.client ⟨h, p, t⟩) (throw (IO.userError "instance-bound admission cannot request a route retry"))
  | ["--execute-managed-nix", r] => runManaged (Agent.NixExecutionBoundary.executeWithReader r fun h s c ho p t => Agent.NamedAuthority.Managed.read ⟨ho, p.toUInt16, t⟩ ⟨h, s, c⟩) (IO.eprintln "managed Nix launch route is still pending after the observation budget" *> pure Agent.NixExecutionBoundary.retryRouteExitStatus)
  | ["--issue-direct", f, d, ing, req, rec, dst] => ok0 (runWorker f (.retained d dst (.direct ing req rec)))
  | ["--issue-named", f, d, req, rec, dst] => ok0 (runWorker f (.retained d dst (.issue (some (req, rec)))))
  | ["--resume-named", f, d, dst] => ok0 (runWorker f (.retained d dst (.issue none)))
  | "--retain-named" :: f :: d :: req :: rest => if rest.length ≤ 1 then ok0 (runWorker f (.retained d req (.retain rest.head?))) else Hydra.Cli.failUsage usageText
  | ["--retain-named-family", pol, k] => .ok do let (nix, ns) ← nixTools; IO.println (← Store.NamedReceipt.Receiver.runFamily nix ⟨ns, "local"⟩ pol k).compress; return 0
  | ["--serve-named-receiver", c, o] => ok0 (serveReceiver c o)
  | ["--deliver-named", c, o, a] => ok0 (do IO.println (← Controller.NamedDelivery.Command.runSender c o a false deliveryCall deliveryPublish).compress)
  | ["--reconcile-named", inv] => .ok do let n ← Controller.NamedDelivery.Command.reconcile inv deliveryCall deliveryPublish; IO.println (toJson n).compress; return if n.unresolved == 0 then 0 else 1
  | ["--check-named-delivery", c, o, a] => ok0 (do IO.println (← Controller.NamedDelivery.Command.runSender c o a true deliveryCall deliveryPublish).compress)
  | ["--receive-named", d, cache, rec, s] => .ok (destination d rec s (.receive cache))
  | ["--observe-received", d, rec, s, ref] => .ok (destination d rec s (.observe ref))
  | ["--recheck-received", d, rec, s, saved] => .ok (destination d rec s (.recheck saved))
  | _ => if let some cmd := Agent.NixExecutionBoundary.buildHelper? args then .ok (cmd >>= fun out => IO.print (toJson out).compress *> pure 0)
    else match args with | [f] | [f, _] => if f.startsWith "--" then Hydra.Cli.failUsage usageText else ok0 (runWorker f (.serve (args[1]?.getD "127.0.0.1:50070"))) | _ => Hydra.Cli.failUsage usageText

public def main (args : List String) : IO UInt32 := do
  let program := if (← IO.getEnv "HYDRA_CLI_NAME") == some "hydra-realization-worker" then "hydra-realization-worker" else "hydra-worker"
  Hydra.Cli.dispatch (usage program) (parseCommand (usage program)) (fun act =>
    try act finally try Hydra.Sql.Postgres.closePool finally Hydra.Sql.SQLite.closePool) args
