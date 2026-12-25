module

public import HydraWeb.Jobsets.Remote.Config
import all HydraWeb.Jobsets.Remote.Config
public import HydraWeb.Jobsets.Remote.Destination
public import HydraWeb.Jobsets.Remote.Journal
public import HydraWeb.Jobsets.Remote.Parity
public import HydraWeb.Jobsets.Remote.Scheduled
import HydraFoundation.Distinct
import Std.Sync.Mutex

/-! Gateway assembly, HTTP service wiring, polling, and reconciliation entry points. -/

section
public section

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset
open Hydra.Evaluator.Journal (Attempt Terminal)
open Hydra.Completion (GuardedStore Key)
open Hydra.Controller.RealizationHandoff (SelectedIntent)

/-! Gateway assembly, HTTP service wiring, polling, and reconciliation entry points. -/

private def profileBinding (profile : Profiles.Profile) (route : RemoteEvaluator)
    (fallback : Option String) : IO ByteArray := do
  let alternate ← IO.ofExcept profile.nixEvalJobs
  let executable ← requireSome (alternate <|> route.iets <|> fallback)
    "supply the remote evaluator's Iets executable"
  require (System.FilePath.mk executable).isAbsolute
    "expected an absolute evaluator executable for the remote evaluator binding"
  IetsDurableEvaluator.binding profile executable

private def validateRemoteModes (jobsets : Array Jobset) (remote : RemoteConfig)
    (direct : Option Config) (routes : Array RemoteEvaluator) (fallback : Option String)
    (shardDatabase : Option (System.FilePath × System.FilePath)) : IO Unit := do
  let workers := direct.bind (·.workers)
  if remote.plannedRealization && !remote.headlessReconciliation then
    throw (IO.userError "plannedRealization requires headlessReconciliation")
  if remote.headlessReconciliation then
    IO.ofExcept remote.checkHeadless
    require (!jobsets.isEmpty) "headlessReconciliation requires a configured jobset"
  require (!(remote.namedQueue.isNone && direct.isNone)) "a gateway without local tools requires namedQueue"
  require (!direct.any (·.realizationPlanner.isSome))
    "a remote realizationPlanner belongs only on the planned --reconcile controller"
  validateJobsets jobsets
  require (routes.map (·.authority)).allDistinct "configure one endpoint per evaluator authority"
  for evaluator in routes do
    require (validEvaluatorRoute evaluator)
      "configure a remote evaluator authority, IPv4 or DNS host, and valid port"
  if remote.namedQueue.isNone then
    if let some evaluator := remote.evaluator then
      let executable ← requireSome (evaluator.iets <|> fallback)
        "missing Iets executable for the remote evaluator binding"
      require (System.FilePath.mk executable).isAbsolute
        "expected an absolute Iets executable for the remote evaluator binding"
  require (remote.shards.isEmpty || shardDatabase.isSome) "static sharded evaluation requires SQLite"
  require (remote.triggerRegistry.isNone || shardDatabase.isSome)
    "remote.triggerRegistry requires the gateway's colocated SQLite registry"
  if remote.independentRegistry.isSome then
    require (shardDatabase.isSome && remote.triggerRegistry.isNone && remote.evaluationAdmission.isSome &&
        remote.namedQueue.isNone && remote.notifications.isNone && remote.shards.isEmpty &&
        !remote.headlessReconciliation && remote.realizationWorker.isNone)
      "independentRegistry requires direct pooled evaluation with SQLite admission"
  if let some notifications := remote.notifications then
    remote.checkNotificationMode
    match remote.registry with
    | .sqlite .. =>
      if notifications.sourceIdentity.isSome then throw (IO.userError "sourceIdentity requires PostgreSQL")
    | .postgres _ (some _) none => pure ()
    | _ => throw (IO.userError "remote.notifications requires SQLite or a fixed PostgreSQL service")
  if remote.namedQueue.isSome then
    require (shardDatabase.isSome && remote.shards.isEmpty && remote.reservations.isNone &&
        remote.publication.isNone && remote.evaluationAdmission.isNone &&
        remote.realizationWorker.isNone && workers.isNone)
      "namedQueue requires SQLite and exclusive scheduler control of evaluation and realization"
  if let some worker := remote.realizationWorker then
    require (remote.reservations.isSome && remote.publication.isNone &&
        remote.shards.isEmpty && workers.isNone)
      "native realization requires reservations and a dedicated worker route"
    let config ← requireSome direct "native worker requires direct configuration"
    worker.validate config.tools
    if worker.movableEndpoint == some true then
      require shardDatabase.isSome "movableEndpoint requires a SQLite jobset registry"
  if let some reservations := remote.reservations then
    require (!reservations.pool.trimAscii.isEmpty && 0 < reservations.slots &&
        reservations.slots < UInt64.size)
      "shared realization requires a named pool and positive uint64 slot limit"
    require (!workers.any (·.any (·.slots < reservations.slots)))
      "the shared realization limit must fit every configured worker's limit"

private def configureRemoteService (jobsets : Array Jobset) (remote : RemoteConfig)
    (fallback : Option String) (direct : Option Config)
    (role : Reconciliation) (publication : Option NamedPublication.Capability := none) :
    IO RemoteService := do
  let routes := remote.evaluator.toList.toArray ++ remote.retainedEvaluators
  let shardDatabase ← match remote.registry with
    | .sqlite database executable =>
      pure <| some (← pinnedTool executable "HYDRA_WEB_SQLITE", database)
    | .postgres .. => pure none
  validateRemoteModes jobsets remote direct routes fallback shardDatabase
  let mut plans : Std.HashMap Scope ShardConfig.Plan := {}
  for policy in remote.shards do
    let scopeId := (policy.project, policy.jobset)
    require (jobsets.any (fun jobset => (jobset.project, jobset.name) == scopeId))
      "shard policy does not name a configured jobset"
    if plans.contains scopeId || remote.profiles.any (fun profile => (profile.project, profile.jobset) == scopeId) then
      throw (IO.userError "configure one evaluation policy per jobset")
    IO.ofExcept policy.plan.validate
    plans := plans.insert scopeId policy.plan
  for jobset in jobsets do
    unless plans.contains (jobset.project, jobset.name) do
      let evaluator ← requireSome remote.evaluator "a non-sharded jobset requires a configured evaluator"
      let profile ← configuredProfile remote jobset
      let expected ← profileBinding profile evaluator fallback
      if let some alternatives := remote.namedQueue.bind (·.evaluationPlacements) then
        for placement in alternatives do
          let route ← requireSome (routes.find? (·.authority == placement.authority))
            "missing scheduled evaluator route"
          let binding ← profileBinding profile route fallback
          require (binding == expected) "scheduled evaluator routes require the same profile binding"
  let runtime ← if remote.namedQueue.isSome || remote.headlessReconciliation then pure none else
    direct.mapM fun config => do return (← config.runtime, config.tools.store)
  let authorities := remote.shards.foldl (fun names policy => names ++ policy.plan.workers.map (·.authority))
    (routes.map (·.authority))
  let managedEvaluation := remote.profiles.any (·.managedExecution.getD false)
  if managedEvaluation && remote.evaluationAdmission.isNone && remote.namedQueue.isNone then
    throw (IO.userError "managed evaluator routes require an evaluator reservation pool")
  let attached ← remote.triggerRegistry.mapM fun route => do
    let (sqlite, database) ← requireSome shardDatabase "no colocated trigger registry is configured"
    let history ← JobsetRunRegistry.ColocatedSQLite.openRegistry sqlite database route.authority
    pure (sqlite, history.attachment.database, ← route.open history)
  let (remote, shardDatabase) := match attached with
    | none => (remote, shardDatabase)
    | some (sqlite, database, _) =>
      ({ remote with registry := .sqlite database (some sqlite) }, some (sqlite, database))
  let evaluation := remote.evaluationAdmission.map (·, authorities)
  let policy : NativeWorker.Policy := if remote.plannedRealization then .planned
    else if remote.headlessReconciliation then .headless else .direct
  let stores ← remote.registry.open direct remote.reservations remote.publication evaluation
    remote.realizationWorker managedEvaluation remote.namedQueue.isSome policy remote.readGrants role
    remote.notifications remote.independentRegistry
  let stores := match attached with
    | none => stores
    | some (_, _, registry) => stores.withTriggers registry
  let (scheduled, stores, observe) ← match remote.namedQueue with
    | none =>
      let catalog := match shardDatabase, remote.triggerRegistry with
        | some (sqlite, database), none => if remote.independentRegistry.isSome then none
          else some (NamedCatalog.readRegistry sqlite database)
        | _, _ => stores.catalog
      pure (none, stores.withCatalog catalog, none)
    | some queue => do
      let (sqlite, database) ← requireSome shardDatabase "no SQLite queue source"
      let (gateway, lineage, identity) ← NamedQueue.openSQLiteWithIdentity
        sqlite database queue stores.triggers WorkEvidence.encode
      -- Attached registrations must be observed through their own listener.
      let catalog := if remote.triggerRegistry.isSome then none else
        some (NamedCatalog.read sqlite database queue lineage identity (readGrants := remote.readGrants))
      pure (some gateway, stores.withCatalog catalog, publication.map fun capability =>
        NamedPublication.bind capability sqlite database queue lineage identity)
  let evaluator := DurableEvaluator.Resolver.combine <| routes.map fun route =>
    IetsDurableEvaluator.resolver route.authority route.endpoint stores.evaluation
      (fun job _ => WorkEvidence.encode job.drvPath job.outputs) remote.reconstructionBytes
  let resolvedPlans := plans
  let durable ← openDurable jobsets stores.triggers fun jobset => do
    let operation ← IO.getRandomBytes 32
    let historyEpoch ← freshEpoch true
    if let some plan := resolvedPlans[(jobset.project, jobset.name)]? then
      return {
        profile := "static-shards"
        journalSource := ByteArray.empty
        operation := some operation
        historyEpoch := some historyEpoch
        shards := some plan }
    let evaluator ← requireSome remote.evaluator "No single evaluator is configured"
    let profile ← configuredProfile remote jobset
    return {
      profile := profile.key
      journalSource := ← profileBinding profile evaluator fallback
      authority := if remote.namedQueue.any (·.evaluationPlacements.isSome) then none else some evaluator.authority
      operation := some operation
      historyEpoch := some historyEpoch
    }
  let durable := scheduled.elim durable (·.enroll durable)
  return RemoteService.create jobsets remote durable evaluator stores scheduled runtime
    (← Std.Mutex.new {}) (← Recovery.create) (← Std.Mutex.new {}) shardDatabase observe

def RemoteService.operations (service : RemoteService) (evaluators : Array Machine) :
    IO Operations := do
  let remote := service.remote
  let mode := if service.scheduled.isSome then OperationMode.scheduled
    else if remote.headlessReconciliation then .headless else .remote
  -- Scheduled result routes support historical reads only.
  let (topology, workers) ← match remote.realizationWorker, service.direct with
    | some worker, _ =>
      let placement := if remote.plannedRealization then Placement.advisory else .direct
      pure (some (⟨.service, .worker, placement⟩ : Topology),
        #[{ role := .realization, name := worker.name, profiles := some worker.profiles.size
            systems := (worker.dynamicScope.map (·.systems)).getD #[] : Machine }])
    | none, some (runtime, _) =>
      pure (runtime.topology.map (fun t => { t with evaluation := .service }), ← runtime.machines)
    | none, none =>
      pure (if service.scheduled.isSome then some ⟨.scheduled, .scheduled, .scheduled⟩ else none, #[])
  return {
    mode
    topology
    machines := evaluators ++ workers
    jobsets := ← service.list
    evaluationSlots := remote.evaluationAdmission.map (·.slots)
    realizationSlots := remote.reservations.map (·.slots)
    realizationRoutes := remote.namedQueue.bind (·.realizationRoutes)
    realizationChecks := ← service.scheduled.elim (pure none) (·.routeChecks)
    realizationHolds := ← service.scheduled.elim (pure none) (·.routeHolds)
    resources := ← service.scheduled.elim (pure none) (·.resources)
    realizationLoads := ← service.scheduled.elim (pure none) (·.routeLoads) }

private def RemoteService.withPolling (service : RemoteService) (use : IO α) : IO α :=
  let scopes := service.targets.map fun jobset => (jobset.project, jobset.name)
  let submit := fun run => service.reconcile run (automatic := true)
  let serve := service.recovery.withPolling scopes service.durable submit use
  match service.remote.notifications, service.remote.registry with
  | some notifications, .sqlite database executable => do
    let sqlite ← pinnedTool executable "HYDRA_WEB_SQLITE"
    notifications.withPolling sqlite database scopes serve
  | some _, .postgres .. => do
    let (access, policy) ← requireSome service.stores.notifications
      "missing pinned PostgreSQL publisher"
    access.withPolling policy scopes serve
  | none, _ => serve

def RemoteService.withGateway (service : RemoteService) (poll : IO α → IO α)
    (use : Hydra.Jobset.Service → IO α) : IO α := do
  let evaluators := service.remote.evaluationMachines service.targets
  let catalog : CatalogQuery → IO CatalogResult ← match service.stores.catalog with
    | none => pure fun _ => pure CatalogResult.unsupported
    | some read => do pure (read service.targets (← freshEpoch true))
  -- Preserve replay even when the current roster has no suitable destination.
  let restart := service.scheduled.bind fun scheduled =>
    service.remote.namedQueue.map fun queue => scheduled.restart queue service.durable
  service.remote.withGateway service.durable service.list service.read
    (fun run => service.reconcile run) poll fun gateway =>
      let base : Hydra.Jobset.Service := { gateway with
        restart
        catalog
        operations := service.operations evaluators
        steps := service.steps
        history := service.durable.history service.targets
        historyPage := service.durable.historyPage service.targets
        jobPage := service.durable.jobPage service.targets
        run := service.durable.readHistory service.targets service.readRun }
      let storeDir := "/nix/store"
      use { base with parityQuery := Remote.readParity base storeDir }

/-- Validate the static route and launch bindings before a scheduled
gateway attempts to open any of its protected histories. -/
def validateScheduledGateway (jobsets : Array Jobset) (remote : RemoteConfig) : IO RemoteEvaluator := do
  validateJobsets jobsets
  let route ← requireSome remote.evaluator "missing scheduled evaluator"
  require (validEvaluatorRoute route && remote.retainedEvaluators.isEmpty &&
      remote.shards.isEmpty && remote.triggerRegistry.isNone && remote.independentRegistry.isNone &&
      remote.reservations.isNone && remote.publication.isNone && remote.notifications.isNone &&
      remote.namedQueue.isNone && remote.realizationWorker.isNone && remote.evaluationAdmission.isNone &&
      !remote.headlessReconciliation && !remote.plannedRealization && !remote.readGrants)
    "expected one exclusive scheduled gateway and IPv4 or DNS evaluator"
  for job in jobsets do
    discard <| profileBinding (← configuredProfile remote job) route none
  return route

/-- Bind the queue observations for a run to its recovered registration.
The reader may retain evidence across the evaluation and result checks for
this call. The next historical read opens its own observations. -/
def openScheduledGatewayFor (jobsets : Array Jobset) (remote : RemoteConfig)
    (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (enroll : DurableService → DurableService)
    (forRun : DurableReceipt → IO (NamedQueue.Gateway × Option NamedPublication.Observer))
    (resources : IO (Option (Array PoolResource)) := pure none)
    (holdReader : Option (UInt64 × IO (Array (UInt64 × Nat))) := none)
    (extraRoutes : Array RemoteEvaluator := #[]) : IO Hydra.Jobset.Service := do
  let route ← validateScheduledGateway jobsets remote
  let mut authorities : Std.HashSet String := ({} : Std.HashSet String).insert route.authority
  for extra in extraRoutes do
    require (validEvaluatorRoute extra && JournalAuthority.valid extra.authority &&
        !authorities.contains extra.authority)
      "invalid or duplicate scheduled successor evaluator route"
    authorities := authorities.insert extra.authority
  let allRoutes := #[route] ++ extraRoutes
  let resolve := fun job => do
    let profile ← configuredProfile remote job
    return (profile.key, ← profileBinding profile route none)
  let durable ← openDurable jobsets registry fun job => do
    let (profile, journalSource) ← resolve job
    return {
      profile, journalSource, authority := some route.authority
      operation := some (← IO.getRandomBytes 32), historyEpoch := some (← freshEpoch true) }
  let durable := enroll durable
  let list := listRegistrations durable jobsets
  let recovery ← Recovery.create
  let accounts ← Std.Mutex.new ({} : Std.HashMap Scope AccountingCache)
  let readRun (historical : Bool) : (r : DurableReceipt) → IO (DurableService.Displayed r) := fun r => do
    let (scheduled, mounted) ← forRun r
    readScheduledRunAttempt allRoutes remote.reconstructionBytes scheduled
      (if historical then mounted else none) accounts recovery none r
  let readHolds : IO (Option (Array RouteHold)) := OptionT.run do
    let (claimant, read) ← OptionT.mk (pure holdReader)
    let counts ← OptionT.lift read.toBaseIO
    let raw ← OptionT.mk (pure counts.toOption)
    OptionT.mk (pure (NamedQueue.checkedHolds #[claimant] raw))
  let gateway := durable.gateway list (durable.readDetail jobsets (readRun false)) (fun _ => pure false)
  let base : Hydra.Jobset.Service := { gateway with
    steps := do return (← list).map Summary.registrationSteps
    history := durable.history jobsets
    historyPage := durable.historyPage jobsets
    jobPage := durable.jobPage jobsets
    run := durable.readHistory jobsets (readRun true)
    operations := do return {
      mode := .scheduled, topology := some ⟨.scheduled, .scheduled, .scheduled⟩
      machines := remote.evaluationMachines jobsets, jobsets := ← list
      realizationRoutes := holdReader.map fun reader => #[reader.1]
      realizationHolds := ← readHolds
      resources := ← resources } }
  return { base with parityQuery := Remote.readParity base }

/-- A caller-supplied scheduled gateway owns trigger registration and
observations. No direct completion store, evaluator Start or reconciliation
driver is opened. Supply one evaluator and its complete profile roster.
An optional hold reader must return exactly the disclosed claimant. -/
def openScheduledGateway (jobsets : Array Jobset) (remote : RemoteConfig)
    (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (scheduled : NamedQueue.Gateway) (publication : Option NamedPublication.Observer := none)
    (holdReader : Option (UInt64 × IO (Array (UInt64 × Nat))) := none) : IO Hydra.Jobset.Service :=
  openScheduledGatewayFor jobsets remote registry scheduled.enroll (fun _ => pure (scheduled, publication))
    scheduled.resources holdReader

/-- A scheduled gateway observes work through its queue. Its only executable
binding for evaluation is the path on the producer host. -/
def openScheduledService (jobsets : Array Jobset) (remote : RemoteConfig)
    (fallbackIets : Option String) : IO Hydra.Jobset.Service := do
  let service ← configureRemoteService jobsets remote fallbackIets none .detached
  service.withGateway id pure

/-- Only historical GETs on the colocated registration history can
query an explicitly provisioned named receiving reader. -/
def openScheduledServiceWithPublication (jobsets : Array Jobset) (remote : RemoteConfig)
    (fallbackIets : Option String) (capability : NamedPublication.Capability) :
    IO Hydra.Jobset.Service := do
  require (remote.namedQueue.isSome && remote.triggerRegistry.isNone &&
      !capability.receiver.trimAscii.isEmpty && capability.deadlineMs > 0)
    "named publication requires a colocated named queue, receiver and positive deadline"
  let service ← configureRemoteService jobsets remote fallbackIets none .detached (some capability)
  service.withGateway id pure

def openDirect (config : Config) (remote : RemoteConfig) : IO RemoteService :=
  configureRemoteService config.jobsets remote (some config.tools.iets) (some config) remote.listenerRole

/-- A configured remote evaluator with durable triggers and guarded early realization. -/
def openRemoteService (config : Config) (remote : RemoteConfig) : IO Hydra.Jobset.Service := do
  if remote.notifications.isSome then
    throw (IO.userError "remote.notifications requires withRemoteService for polling")
  let service ← openDirect config remote
  service.withGateway id pure

/-- Serve one gateway. In the ordinary mode revisit retained triggers in
its configured scopes. A transient failure can delay reconciliation without
changing the original evaluation operation or recording a producer outcome. -/
def withRemoteService (config : Config) (remote : RemoteConfig)
    (use : Hydra.Jobset.Service → IO α) : IO α := do
  let service ← openDirect config remote
  service.withGateway (if service.scheduled.isSome then id else service.withPolling) use

/-- The advisory planner cannot block observation and retirement of prior
grants. A failed pass leaves durable proposals for the next pass. -/
private def defaultLog (message : String) : BaseIO Unit :=
  discard <| (IO.eprintln s!"hydra-web-gateway: {message}").toBaseIO

private def RemoteService.withAdmission (service : RemoteService)
    (controller : NativeAdmission.Controller) (use : IO α)
    (log : String → BaseIO Unit := defaultLog) : IO α := do
  let scopes := service.targets.map fun jobset => (jobset.project, jobset.name)
  let task ← BaseIO.asTask (prio := .dedicated) do
    while !(← IO.checkCanceled) do
      let pass := controller.run service.durable scopes service.stores.intents service.evaluator.available
      if let .error cause ← pass.toBaseIO then
        log s!"realization admission failed: {cause}"
      IO.sleep 2000
  try service.withPolling use
  finally IO.cancel task

/-- Poll retained triggers without exposing a web listener. In planned mode
one controller loop proposes grants and another revisits registered work.
Every replica uses the same registration history and reservation pools. -/
def withReconciliation (config : Config) (remote : RemoteConfig) (use : IO α)
    (planner : Option NativeAdmission.Planner := none)
    (log : String → BaseIO Unit := fun message =>
      discard <| (IO.eprintln s!"hydra-web-gateway: {message}").toBaseIO) : IO α := do
  require remote.headlessReconciliation "expected remote.headlessReconciliation = true"
  require (remote.plannedRealization == config.realizationPlanner.isSome &&
      remote.plannedRealization == planner.isSome)
    "plannedRealization and the controller realizationPlanner must be enabled together"
  let service ← configureRemoteService config.jobsets remote (some config.tools.iets)
    (some { config with realizationPlanner := none }) (.active remote.advanceWorker planner)
  let some controller := service.stores.driver.bind (·.admission) | return ← service.withPolling use
  service.withAdmission controller use log

end Hydra.Web.Jobsets

end
