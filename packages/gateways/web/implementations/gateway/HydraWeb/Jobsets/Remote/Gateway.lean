module

public import HydraWeb.Jobsets.Remote.Config
public import HydraWeb.Jobsets.Remote.Stores
public import HydraWeb.Jobsets.Remote.Service
public import HydraWeb.Jobsets.Remote.Execution
public import HydraWeb.Jobsets.Remote.Inspect
public import HydraWeb.Jobsets.NamedCatalog
public import HydraTransport.Grpc
import HydraFoundation.Distinct

/-! Gateway assembly, HTTP service wiring, polling, and reconciliation entry points
for remote jobset services. -/

public section

namespace Hydra.Web.Jobsets

open Hydra.Controller Hydra.Evaluator Hydra.Jobset

private def profileBinding (profile : Profiles.Profile) (route : RemoteEvaluator)
    (fallback : Option String) : IO ByteArray := do
  let alternate ← IO.ofExcept profile.nixEvalJobs
  let some executable := alternate <|> route.iets <|> fallback
    | throw (IO.userError "supply the remote evaluator's Iets executable")
  unless (System.FilePath.mk executable).isAbsolute do
    throw (IO.userError "expected an absolute evaluator executable for the remote evaluator binding")
  IetsDurableEvaluator.binding profile executable

private def configureRemoteService (jobsets : Array Jobset) (remote : RemoteConfig)
    (fallback : Option String) (direct : Option Config)
    (role : Reconciliation) (publication : Option NamedPublication.Capability := none) :
    IO RemoteService := do
  if remote.plannedRealization && !remote.headlessReconciliation then
    throw (IO.userError "plannedRealization requires headlessReconciliation")
  if remote.headlessReconciliation then
    IO.ofExcept remote.checkHeadless
    if jobsets.isEmpty then throw (IO.userError "headlessReconciliation requires a configured jobset")
  if remote.namedQueue.isNone && direct.isNone then
    throw (IO.userError "a gateway without local tools requires namedQueue")
  if direct.any (·.realizationPlanner.isSome) then
    throw (IO.userError "a remote realizationPlanner belongs only on the planned --reconcile controller")
  validateJobsets jobsets
  let routes := remote.evaluator.toList.toArray ++ remote.retainedEvaluators
  let routeNames := routes.map (·.authority)
  unless routeNames.allDistinct do
    throw (IO.userError "configure one endpoint per evaluator authority")
  for evaluator in routes do
    unless !evaluator.authority.trimAscii.isEmpty && Hydra.Transport.Grpc.validClientHost evaluator.host &&
        evaluator.port > 0 && evaluator.port < UInt16.size do
      throw (IO.userError "configure a remote evaluator authority, IPv4 or DNS host, and valid port")
  let single := remote.evaluator
  if remote.namedQueue.isNone then
    if let some evaluator := single then
      let some executable := evaluator.iets <|> fallback
        | throw (IO.userError "missing Iets executable for the remote evaluator binding")
      unless (System.FilePath.mk executable).isAbsolute do
        throw (IO.userError "expected an absolute Iets executable for the remote evaluator binding")
  let workers := direct.bind (·.workers)
  let shardDatabase ← match remote.registry with
    | .sqlite database executable =>
      pure <| some (← pinnedTool executable "HYDRA_WEB_SQLITE", database)
    | .postgres .. => pure none
  unless remote.shards.isEmpty || shardDatabase.isSome do
    throw (IO.userError "static sharded evaluation requires SQLite")
  unless remote.triggerRegistry.isNone || shardDatabase.isSome do
    throw (IO.userError "remote.triggerRegistry requires the gateway's colocated SQLite registry")
  if remote.independentRegistry.isSome then
    unless shardDatabase.isSome && remote.triggerRegistry.isNone && remote.evaluationAdmission.isSome &&
        remote.namedQueue.isNone && remote.notifications.isNone && remote.shards.isEmpty &&
        !remote.headlessReconciliation && remote.realizationWorker.isNone do
      throw (IO.userError "independentRegistry requires direct pooled evaluation with SQLite admission")
  if let some notifications := remote.notifications then
    remote.checkNotificationMode
    match remote.registry with
    | .sqlite .. =>
      if notifications.sourceIdentity.isSome then throw (IO.userError "sourceIdentity requires PostgreSQL")
    | .postgres _ (some _) none => pure ()
    | _ => throw (IO.userError "remote.notifications requires SQLite or a fixed PostgreSQL service")
  if remote.namedQueue.isSome then
    unless shardDatabase.isSome && remote.shards.isEmpty && remote.reservations.isNone &&
        remote.publication.isNone && remote.evaluationAdmission.isNone &&
        remote.realizationWorker.isNone && workers.isNone do
      throw (IO.userError "namedQueue requires SQLite and exclusive scheduler control of evaluation and realization")
  if let some worker := remote.realizationWorker then
    unless remote.reservations.isSome && remote.publication.isNone &&
        remote.shards.isEmpty && workers.isNone do
      throw (IO.userError "native realization requires reservations and a dedicated worker route")
    let some config := direct | throw (IO.userError "native worker requires direct configuration")
    worker.validate config.tools
    if worker.movableEndpoint == some true && shardDatabase.isNone then
      throw (IO.userError "movableEndpoint requires a SQLite jobset registry")
  let mut plans : Std.HashMap Scope ShardConfig.Plan := {}
  for policy in remote.shards do
    let scopeId := (policy.project, policy.jobset)
    unless jobsets.any (fun jobset => (jobset.project, jobset.name) == scopeId) do
      throw (IO.userError "shard policy does not name a configured jobset")
    if plans.contains scopeId || remote.profiles.any (fun profile => (profile.project, profile.jobset) == scopeId) then
      throw (IO.userError "configure one evaluation policy per jobset")
    IO.ofExcept policy.plan.validate
    plans := plans.insert scopeId policy.plan
  for jobset in jobsets do
    unless plans.contains (jobset.project, jobset.name) do
      let some evaluator := single
        | throw (IO.userError "a non-sharded jobset requires a configured evaluator")
      let profile ← configuredProfile remote jobset
      let expected ← profileBinding profile evaluator fallback
      if let some alternatives := remote.namedQueue.bind (·.evaluationPlacements) then
        for placement in alternatives do
          let some route := routes.find? (·.authority == placement.authority)
            | throw (IO.userError "missing scheduled evaluator route")
          let binding ← profileBinding profile route fallback
          unless binding == expected do
            throw (IO.userError "scheduled evaluator routes require the same profile binding")
  if let some reservations := remote.reservations then
    unless !reservations.pool.trimAscii.isEmpty && 0 < reservations.slots &&
        reservations.slots < UInt64.size do
      throw (IO.userError "shared realization requires a named pool and positive uint64 slot limit")
    if workers.any (·.any (·.slots < reservations.slots)) then
      throw (IO.userError "the shared realization limit must fit every configured worker's limit")
  let runtime ← if remote.namedQueue.isSome || remote.headlessReconciliation then pure none else
    direct.mapM fun config => do return (← config.runtime, config.tools.store)
  let authorities := remote.shards.foldl (fun names policy => names ++ policy.plan.workers.map (·.authority))
    routeNames
  let managedEvaluation := remote.profiles.any (·.managedExecution.getD false)
  if managedEvaluation && remote.evaluationAdmission.isNone && remote.namedQueue.isNone then
    throw (IO.userError "managed evaluator routes require an evaluator reservation pool")
  let attached ← remote.triggerRegistry.mapM fun route => do
    let some (sqlite, database) := shardDatabase
      | throw (IO.userError "no colocated trigger registry is configured")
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
      let some (sqlite, database) := shardDatabase | throw (IO.userError "no SQLite queue source")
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
    let some evaluator := single | throw (IO.userError "No single evaluator is configured")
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
    let some (access, policy) := service.stores.notifications
      | throw (IO.userError "missing pinned PostgreSQL publisher")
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
      use { gateway with
        restart
        catalog
        operations := service.operations evaluators
        steps := service.steps
        history := service.durable.history service.targets
        historyPage := service.durable.historyPage service.targets
        jobPage := service.durable.jobPage service.targets
        run := service.durable.readHistory service.targets service.readRun }

/-- Validate the static route and launch bindings before a scheduled
gateway attempts to open any of its protected histories. -/
def validateScheduledGateway (jobsets : Array Jobset) (remote : RemoteConfig) : IO RemoteEvaluator := do
  validateJobsets jobsets
  let some route := remote.evaluator | throw (IO.userError "missing scheduled evaluator")
  unless !route.authority.trimAscii.isEmpty && Hydra.Transport.Grpc.validClientHost route.host &&
      route.port > 0 && route.port < UInt16.size && remote.retainedEvaluators.isEmpty &&
      remote.shards.isEmpty && remote.triggerRegistry.isNone && remote.independentRegistry.isNone &&
      remote.reservations.isNone && remote.publication.isNone && remote.notifications.isNone &&
      remote.namedQueue.isNone && remote.realizationWorker.isNone && remote.evaluationAdmission.isNone &&
      !remote.headlessReconciliation && !remote.plannedRealization && !remote.readGrants do
    throw (IO.userError "expected one exclusive scheduled gateway and IPv4 or DNS evaluator")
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
    (holdReader : Option (UInt64 × IO (Array (UInt64 × Nat))) := none) : IO Hydra.Jobset.Service := do
  let route ← validateScheduledGateway jobsets remote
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
    let observer := if historical then mounted else none
    let some (grant, rows, result) ← RemoteEvaluator.inspect #[route] scheduled.evaluation r remote.reconstructionBytes
      | return displayRun r ⟨.pending, some "Awaiting an evaluator grant"⟩ #[] (.pending none) none
    let (evaluation, marker) := classifyEvaluation result
    let started ← IO.monoMsNow
    let pending ← rows.mapM fun (intent, key) => scheduledBuild scheduled observer started intent key (some (r, grant))
    let accounting ← match marker with
      | some (terminal, session) => readAccounting accounts recovery r (some grant) session terminal rows
      | none => pure (.pending none)
    let deadline := (← IO.monoMsNow) + 1000
    let builds ← pending.mapM (·.finish deadline)
    let shown ← match observer with
      | none => pure builds
      | some o => NamedPublication.enrich o.deadlineMs pending builds
    return displayRun r evaluation shown accounting none
  let readHolds : IO (Option (Array RouteHold)) := OptionT.run do
    let (claimant, read) ← OptionT.mk (pure holdReader)
    let counts ← OptionT.lift read.toBaseIO
    let raw ← OptionT.mk (pure counts.toOption)
    OptionT.mk (pure (NamedQueue.checkedHolds #[claimant] raw))
  let gateway := durable.gateway list (durable.readDetail jobsets (readRun false)) (fun _ => pure false)
  return { gateway with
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
  unless remote.namedQueue.isSome && remote.triggerRegistry.isNone &&
      !capability.receiver.trimAscii.isEmpty && capability.deadlineMs > 0 do
    throw (IO.userError "named publication requires a colocated named queue, receiver and positive deadline")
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
private def RemoteService.withAdmission (service : RemoteService)
    (controller : NativeAdmission.Controller) (use : IO α) : IO α := do
  let scopes := service.targets.map fun jobset => (jobset.project, jobset.name)
  let task ← BaseIO.asTask (prio := .dedicated) do
    while !(← IO.checkCanceled) do
      let pass := controller.run service.durable scopes service.stores.intents service.evaluator.available
      if let .error cause ← pass.toBaseIO then
        discard <| (IO.eprintln s!"hydra-web-gateway: realization admission failed: {cause}").toBaseIO
      IO.sleep 2000
  try service.withPolling use
  finally IO.cancel task

/-- Poll retained triggers without exposing a web listener. In planned mode
one controller loop proposes grants and another revisits registered work.
Every replica uses the same registration history and reservation pools. -/
def withReconciliation (config : Config) (remote : RemoteConfig) (use : IO α)
    (planner : Option NativeAdmission.Planner := none) : IO α := do
  unless remote.headlessReconciliation do
    throw (IO.userError "expected remote.headlessReconciliation = true")
  unless remote.plannedRealization == config.realizationPlanner.isSome &&
      remote.plannedRealization == planner.isSome do
    throw (IO.userError "plannedRealization and the controller realizationPlanner must be enabled together")
  let service ← configureRemoteService config.jobsets remote (some config.tools.iets)
    (some { config with realizationPlanner := none }) (.active remote.advanceWorker planner)
  let some controller := service.stores.driver.bind (·.admission) | return ← service.withPolling use
  service.withAdmission controller use

end Hydra.Web.Jobsets
