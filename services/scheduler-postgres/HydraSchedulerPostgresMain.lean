module

import HydraAdmission.AdmissionLoop
import HydraAdmission.AdmissionReport
import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.Evidence
import HydraCompletionPostgres.ResourceReserved
import HydraQueue.Directory.ExecutorDirectory
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticity.WarmPool
import HydraElasticity.WarmPool.Host
import HydraElasticitySystemd.WarmPool
import HydraElasticitySchedulerPostgres.WarmPool.PostgresHost
import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
import HydraFoundation.Cli
import HydraFoundation.Distinct
import HydraFoundation.Hex
import HydraElasticityPostgres.Managed
import HydraElasticityPostgres.Managed.Intake
import HydraNixExecution.LaunchScope
import HydraNixExecution.NativeResult
import HydraPlacement.Snapshot
import HydraPlacementRpc.Grpc
import HydraPlacementRpc.RemotePlanner
import HydraQueue.NamedRealizationConsumer.Route
import HydraQueueNix.DurableQueue.RealizationEligibility
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgres.NamedRealizationConsumer
import HydraQueuePostgres.RegistrationAdmission
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraWorkerRecovery.TerminationEvidence
import Std.Async.Signal
import Std.Async.Timer

/-! Visit existing holds or schedule work on preconfigured authorities. Configuration
selects the owner and its services, never an individual job or grant. -/

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer Hydra.Controller.SchedulerPostgresHost
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Lean (FromJson Json fromJson?)

-- The ordinary issuer is independent of worker activation, dispatch and
-- delivery. Installation and retention of each original offer are separate.
private structure ReconcileConfig where
  registry : Hydra.Sql.Postgres.ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  evaluationScopes : Array String
  ledger : Hydra.Sql.Postgres.ServiceTarget
  ledgerHistory : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  admissionBatch : Nat
  deriving FromJson

private def ReconcileConfig.read (json : Json) : IO ReconcileConfig := do
  let allowed := #["registry", "evaluationOrigin", "realizationOrigin", "evaluationScopes",
    "ledger", "ledgerHistory", "pool", "resourceLimits", "admissionBatch"]
  let c : ReconcileConfig ← IO.ofExcept <| Hydra.Config.decodeStrictObj json allowed
    (fun _ => Hydra.Config.Validate.ofExcept (fromJson? json))
    (s!"unsupported reconcile field: {·}")
  unless 0 < c.admissionBatch && c.admissionBatch ≤ 256 do
    throw (IO.userError "expected admissionBatch in 1 through 256")
  return c

-- Observation transactions are READ ONLY even on the primary. Check the
-- selected server in the same session, including for an empty source page.
private def reconcile (c : ReconcileConfig) (psql : System.FilePath) : IO Unit := do
  let source := (c.registry.connection psql).primaryTransaction
  let writer := (c.ledger.connection psql).primaryTransaction
  let store ← ResourceReservedPostgres.reopen writer c.pool c.resourceLimits c.ledgerHistory
  let some pin := store.authority.lineage | throw (IO.userError "missing named history")
  let roster : DurableQueue.PostgresAdmission.Identity.Config :=
    ⟨pin, ⟨c.evaluationOrigin, c.realizationOrigin⟩, c.pool, c.resourceLimits, c.evaluationScopes, none, none⟩
  let report ← AdmissionReport.Session.open c.ledgerHistory c.pool .inline
  let .stopped ← DurableQueue.PostgresAdmission.Identity.runOnce source writer roster
      c.admissionBatch "ordinary" (fun snapshot => pure snapshot.plan) (fun events => do
        report.finish 0 events
        for event in events do
          if let some cause := event.unavailable then throw cause)
    | throw (IO.userError "interrupted ordinary admission")

private structure Config where
  registry : Hydra.Sql.Postgres.ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  evaluationScopes : Array String
  ledger : Hydra.Sql.Postgres.ServiceTarget
  ledgerHistory : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  workerLedger : Hydra.Sql.Postgres.ServiceTarget
  workerHistory : String
  workerPool : String
  workerSlots : Nat
  worker : String
  token : String
  route : Route
  profile : String
  systems : Array String
  realizationBatch : Nat
  deriving FromJson

private def routeEndpoint (r : Route) : Hydra.Transport.Grpc.Endpoint :=
  ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩

private def Config.endpoint (c : Config) : Except String Hydra.Transport.Grpc.Endpoint := do
  let r := c.route
  unless r.valid && Hydra.Transport.Grpc.validClientHost r.host do
    throw "expected an IPv4 or DNS worker endpoint with a valid port and positive deadline"
  unless !c.worker.trimAscii.isEmpty && !c.workerPool.trimAscii.isEmpty &&
      0 < c.workerSlots && c.workerSlots < UInt64.size &&
      !c.profile.trimAscii.isEmpty && !c.systems.isEmpty && c.systems.all (!·.trimAscii.isEmpty) do
    throw "expected a dedicated worker, managed pool, profile and eligible systems"
  unless 0 < c.realizationBatch && c.realizationBatch ≤ 1024 do
    throw "expected realizationBatch in 1 through 1024"
  return routeEndpoint r

private def Config.policy (c : Config) (nix nixStore : System.FilePath) : Execution.Policy where
  prepare handle := do
    let scope : Hydra.Agent.LaunchScope.Scope :=
      ⟨c.profile, ⟨nixStore, "local"⟩, ⟨nixStore, "local"⟩, "/nix/store", c.systems⟩
    let ⟨_, launch⟩ ← IO.ofExcept (Hydra.Agent.LaunchScope.resolve scope handle.dispatch.descriptor)
    discard <| launch.prepare nix
  accepts handle bytes := (Hydra.Agent.NativeResult.read handle bytes).isSome

private def run (c : Config) (psql nix nixStore : System.FilePath) : IO Unit := do
  let endpoint ← IO.ofExcept c.endpoint
  let source := (c.registry.connection psql).transaction
  let writer := (c.ledger.connection psql).transaction
  let ordinary ← ResourceReservedPostgres.reopen writer c.pool c.resourceLimits c.ledgerHistory
  let some pin := ordinary.authority.lineage | throw (IO.userError "missing named history")
  let authority := Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixedService (c.workerLedger.connection psql)
  let pool ← Postgres.Evidence.reopenManagedPool authority c.workerPool c.workerSlots.toUInt64 c.workerHistory
  let round : Round :=
    ⟨source, writer, ⟨pin, ⟨c.evaluationOrigin, c.realizationOrigin⟩, c.pool, c.resourceLimits,
      c.evaluationScopes, none, none⟩, ⟨c.workerHistory, c.token, c.worker, c.route.claimant⟩, pool,
      c.policy nix nixStore, WorkerDispatch.ScopedTransport.viaGrpc
        (WorkerDispatch.ScopedTransport.endpointCall endpoint)⟩
  round.runOnce c.realizationBatch

-- Serial passes never accumulate timer ticks. Stop during the pause or
-- after the in-flight pass has finished.
open Std.Async in
private def poll (label : String) (interval : Nat) (pass : IO Unit) : IO Unit := do
  let terminate ← Signal.Waiter.mk .sigterm false
  let interrupt ← Signal.Waiter.mk .sigint false
  let stop : Array (Selectable Bool) := #[
    .case terminate.selector fun () => pure true,
    .case interrupt.selector fun () => pure true]
  try
    discard terminate.wait
    discard interrupt.wait
    if ← IO.checkCanceled then return
    (do
      repeat
        if (← Selectable.tryOne stop).isSome then return
        try pass
        catch cause => IO.eprintln s!"hydra-scheduler-postgres: {label}: {cause}"
        if (← Selectable.tryOne stop).isSome then return
        let delay ← Selector.sleep (.ofNat interval)
        if ← Selectable.one (stop.push (.case delay fun () => pure false)) then return
      : Async Unit).block
  finally
    terminate.stop
    interrupt.stop

-- One serial driver per independently supervised history. Reopen on
-- every pass. Neither a slow pass nor its failures enqueue timer ticks.
private def pollWarm (c : WarmConfig) (config : AdmissionConfig) (psql nixStore : System.FilePath)
    (interval : Nat) : IO Unit := do
  c.validate
  unless 0 < interval && interval < UInt32.size && 0 < c.realizationBatch &&
      c.realizationBatch ≤ 1024 && 0 < config.admissionBatch && config.admissionBatch ≤ 256 &&
      !config.worker.trimAscii.isEmpty do
    throw (IO.userError "invalid managed warm worker, page bounds or positive uint32 poll interval")
  (c.postgres.connection psql).validate
  (config.registry.connection psql).validate
  poll "managed warm pass" interval (runWarm c psql nixStore (some config))

private def advertiseRoute (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config) (r : Route) :
    IO (Option Hydra.Agent.WorkerInstance) :=
  WarmPool.Postgres.Managed.advertise tx fleet r.claimant ⟨r.host, r.port⟩
    (Hydra.Agent.Grpc.RouteCheck.clientInstance (routeEndpoint r) (fleet.route r.claimant))

-- The instance comes from the protected gate. The serving listener must
-- confirm that particular instance before the directory can change.
private def advertiseWarm (psql file : System.FilePath) (once : Bool) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let (c, controlled, interval) ← IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
    (fun c controlled interval => (c, controlled, interval)) <$>
      Hydra.Config.Validate.ofExcept (fromJson? (α := WarmConfig) json) <*>
      Hydra.Config.fieldD fields "controlledIntake" false <*>
      Hydra.Config.fieldD fields "interval" 1000
  c.validate
  if c.controllerTerm.isSome || controlled then
    throw (IO.userError "managed refresh requires the intake owner")
  unless 0 < interval && interval < UInt32.size do throw (IO.userError "invalid advertisement interval")
  let r := c.route
  let fleet : WarmPool.Postgres.Config :=
    ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩
  let service := c.postgres.connection psql
  service.validate
  let pass : IO Unit := do
    let changed ← advertiseRoute service.transaction fleet r
    if changed.isSome then IO.println "advertised"
    else if once then IO.println "unchanged"
  if once then pass else poll "managed warm advertisement" interval pass

private structure GroupConfig where
  groupedManaged : Bool
  reserveWhileCold : Option Bool := none
  project : String
  jobset : String
  managedWarmQueue : NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config
  routes : Array Route
  admissionBatch : Nat
  realizationBatch : Nat
  interval : Option Nat := none
  remotePlanner : Option Hydra.Scheduler.RemotePlanner := none
  deriving FromJson

private def validGroupScalarHeader (groupedManaged : Bool) (interval : Option Nat)
    (admissionBatch : Nat) : Bool :=
  groupedManaged && 0 < interval.getD 1000 && interval.getD 1000 < UInt32.size &&
  0 < admissionBatch && admissionBatch ≤ 256

private def validGroupRoutes (routes : Array Route) : Bool :=
  routes.size > 1 && routes.all (fun r => r.valid && Hydra.Transport.Grpc.validClientHost r.host)

private def validateGroupQueue (routes : Array Route)
    (q : NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config) : Except String Unit := do
  let d := q.destination
  unless d.registry.service == d.ledger.service && d.registry.serviceFile == d.ledger.serviceFile do
    throw "invalid grouped managed configuration"
  unless validGroupRoutes routes &&
      q.rule.placements.map (·.claimant) == routes.map (·.claimant) &&
      q.rule.storeDir == "/nix/store" && q.rule.originStore == "local" &&
      q.rule.placements.all (fun p => p.targetStore == "local" &&
        Hydra.Agent.LaunchDescriptor.validProfile p.profile) do
    throw "expected ordered live managed worker routes"
  discard <| NamedEvaluationMaterialization.PlacementSet.validate q.rule
  NamedPlacement.validate d.resourceLimits q.rule.storeDir q.rule.originStore
    q.rule.output q.rule.placements

private def GroupConfig.read (raw : Json) : Except String GroupConfig :=
  let only := fun j allowed =>
    Hydra.Config.onlyFieldsJson j allowed (s!"unsupported managed group field: {·}") (allowNull := false)
  Hydra.Config.decodeObj raw fun fields =>
    let topFields := only raw #["groupedManaged", "reserveWhileCold", "project",
      "jobset", "host", "port", "scalerElection", "managedWarmQueue", "routes",
      "admissionBatch", "realizationBatch", "interval", "remotePlanner"]
    let queueCheck := Hydra.Config.fieldWith fields "managedWarmQueue" fun queueJson =>
      match queueJson.getObj? with
      | .error err => .fail err
      | .ok queue =>
        only queueJson #["evaluator", "destination", "wireHistory", "scope",
          "evaluationPlacement", "rule"] *>
        Hydra.Config.fieldWith queue "evaluator" (only · #["registry", "ledger",
          "evaluationOrigin", "realizationOrigin", "ledgerHistory", "pool", "resourceLimits",
          "invocationRange"]) *>
        Hydra.Config.fieldWith queue "destination" (only · #["registry", "ledger",
          "evaluationOrigin", "realizationOrigin", "ledgerHistory", "pool", "resourceLimits"])
    let routesCheck := Hydra.Config.fieldWith fields "routes"
      (Hydra.Config.decodeArray · (only · #["claimant", "host", "port", "timeoutMs"]))
    ((Hydra.Config.Validate.ofExcept (fromJson? (α := GroupConfig) raw)) <*
        topFields <* queueCheck <* routesCheck).andThen fun c =>
      let validTop := !c.project.isEmpty && !c.jobset.isEmpty &&
        validGroupScalarHeader c.groupedManaged c.interval c.admissionBatch
      (Hydra.Config.Validate.guard validTop "invalid grouped managed configuration" *>
        Hydra.Config.Validate.ofExcept (validateGroupQueue c.routes c.managedWarmQueue)).map
        fun _ => c

private structure SharedLaneConfig where
  project : String
  jobset : String
  managedWarmQueue : NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config
  deriving FromJson

private structure SharedGroupConfig where
  groupedManaged : Bool
  reserveWhileCold : Option Bool := none
  lanes : Array SharedLaneConfig
  routes : Array Route
  admissionBatch : Nat
  realizationBatch : Nat
  interval : Option Nat := none
  remotePlanner : Option Hydra.Scheduler.RemotePlanner := none
  deriving FromJson

private def SharedGroupConfig.read (raw : Json) : Except String SharedGroupConfig := do
  let c ← Hydra.Config.decodeStrictObj raw #["groupedManaged", "reserveWhileCold", "lanes", "routes",
    "admissionBatch", "realizationBatch", "interval", "remotePlanner"]
    (fun _ => Hydra.Config.Validate.ofExcept (fromJson? (α := SharedGroupConfig) raw))
    (s!"unsupported shared managed group field: {·}") (allowNull := false)
  unless c.lanes.size ≥ 2 &&
      validGroupScalarHeader c.groupedManaged c.interval c.admissionBatch &&
      validGroupRoutes c.routes do
    throw "invalid shared grouped managed configuration"
  let some first := c.lanes[0]? | throw "missing shared group lane"
  let fq := first.managedWarmQueue
  let fd := fq.destination
  unless (c.lanes.map fun l => (l.project, l.jobset)).allDistinct &&
      (c.lanes.map (·.managedWarmQueue.evaluator.ledgerHistory)).allDistinct do
    throw "shared grouped lanes require distinct jobsets and evaluator ledgers"
  for lane in c.lanes do
    let q := lane.managedWarmQueue
    let d := q.destination
    unless !lane.project.isEmpty && !lane.jobset.isEmpty &&
        d.ledgerHistory == fd.ledgerHistory && d.evaluationOrigin == fd.evaluationOrigin &&
        d.realizationOrigin == fd.realizationOrigin && d.pool == fd.pool &&
        d.resourceLimits == fd.resourceLimits && d.registry.service == fd.registry.service &&
        d.registry.serviceFile == fd.registry.serviceFile && d.ledger.service == fd.ledger.service &&
        d.ledger.serviceFile == fd.ledger.serviceFile &&
        q.wireHistory == fq.wireHistory && q.scope == fq.scope do
      throw "shared grouped lanes must bind to the exact same destination fleet and route order"
    validateGroupQueue c.routes q
  return c

private def findRoute (routes : Array Route) (claimant : UInt64) : IO Route := do
  let some r := routes.find? (·.claimant == claimant)
    | throw (IO.userError "unconfigured managed group route")
  return r

private def decodeHexTextIO (message encoded : String) : IO String := do
  let some value := (Hydra.Hex.decode encoded).bind String.fromUTF8?
    | throw (IO.userError message)
  return value

private def queryGroupRouteStatus (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (r : Route) : IO (RouteState × Option Hydra.Agent.WorkerInstance) := do
  unless fleet.claimants.contains r.claimant do
    throw (IO.userError "worker outside managed fleet")
  unless fleet.wireHistory.utf8ByteSize == 64 && (Hydra.Hex.decode fleet.wireHistory).isSome &&
      fleet.scope.utf8ByteSize == 64 && (Hydra.Hex.decode fleet.scope).isSome &&
      fleet.history.length == 32 && (Hydra.Hex.decode fleet.history).isSome &&
      !fleet.claimants.isEmpty && fleet.claimants.allDistinct do
    throw (IO.userError "invalid PostgreSQL warm pool identity, scope or roster")
  let w : ResourceReservedPostgres.HeldPage.Window :=
    ⟨fleet.history, fleet.pool, fleet.limits.qsort (fun a b => a.name < b.name), 0, 0, .managedWarm⟩
  let roster := String.intercalate "," ((fleet.claimants.qsort (· < ·)).toList.map toString)
  let bindHex := Hydra.Hex.encode w.binding
  let sql := s!"SELECT concat_ws(':',
      CASE WHEN EXISTS (
        SELECT 1 FROM hydra_resource_reserved.pool p
        JOIN hydra_resource_reserved.warm_fleet f USING (singleton, lineage, binding)
        WHERE p.singleton AND uuid_send(p.lineage) = decode('{fleet.history}', 'hex')
          AND p.binding = decode('{bindHex}', 'hex')
          AND to_regclass('hydra_resource_reserved.launches') IS NOT NULL
          AND f.wire_history = decode('{fleet.wireHistory}', 'hex')
          AND f.scope = decode('{fleet.scope}', 'hex')
          AND f.claimants = ARRAY[{roster}]::numeric[]
          AND f.claimants = ARRAY(SELECT claimant FROM hydra_resource_reserved.warm_workers ORDER BY claimant)
      ) THEN '1' ELSE '0' END,
      CASE WHEN EXISTS (
        SELECT 1 FROM hydra_executor_directory.pin
        WHERE history = decode('{fleet.wireHistory}', 'hex') AND activation = decode('{fleet.scope}', 'hex')
      ) THEN '1' ELSE '0' END,
      COALESCE(encode(w.instance, 'hex'), '-'),
      COALESCE(d.revision::text, '0'),
      COALESCE(encode(d.worker, 'hex'), ''),
      COALESCE(encode(d.host, 'hex'), ''),
      COALESCE(d.port::text, '0'),
      COALESCE(d.draining::int::text, '0'))
    FROM hydra_resource_reserved.warm_workers w
    LEFT JOIN hydra_executor_directory.roles d
      ON d.claimant = w.claimant AND d.journal = ''::bytea
    WHERE w.claimant = {r.claimant}"
  let reply ← tx sql true
  let [fleetOk, pinOk, gateHex, revText, workerHex, hostHex, portText, drainText] := reply.splitOn ":"
    | throw (IO.userError "missing or inconsistent managed route status")
  unless fleetOk == "1" do
    throw (IO.userError "missing, changed or superseded warm fleet")
  unless pinOk == "1" do
    throw (IO.userError "Wrong executor directory history or activation")
  let gate ← if gateHex == "-" then pure none else do
    let text ← decodeHexTextIO "invalid warm worker identity" gateHex
    pure (some (← IO.ofExcept (Hydra.Agent.WorkerInstance.parse text)))
  let some revision := revText.toNat? | throw (IO.userError "invalid executor directory revision")
  let some port := portText.toNat? | throw (IO.userError "invalid executor directory port")
  if workerHex.isEmpty then
    unless port == 0 && hostHex.isEmpty && drainText == "0" do
      throw (IO.userError "invalid executor directory row")
    let state := if gate.isNone && revision == 0 then RouteState.dormant else RouteState.disabled
    return (state, gate)
  let worker ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse (← decodeHexTextIO "invalid executor directory worker" workerHex))
  let host ← decodeHexTextIO "invalid executor directory host" hostHex
  unless revision > 0 && !host.trimAscii.isEmpty && 0 < port && port < UInt16.size &&
      (drainText == "1" || drainText == "0") do
    throw (IO.userError "invalid executor directory row")
  if drainText == "1" || host != r.host || port != r.port then
    return (.disabled, gate)
  match gate with
  | none => return (.dormant, none)
  | some actor =>
    if worker == actor then return (.serving, some actor)
    else return (.disabled, some actor)

private def groupOwner (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (sharedPool : WarmPool.Postgres.Managed.Pool)
    (nixStore : System.FilePath) (profile : String) (r : Route) : IO ManagedWarm.Owner := do
  let launch : Hydra.Agent.LaunchScope.Scope :=
    ⟨profile, ⟨nixStore, "local"⟩, ⟨nixStore, "local"⟩, "/nix/store", #[]⟩
  let endpoint := routeEndpoint r
  let route := fleet.route r.claimant
  let serving : IO (Option Hydra.Agent.WorkerInstance) := do
    let (state, gate) ← queryGroupRouteStatus tx fleet r
    return if state == .serving then gate else none
  let live : IO (Option Hydra.Agent.WorkerInstance) := OptionT.run do
    let actor ← OptionT.mk serving
    guard (← OptionT.lift <| Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint route actor)
    guard ((← OptionT.lift serving) == some actor)
    return actor
  return {
    writer := tx, pool := fleet.pool, limits := fleet.limits, store := sharedPool.store
    claimant := r.claimant, scope := fleet.scope
    supports work := decide (Hydra.Agent.LaunchScope.acceptsRoute launch work)
    challenge := return (← live).isSome
    verify row := do
      let some actor ← live | throw (IO.userError "unconfirmed managed group actor")
      let h := ManagedObservation.dispatch row.call row.assignment
      match ← sharedPool.journal.read h.key h.dispatch with
      | .unrecorded => pure ()
      | .claimed =>
        let some j := sharedPool.journal.managed | throw (IO.userError "missing managed journal")
        let some claim ← j.read h.key h.dispatch | throw (IO.userError "missing managed claim")
        let claimantPool ← WarmPool.Postgres.Managed.reopen tx fleet r.claimant
        unless (← claimantPool.readLaunchableAt route actor h.key h.dispatch claim.identity).isSome do
          throw (IO.userError "changed managed execution")
      | _ => throw (IO.userError "retired managed execution")
    transport := WorkerDispatch.ScopedTransport.viaGrpc (WorkerDispatch.ScopedTransport.endpointCall endpoint)
    accept handle bytes := (Hydra.Agent.NativeResult.read handle bytes .named).isSome }

private structure GroupEnv where
  config : GroupConfig
  psql : System.FilePath

private def openGroupContext (env : GroupEnv) (guarded : Bool) :
    IO (NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink × WarmPool.Postgres.Config) := do
  let c := env.config
  ManagedWarm.validateInventoryBatch c.realizationBatch
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let e ← q.evaluator.open env.psql #[scope] .ordinary
  let d ← q.destination.open env.psql #[] .managedWarm
  let tx : Postgres.Transaction :=
    if guarded then
      let writer := (q.destination.ledger.connection env.psql).primaryTransaction
      fun sql ro => writer (WarmPool.Postgres.Managed.plainGuard ++ sql) ro
    else (q.destination.ledger.connection env.psql).transaction
  let roWrap (read : String → IO String) : Postgres.Transaction :=
    if guarded then fun sql _ => read sql
    else Hydra.Sql.Postgres.readOnlyTx "write during claimed-loss replanning observation" read
  let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
    ⟨⟨roWrap e.source, roWrap e.ledger, e.config⟩, ⟨tx, tx, d.config⟩,
      ⟨q.wireHistory, q.scope⟩, q.rule⟩
  let fleet : WarmPool.Postgres.Config :=
    ⟨d.config.pin.identity, q.wireHistory, d.config.pool, d.config.limits, q.scope,
      c.routes.map (·.claimant)⟩
  return (link, fleet)

-- Compare the complete installation before any publication. Read the directory
-- and fleet observations once, probe only routes needing advertisement in
-- parallel, and refresh each confirmed role independently.
private def advertiseGroupM (once : Bool) : ReaderT GroupEnv IO Unit := fun env => do
  let (link, fleet) ← openGroupContext env true
  NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
  let tx := link.destination.writer
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let snapshot ← directory.read
  let observations ← WarmPool.Postgres.Managed.inspect tx fleet
  let mut candidates : Array (Route × Hydra.Agent.WorkerInstance × Nat × ExecutorDirectory.Address) := #[]
  let mut failures := #[]
  for r in env.config.routes do
    let some (_, _, demand) := observations.find? (fun obs => obs.1 == r.claimant)
      | failures := failures.push s!"claimant {r.claimant}: missing warm pool observation"
        continue
    let some actor := demand.admitted | continue
    let role := ExecutorDirectory.Role.realization r.claimant
    let address : ExecutorDirectory.Address := ⟨r.host, r.port⟩
    let revision := snapshot.revision role
    let needsAdv := match snapshot.lookup role with
      | none => revision == 0
      | some entry => !entry.draining && entry.route == address && entry.worker != actor
    if needsAdv then
      candidates := candidates.push (r, actor, revision, address)
  let probeTasks ← candidates.mapM fun (r, actor, _, _) =>
    IO.asTask (prio := .dedicated) <|
      Hydra.Agent.Grpc.RouteCheck.clientInstance (routeEndpoint r) (fleet.route r.claimant) actor
  let probeResults ← probeTasks.mapM (fun t => (IO.wait t : IO (Except IO.Error Bool)))
  let mut outcomes : Array (UInt64 × Except String Bool) := #[]
  for ((r, actor, revision, address), probeResult) in candidates.zip probeResults do
    match probeResult with
    | .error err => outcomes := outcomes.push (r.claimant, .error s!"{err}")
    | .ok false => outcomes := outcomes.push (r.claimant, .error "unconfirmed managed worker instance")
    | .ok true =>
      match ← (WarmPool.Postgres.Managed.refreshPlain tx fleet r.claimant revision actor address).toBaseIO with
      | .ok true => outcomes := outcomes.push (r.claimant, .ok true)
      | .ok false => outcomes := outcomes.push (r.claimant, .error "managed directory comparison failed")
      | .error err => outcomes := outcomes.push (r.claimant, .error s!"{err}")
  for r in env.config.routes do
    if let some (_, outcome) := outcomes.find? (fun pair => pair.1 == r.claimant) then
      match outcome with
      | .ok true => IO.println s!"claimant {r.claimant}: advertised"
      | .ok false => if once then IO.println s!"claimant {r.claimant}: unchanged"
      | .error err => failures := failures.push s!"claimant {r.claimant}: {err}"
    else if once && !failures.any (·.startsWith s!"claimant {r.claimant}: ") then
      IO.println s!"claimant {r.claimant}: unchanged"
  unless failures.isEmpty do throw (IO.userError (String.intercalate "\n" failures.toList))

private def groupRouteState (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (r : Route) : IO RouteState :=
  (·.1) <$> queryGroupRouteStatus tx fleet r

private def coldRoutePred (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (routes : Array Route) (target : RouteState) : UInt64 → IO Bool := fun claimant => do
  return (← groupRouteState tx fleet (← findRoute routes claimant)) == target

private def groupColdHooks (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (routes : Array Route) (firstClaimant : UInt64) (cold : Bool) :=
  let attach := fun guarded => do
    let pool ← WarmPool.Postgres.Managed.reopen guarded fleet firstClaimant
    return (pool.store, pool.capacity)
  let admissible := if cold then some fun claimant => do
    return !(← coldRoutePred tx fleet routes .disabled claimant)
    else none
  let deferCold := if cold then some (coldRoutePred tx fleet routes .dormant) else none
  (attach, admissible, deferCold)

private def runGroupFleet (psql nixStore : System.FilePath)
    (lanes : Array SharedLaneConfig) (routes : Array Route) (cold : Bool)
    (admissionBatch realizationBatch : Nat) (remotePlanner : Option Hydra.Scheduler.RemotePlanner) : IO Unit := do
  ManagedWarm.validateInventoryBatch realizationBatch
  let some firstLane := lanes[0]? | throw (IO.userError "missing group lane")
  let fq := firstLane.managedWarmQueue
  let dHist ← fq.destination.open psql #[] .managedWarm
  let writer := (fq.destination.ledger.connection psql).primaryTransaction
  let tx : Postgres.Transaction := fun sql ro => writer (WarmPool.Postgres.Managed.plainGuard ++ sql) ro
  let claimants := routes.map (·.claimant)
  let fleet : WarmPool.Postgres.Config :=
    ⟨dHist.config.pin.identity, fq.wireHistory, dHist.config.pool, dHist.config.limits, fq.scope, claimants⟩
  let some firstClaimant := claimants[0]? | throw (IO.userError "missing group claimant")
  let sharedPool ← WarmPool.Postgres.Managed.reopen tx fleet firstClaimant
  let owners ← (routes.zip fq.rule.placements).mapM fun (r, p) => groupOwner tx fleet sharedPool nixStore p.profile r
  let builtLanes ← lanes.mapM fun l => do
    let q := l.managedWarmQueue
    let scope := (Lean.toJson (l.project, l.jobset)).compress
    let e ← q.evaluator.open psql #[scope] .ordinary
    let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
      ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩, ⟨tx, tx, dHist.config⟩,
        ⟨q.wireHistory, q.scope⟩, q.rule⟩
    return ({
      rule := q.rule
      policyBytes := if lanes.size > 1 then
        some (NamedEvaluationMaterialization.Postgres.ScheduledObservation.groupPolicyBytes link) else none
      verifyPolicy := NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
      authenticate := DurableQueue.PostgresAdmission.ManagedWarm.Group.authenticateTransfer
        link (NamedPlacement.encodeOffer dHist.config.limits) scope q.evaluationPlacement
    } : DurableQueue.PostgresAdmission.ManagedWarm.Lane)
  let (attach, admissible, deferCold) := groupColdHooks tx fleet routes firstClaimant cold
  let g : DurableQueue.PostgresAdmission.ManagedWarm.Group := {
    writer := tx, config := dHist.config, history := fq.wireHistory, scope := fq.scope
    claimants, owners, lanes := builtLanes, attach, admissible, deferCold }
  g.verify realizationBatch
  runBoth (do
    let adviser ← remotePlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
    g.admit admissionBatch (fun snapshot => do
      if let some request := adviser then
        if !snapshot.requests.isEmpty then request snapshot else return snapshot.plan
      else return snapshot.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause))
    fun _ => g.visitPage realizationBatch

private def replanSetup (link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink)
    (fleet : WarmPool.Postgres.Config) (tx : Postgres.Transaction)
    (c : GroupConfig) (triggerId : String) :
    IO (RealizationHandoff.SelectedIntent × Hydra.Completion.Key × (UInt64 → IO Bool)) := do
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse q.rule.authority)
  let some (_, some (item, key)) ← NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectAnyGroup
      link (NamedPlacement.encodeOffer link.destination.config.limits) scope triggerId.toUTF8 q.evaluationPlacement id
    | throw (IO.userError "missing grouped realization for trigger")
  let cold := c.reserveWhileCold.getD false
  let admissible : UInt64 → IO Bool := fun claimant => do
    let state ← groupRouteState tx fleet (← findRoute c.routes claimant)
    return if cold then state != .disabled else state == .serving
  return (item, key, admissible)

private def printReplanned (who op : UInt64) (assign : Hydra.Completion.Authorized.Assignment) : IO Unit :=
  IO.println (Json.mkObj [("action", "replanned"), ("claimant", Lean.toJson (toString who)),
    ("operation", Lean.toJson (toString op)), ("assignment", Lean.toJson assign)]).compress

private def runGroupReplan (env : GroupEnv) (guarded : Bool) (triggerId : String)
    (act : Postgres.Transaction → DurableQueue.PostgresAdmission.Identity.Config →
      NamedEvaluationMaterialization.Rule → String → String →
      RealizationHandoff.SelectedIntent → Hydra.Completion.Key → (UInt64 → IO Bool) →
      WarmPool.Postgres.Config → IO Unit) : IO Unit := do
  let c := env.config
  let (link, fleet) ← openGroupContext env guarded
  let tx := link.destination.writer
  let q := c.managedWarmQueue
  let (item, key, admissible) ← replanSetup link fleet tx c triggerId
  act tx link.destination.config q.rule q.wireHistory q.scope item key admissible fleet

private def replanUnusedGroupM (triggerId : String) (targetClaimant : UInt64)
    (fallback : Option UInt64) : ReaderT GroupEnv IO Unit := fun env =>
  runGroupReplan env true triggerId fun tx cfg rule hist scope item key admissible fleet => do
    let openPool (claimant : UInt64) := do
      let pool ← WarmPool.Postgres.Managed.reopen tx fleet claimant
      return (pool.journal, pool.store)
    match ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireAndReplan
        tx cfg hist scope rule item key targetClaimant fallback admissible openPool with
    | .claimed => IO.println "claimed"
    | .retiredUnused => IO.println "retired-unused"
    | .replanned who op assign => printReplanned who op assign

private inductive LostEvidenceSpec where
  | podDefault
  | host (provider instanceId proof : String)
  | raw (evidence : String)

private def replanLostGroupM (triggerId : String) (targetClaimant : UInt64)
    (vanishedText : String) (spec : LostEvidenceSpec) (fallback : Option UInt64) :
    ReaderT GroupEnv IO Unit := fun env => do
  let vanishedActor ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse vanishedText)
  let ev ← IO.ofExcept <| match spec with
    | .podDefault => .ok (Hydra.Agent.TerminationEvidence.podTerminated vanishedActor)
    | .host provider inst proof =>
      Hydra.Agent.TerminationEvidence.parseFor vanishedActor
        s!"host-terminated:{provider}:{inst}:{vanishedActor.text}:{proof}"
    | .raw rawEvidence =>
      Hydra.Agent.TerminationEvidence.parseFor vanishedActor rawEvidence
  let evidence := ev.render
  runGroupReplan env false triggerId fun tx cfg rule hist scope item key admissible fleet => do
    let openPool (claimant : UInt64) := do
      let pool ← WarmPool.Postgres.Managed.reopen tx fleet claimant
      return (pool.journal, pool.store, pool.readInstance)
    match ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireClaimedAndReplan
        tx cfg hist scope rule item key targetClaimant vanishedActor evidence
        fallback admissible openPool with
    | .unrecorded => IO.println "unrecorded"
    | .wrongActor => throw (IO.userError "recorded launch belongs to a different worker instance")
    | .retiredClaimed => IO.println "retired-claimed"
    | .replanned who op assign => printReplanned who op assign

private def usage :=
  "usage: hydra-scheduler-postgres (reconcile | execute-realizations | visit-managed-warm) CONFIG --once | schedule-managed-warm-group CONFIG [--once] | schedule-managed-warm-shared-group CONFIG [--once] | replan-unused-managed-warm-group CONFIG TRIGGER_ID CLAIMANT [FALLBACK_CLAIMANT] | replan-lost-managed-warm-group CONFIG TRIGGER_ID CLAIMANT VANISHED_ACTOR [FALLBACK_CLAIMANT] [--host-termination PROVIDER INSTANCE PROOF | --termination-evidence RAW] | schedule-managed-warm CONFIG [--once] | " ++
  "refresh-managed-warm CONFIG REVISION INSTANCE | advertise-managed-warm CONFIG [--once] | " ++
  "advertise-managed-warm-group CONFIG [--once] | " ++
  "(install-managed-host | inspect-managed-host | inspect-managed-host-group) CONFIG | (reconcile-managed-host-group CONFIG --once) | (register-managed-host-group CONFIG CLAIMANT INVOCATION [--no-advertise] [--once]) | reconcile-managed-host CONFIG VERSION --once | " ++
  "(transfer-managed-host | confirm-managed-host) CONFIG VERSION NEXT_HOLDER"

private inductive SchedulerPostgresCommand where
  | installHost (file : System.FilePath)
  | inspectHost (file : System.FilePath)
  | inspectHostGroup (psql : String) (file : System.FilePath)
  | reconcileHostGroup (psql : String) (file : System.FilePath)
  | registerHostGroup (psql : String) (file : System.FilePath) (claimant : UInt64)
      (actor : String) (advertiseDirectory : Bool)
  | transferHost (psql file expected holder : String) (confirm : Bool)
  | reconcileHost (psql nixStore file expected : String)
  | advertiseWarm (psql file : System.FilePath) (once : Bool)
  | refreshWarm (psql file revision actor : String)
  | reconcile (psql file : System.FilePath)
  | visitWarm (psql nixStore file : System.FilePath)
  | advertiseGroup (psql file : System.FilePath) (once : Bool)
  | scheduleGroup (psql nixStore file : System.FilePath) (once : Bool)
  | scheduleSharedGroup (psql nixStore file : System.FilePath) (once : Bool)
  | scheduleWarm (psql nix nixStore file : System.FilePath) (once : Bool)
  | executeRealizations (psql nix nixStore file : System.FilePath)
  | replanUnused (psql file triggerId : String) (claimant : UInt64) (fallback : Option UInt64)
  | replanLost (psql file triggerId : String) (claimant : UInt64) (actor : String)
      (spec : LostEvidenceSpec) (fallback : Option UInt64)

private def parseClaimant (label text : String) : Except String UInt64 :=
  match text.toNat? with
  | some n => .ok n.toUInt64
  | none => .error s!"invalid {label} claimant"

private def parseLostTail : List String → Except String (LostEvidenceSpec × Option UInt64)
  | [] => .ok (.podDefault, none)
  | ["--host-termination", provider, inst, proof] => .ok (.host provider inst proof, none)
  | ["--host-termination", provider, inst, proof, fb] =>
    (.host provider inst proof, ·) <$> (some <$> parseClaimant "fallback" fb)
  | [fb, "--host-termination", provider, inst, proof] =>
    (.host provider inst proof, ·) <$> (some <$> parseClaimant "fallback" fb)
  | ["--termination-evidence", raw] => .ok (.raw raw, none)
  | ["--termination-evidence", raw, fb] =>
    (.raw raw, ·) <$> (some <$> parseClaimant "fallback" fb)
  | [fb, "--termination-evidence", raw] =>
    (.raw raw, ·) <$> (some <$> parseClaimant "fallback" fb)
  | [fb] => (.podDefault, ·) <$> (some <$> parseClaimant "fallback" fb)
  | _ => Hydra.Cli.failUsage usage

private def parseArgs : List String → Except String SchedulerPostgresCommand
  | psql :: nix :: nixStore :: cmd :: rest =>
    let optOnce (tail : List String) := Hydra.Cli.parseOptionalFlag usage "--once" tail
    let optFallback : List String → Except String (Option UInt64)
      | [] => .ok none
      | [fb] => some <$> parseClaimant "fallback" fb
      | _ => Hydra.Cli.failUsage usage
    match cmd, rest with
    | "install-managed-host", [file] => .ok (.installHost file)
    | "inspect-managed-host", [file] => .ok (.inspectHost file)
    | "inspect-managed-host-group", [file] => .ok (.inspectHostGroup psql file)
    | "reconcile-managed-host-group", [file, "--once"] => .ok (.reconcileHostGroup psql file)
    | "register-managed-host-group", [file, claimant, actor] =>
      (.registerHostGroup psql file · actor true) <$> parseClaimant "member" claimant
    | "register-managed-host-group", [file, claimant, actor, "--once"] =>
      (.registerHostGroup psql file · actor true) <$> parseClaimant "member" claimant
    | "register-managed-host-group", [file, claimant, actor, "--no-advertise"] =>
      (.registerHostGroup psql file · actor false) <$> parseClaimant "member" claimant
    | "register-managed-host-group", [file, claimant, actor, "--no-advertise", "--once"] =>
      (.registerHostGroup psql file · actor false) <$> parseClaimant "member" claimant
    | "transfer-managed-host", [file, expected, holder] =>
      .ok (.transferHost psql file expected holder false)
    | "confirm-managed-host", [file, expected, holder] =>
      .ok (.transferHost psql file expected holder true)
    | "reconcile-managed-host", [file, expected, "--once"] =>
      .ok (.reconcileHost psql nixStore file expected)
    | "advertise-managed-warm", file :: tail => (.advertiseWarm psql file ·) <$> optOnce tail
    | "refresh-managed-warm", [file, revision, actor] => .ok (.refreshWarm psql file revision actor)
    | "reconcile", [file, "--once"] => .ok (.reconcile psql file)
    | "visit-managed-warm", [file, "--once"] => .ok (.visitWarm psql nixStore file)
    | "advertise-managed-warm-group", file :: tail => (.advertiseGroup psql file ·) <$> optOnce tail
    | "schedule-managed-warm-group", file :: tail =>
      (.scheduleGroup psql nixStore file ·) <$> optOnce tail
    | "schedule-managed-warm-shared-group", file :: tail =>
      (.scheduleSharedGroup psql nixStore file ·) <$> optOnce tail
    | "schedule-managed-warm", file :: tail =>
      (.scheduleWarm psql nix nixStore file ·) <$> optOnce tail
    | "execute-realizations", [file, "--once"] => .ok (.executeRealizations psql nix nixStore file)
    | "replan-unused-managed-warm-group", file :: t :: c :: tail =>
      .replanUnused psql file t <$> parseClaimant "target" c <*> optFallback tail
    | "replan-lost-managed-warm-group", file :: t :: c :: a :: tail =>
      let parsed := do
        let claimant ← parseClaimant "target" c
        let (spec, fb) ← parseLostTail tail
        return .replanLost psql file t claimant a spec fb
      parsed
    | _, _ => Hydra.Cli.failUsage usage
  | _ => Hydra.Cli.failUsage usage

private def runMode (label : String) (interval : Option Nat) (once : Bool) (pass : IO Unit) : IO Unit :=
  if once then pass else poll label (interval.getD 1000) pass

private def execute : SchedulerPostgresCommand → IO Unit
  | .installHost file => do WarmPool.Systemd.install (← HostConfig.read file).actuator
  | .inspectHost file => do IO.println (← WarmPool.Systemd.inspect (← HostConfig.read file).actuator)
  | .inspectHostGroup psql file => do
    IO.println (← SchedulerPostgresHost.Group.inspectGroup psql (← Hydra.Cli.readJsonFile file))
  | .reconcileHostGroup psql file => do
    IO.println (← SchedulerPostgresHost.Group.runGroupElection psql (← Hydra.Cli.readJsonFile file))
  | .registerHostGroup psql file claimant actor advertiseDirectory => do
    let parsed ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actor)
    let cfg ← Hydra.Cli.readJsonFile file
    IO.println (← SchedulerPostgresHost.Group.registerGroupMember psql cfg claimant parsed advertiseDirectory)
  | .transferHost psql file expected holder confirm => do
    IO.println (← handoff (← HostConfig.read file) psql expected holder confirm)
  | .reconcileHost psql nixStore file expected => do
    IO.println (← hostTurn (← HostConfig.read file) psql nixStore expected)
  | .advertiseWarm psql file once => advertiseWarm psql file once
  | .refreshWarm psql file revision actor => do
    refreshWarm psql (← Hydra.Cli.parseJsonFile file) revision actor
    IO.println "confirmed"
  | .reconcile psql file => do
    reconcile (← ReconcileConfig.read (← Hydra.Cli.parseJsonFile file)) psql
  | .visitWarm psql nixStore file => do
    let config : WarmConfig ← Hydra.Cli.readJsonFile file
    ManagedWarm.validateInventoryBatch config.realizationBatch
    runWarm config psql nixStore none
  | .advertiseGroup psql file once => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    let env : GroupEnv := ⟨c, psql⟩
    if once then (advertiseGroupM true).run env
    else runMode "managed group advertisement" c.interval false ((advertiseGroupM false).run env)
  | .scheduleGroup psql nixStore file once => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    runMode "managed group" c.interval once <|
      runGroupFleet psql nixStore #[⟨c.project, c.jobset, c.managedWarmQueue⟩]
        c.routes (c.reserveWhileCold.getD false) c.admissionBatch c.realizationBatch c.remotePlanner
  | .scheduleSharedGroup psql nixStore file once => do
    let c ← Hydra.Cli.readJsonWith file SharedGroupConfig.read
    runMode "managed shared group" c.interval once <|
      runGroupFleet psql nixStore c.lanes c.routes
        (c.reserveWhileCold.getD false) c.admissionBatch c.realizationBatch c.remotePlanner
  | .scheduleWarm psql nix nixStore file once => do
    let json ← Hydra.Cli.parseJsonFile file
    let c : WarmConfig ← IO.ofExcept (fromJson? json)
    let config ← AdmissionConfig.read c json nix nixStore
    if once then
      runWarm c psql nixStore (some config)
      if config.mode == .cold then IO.println "managed warm admission pass finished"
      else IO.println "managed warm admission and held visit finished"
    else
      let interval ← IO.ofExcept <| Hydra.Config.decodeObj json (Hydra.Config.fieldD · "interval" 1000)
      pollWarm c config psql nixStore interval
  | .executeRealizations psql nix nixStore file => do
    run (← Hydra.Cli.readJsonFile file) psql nix nixStore
  | .replanUnused psql file triggerId who fb => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    (replanUnusedGroupM triggerId who fb).run ⟨c, psql⟩
  | .replanLost psql file triggerId who actor spec fb => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    (replanLostGroupM triggerId who actor spec fb).run ⟨c, psql⟩

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatchWrappedAt 3 usage parseArgs (fun cmd => execute cmd *> pure 0)
