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
import HydraFoundation.Cli
import HydraFoundation.Distinct
import HydraElasticityPostgres.Managed
import HydraElasticityPostgres.Managed.Intake.Lease
import HydraElasticityPostgres.Managed.Registration
import HydraNixExecution.LaunchScope
import HydraNixExecution.NativeResult
import HydraPlacement.Snapshot
import HydraPlacementRpc.Grpc
import HydraPlacementRpc.RemotePlanner
import HydraQueue.NamedRealizationConsumer.Route
import HydraQueueNix.DurableQueue.RealizationEligibility
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgres.NamedRealizationConsumer.Round
import HydraQueuePostgres.RegistrationAdmission.Identity
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Shared
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Replan
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.WorkerDispatch.Grpc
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
  let c : ReconcileConfig ← IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
    let allowed := #["registry", "evaluationOrigin", "realizationOrigin", "evaluationScopes",
      "ledger", "ledgerHistory", "pool", "resourceLimits", "admissionBatch"]
    let check := fields.foldl (init := .ok ()) fun acc key _ =>
      if allowed.contains key then acc else acc *> .fail s!"unsupported reconcile field: {key}"
    check *> Hydra.Config.Validate.ofExcept (fromJson? (α := ReconcileConfig) json)
  unless 0 < c.admissionBatch && c.admissionBatch ≤ 256 do
    throw (IO.userError "expected admissionBatch in 1 through 256")
  return c

-- Observation transactions are READ ONLY even on the primary. Check the
-- selected server in the same session, including for an empty source page.
private def fixedWriter (service : Hydra.Sql.Postgres.Service) : Postgres.Transaction :=
  fun sql ro => service.transaction ("DO $writer$ BEGIN
    IF pg_is_in_recovery() OR current_setting('default_transaction_read_only') <> 'off' THEN
      RAISE EXCEPTION 'expected a writable primary';
    END IF;
  END $writer$;
  " ++ sql) ro

private def reconcile (c : ReconcileConfig) (psql : System.FilePath) : IO Unit := do
  let source := fixedWriter (c.registry.connection psql)
  let writer := fixedWriter (c.ledger.connection psql)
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
  return ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩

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
  let authority := Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixed (c.workerLedger.connection psql).client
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
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩
  WarmPool.Postgres.Managed.advertise tx fleet r.claimant ⟨r.host, r.port⟩
    (Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint (fleet.route r.claimant))

-- The instance comes from the protected gate. The serving listener must
-- confirm that particular instance before the directory can change.
private def advertiseWarm (psql file : System.FilePath) (once : Bool) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let (c, controlled, interval) ← IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
    let controlledCheck := match fields.get? "controlledIntake" with
      | none => .ok none
      | some v => some <$> Hydra.Config.Validate.ofExcept (fromJson? (α := Bool) v)
    (fun c controlled interval => (c, controlled, interval)) <$>
      Hydra.Config.Validate.ofExcept (fromJson? (α := WarmConfig) json) <*>
      controlledCheck <*>
      Hydra.Config.fieldD fields "interval" 1000
  c.validate
  if c.controllerTerm.isSome || controlled.getD false then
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

private def checkGroupFields (json : Json) (allowed : Array String) (errPrefix : String) :
    Hydra.Config.Validate String Unit :=
  match json.getObj? with
  | .error err => .fail err
  | .ok fields =>
    fields.foldl (init := .ok ()) fun acc k v =>
      if allowed.contains k && v != .null then acc
      else acc *> .fail s!"{errPrefix}: {k}"

private def GroupConfig.read (raw : Json) : Except String GroupConfig :=
  Hydra.Config.decodeObj raw fun fields =>
    let topFields := checkGroupFields raw #["groupedManaged", "reserveWhileCold", "project",
      "jobset", "host", "port", "scalerElection", "managedWarmQueue", "routes",
      "admissionBatch", "realizationBatch", "interval", "remotePlanner"] "unsupported managed group field"
    let queueCheck := Hydra.Config.fieldWith fields "managedWarmQueue" fun queueJson =>
      match queueJson.getObj? with
      | .error err => .fail err
      | .ok queue =>
        checkGroupFields queueJson #["evaluator", "destination", "wireHistory", "scope",
          "evaluationPlacement", "rule"] "unsupported managed group field" *>
        Hydra.Config.fieldWith queue "evaluator" (checkGroupFields · #["registry", "ledger",
          "evaluationOrigin", "realizationOrigin", "ledgerHistory", "pool", "resourceLimits",
          "invocationRange"] "unsupported managed group field") *>
        Hydra.Config.fieldWith queue "destination" (checkGroupFields · #["registry", "ledger",
          "evaluationOrigin", "realizationOrigin", "ledgerHistory", "pool", "resourceLimits"]
          "unsupported managed group field")
    let routesCheck := Hydra.Config.fieldWith fields "routes" fun arr =>
      Hydra.Config.decodeArray arr (checkGroupFields · #["claimant", "host", "port", "timeoutMs"]
        "unsupported managed group field")
    ((Hydra.Config.Validate.ofExcept (fromJson? (α := GroupConfig) raw)) <*
        topFields <* queueCheck <* routesCheck).andThen fun c =>
      let q := c.managedWarmQueue
      let d := q.destination
      let validTop := c.groupedManaged && !c.project.isEmpty && !c.jobset.isEmpty &&
        0 < c.interval.getD 1000 && c.interval.getD 1000 < UInt32.size &&
        0 < c.admissionBatch && c.admissionBatch ≤ 256 &&
        d.registry.service == d.ledger.service && d.registry.serviceFile == d.ledger.serviceFile
      let validRoutes := c.routes.size > 1 &&
        c.routes.map (·.claimant) == q.rule.placements.map (·.claimant) &&
        c.routes.all (fun r => r.valid && Hydra.Transport.Grpc.validClientHost r.host) &&
        q.rule.storeDir == "/nix/store" && q.rule.originStore == "local" &&
        q.rule.placements.all (fun p => p.targetStore == "local" &&
          Hydra.Agent.LaunchDescriptor.validProfile p.profile)
      (Hydra.Config.Validate.guard validTop "invalid grouped managed configuration" *>
        Hydra.Config.Validate.guard validRoutes "expected ordered live managed worker routes" *>
        Hydra.Config.Validate.ofExcept (NamedEvaluationMaterialization.PlacementSet.validate q.rule) *>
        Hydra.Config.Validate.ofExcept (NamedPlacement.validate d.resourceLimits q.rule.storeDir
          q.rule.originStore q.rule.output q.rule.placements)).map fun _ => c

private def findRoute (routes : Array Route) (claimant : UInt64) : IO Route := do
  let some r := routes.find? (·.claimant == claimant)
    | throw (IO.userError "unconfigured managed group route")
  return r

private def groupOwner (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (nixStore : System.FilePath) (profile : String) (r : Route) : IO ManagedWarm.Owner := do
  let managed ← WarmPool.Postgres.Managed.reopen tx fleet r.claimant
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let launch : Hydra.Agent.LaunchScope.Scope :=
    ⟨profile, ⟨nixStore, "local"⟩, ⟨nixStore, "local"⟩, "/nix/store", #[]⟩
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩
  let route := fleet.route r.claimant
  let serving : IO (Option Hydra.Agent.WorkerInstance) := do
    let gate ← WarmPool.Postgres.Managed.admitted tx fleet r.claimant
    return if routeState id r gate (← directory.read) == .serving then gate else none
  let live : IO (Option Hydra.Agent.WorkerInstance) := OptionT.run do
    let actor ← OptionT.mk serving
    guard (← OptionT.lift <| Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint route actor)
    guard ((← OptionT.lift serving) == some actor)
    return actor
  return {
    writer := tx, pool := fleet.pool, limits := fleet.limits, store := managed.store
    claimant := r.claimant, scope := fleet.scope
    supports work := decide (Hydra.Agent.LaunchScope.acceptsRoute launch work)
    challenge := return (← live).isSome
    verify row := do
      let some actor ← live | throw (IO.userError "unconfirmed managed group actor")
      let h := ManagedObservation.dispatch row.call row.assignment
      match ← managed.journal.read h.key h.dispatch with
      | .unrecorded => pure ()
      | .claimed =>
        let some j := managed.journal.managed | throw (IO.userError "missing managed journal")
        let some claim ← j.read h.key h.dispatch | throw (IO.userError "missing managed claim")
        unless (← managed.readLaunchableAt route actor h.key h.dispatch claim.identity).isSome do
          throw (IO.userError "changed managed execution")
      | _ => throw (IO.userError "retired managed execution")
    transport := WorkerDispatch.ScopedTransport.viaGrpc (WorkerDispatch.ScopedTransport.endpointCall endpoint)
    accept handle bytes := (Hydra.Agent.NativeResult.read handle bytes .named).isSome }

private structure GroupEnv where
  config : GroupConfig
  psql : System.FilePath

private def openGroupLink :
    ReaderT GroupEnv IO (NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink × WarmPool.Postgres.Config) :=
  fun env => do
    let c := env.config
    ManagedWarm.validateInventoryBatch c.realizationBatch
    let q := c.managedWarmQueue
    let scope := (Lean.toJson (c.project, c.jobset)).compress
    let e ← q.evaluator.open env.psql #[scope] .ordinary
    let d ← q.destination.open env.psql #[] .managedWarm
    let writer := fixedWriter (q.destination.ledger.connection env.psql)
    let tx : Postgres.Transaction := fun sql ro => writer (WarmPool.Postgres.Managed.plainGuard ++ sql) ro
    let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
      ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩, ⟨tx, tx, d.config⟩,
        ⟨q.wireHistory, q.scope⟩, q.rule⟩
    let fleet : WarmPool.Postgres.Config :=
      ⟨d.config.pin.identity, q.wireHistory, d.config.pool, d.config.limits, q.scope,
        c.routes.map (·.claimant)⟩
    return (link, fleet)

-- Compare the complete installation before any publication. An unavailable
-- listener cannot suppress a later role. Each successful comparison stands
-- independently, even if another observer wins a concurrent directory write.
private def advertiseGroupM (once : Bool) : ReaderT GroupEnv IO Unit := fun env => do
  let (link, fleet) ← openGroupLink.run env
  NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
  let mut failures := #[]
  for r in env.config.routes do
    match ← (advertiseRoute link.destination.writer fleet r).toBaseIO with
    | .ok changed =>
      if once || changed.isSome then
        IO.println s!"claimant {r.claimant}: {if changed.isSome then "advertised" else "unchanged"}"
    | .error err => failures := failures.push s!"claimant {r.claimant}: {err}"
  unless failures.isEmpty do throw (IO.userError (String.intercalate "\n" failures.toList))

private def groupRouteState (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (r : Route) : IO RouteState := do
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let gate ← WarmPool.Postgres.Managed.admitted tx fleet r.claimant
  return routeState id r gate (← directory.read)

private def runGroupM (nixStore : System.FilePath) : ReaderT GroupEnv IO Unit := fun env => do
  let c := env.config
  let (link, fleet) ← openGroupLink.run env
  let d := link.destination
  let tx := d.writer
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let some first := c.routes[0]? | throw (IO.userError "missing managed group")
  let owners ← (c.routes.zip q.rule.placements).mapM fun (r, p) => groupOwner tx fleet nixStore p.profile r
  let cold := c.reserveWhileCold.getD false
  let g : DurableQueue.PostgresAdmission.ManagedWarm.Group := {
    writer := tx, config := d.config, history := q.wireHistory, scope := q.scope, rule := q.rule, owners
    verifyPolicy := NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
    authenticate := DurableQueue.PostgresAdmission.ManagedWarm.Group.authenticateTransfer
      link (NamedPlacement.encodeOffer d.config.limits) scope q.evaluationPlacement
    attach guarded := do
      let pool ← WarmPool.Postgres.Managed.reopen guarded fleet first.claimant
      return (pool.store, pool.capacity)
    admissible := if cold then some fun claimant => do
      return (← groupRouteState tx fleet (← findRoute c.routes claimant)) != .disabled
      else none
    deferCold := if cold then some fun claimant => do
      return (← groupRouteState tx fleet (← findRoute c.routes claimant)) == .dormant
      else none }
  g.verify c.realizationBatch
  runBoth (do
    let adviser ← c.remotePlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
    g.admit c.admissionBatch (fun snapshot => do
      if let some request := adviser then
        unless snapshot.requests.isEmpty do return ← request snapshot
      return snapshot.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause))
    fun _ => g.visitPage c.realizationBatch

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
  let c ← Hydra.Config.decodeObj raw fun _ =>
    (Hydra.Config.Validate.ofExcept (fromJson? (α := SharedGroupConfig) raw)) <*
      checkGroupFields raw #["groupedManaged", "reserveWhileCold", "lanes", "routes",
        "admissionBatch", "realizationBatch", "interval", "remotePlanner"]
        "unsupported shared managed group field"
  unless c.groupedManaged && c.lanes.size ≥ 2 &&
      0 < c.interval.getD 1000 && c.interval.getD 1000 < UInt32.size &&
      0 < c.admissionBatch && c.admissionBatch ≤ 256 &&
      c.routes.size > 1 && c.routes.all (fun r => r.valid && Hydra.Transport.Grpc.validClientHost r.host) do
    throw "invalid shared grouped managed configuration"
  let claimants := c.routes.map (·.claimant)
  let some first := c.lanes[0]? | throw "missing shared group lane"
  let fq := first.managedWarmQueue
  let fd := fq.destination
  unless fd.registry.service == fd.ledger.service && fd.registry.serviceFile == fd.ledger.serviceFile do
    throw "shared grouped destination requires co-located registry and ledger"
  let scopes := c.lanes.map fun l => (l.project, l.jobset)
  unless scopes.allDistinct do
    throw "shared grouped lanes require distinct jobsets"
  let evalIds := c.lanes.map (·.managedWarmQueue.evaluator.ledgerHistory)
  unless evalIds.allDistinct do
    throw "shared grouped lanes require distinct evaluator ledgers"
  for lane in c.lanes do
    let q := lane.managedWarmQueue
    let d := q.destination
    unless !lane.project.isEmpty && !lane.jobset.isEmpty &&
        d.ledgerHistory == fd.ledgerHistory && d.evaluationOrigin == fd.evaluationOrigin &&
        d.realizationOrigin == fd.realizationOrigin && d.pool == fd.pool &&
        d.resourceLimits == fd.resourceLimits && d.registry.service == fd.registry.service &&
        d.registry.serviceFile == fd.registry.serviceFile && d.ledger.service == fd.ledger.service &&
        d.ledger.serviceFile == fd.ledger.serviceFile &&
        q.wireHistory == fq.wireHistory && q.scope == fq.scope &&
        q.rule.placements.map (·.claimant) == claimants &&
        q.rule.storeDir == "/nix/store" && q.rule.originStore == "local" &&
        q.rule.placements.all (fun p => p.targetStore == "local" &&
          Hydra.Agent.LaunchDescriptor.validProfile p.profile) do
      throw "shared grouped lanes must bind to the exact same destination fleet and route order"
    discard <| NamedEvaluationMaterialization.PlacementSet.validate q.rule
    NamedPlacement.validate d.resourceLimits q.rule.storeDir q.rule.originStore
      q.rule.output q.rule.placements
  return c

private def runSharedGroup (c : SharedGroupConfig) (psql nixStore : System.FilePath) : IO Unit := do
  ManagedWarm.validateInventoryBatch c.realizationBatch
  let some firstLane := c.lanes[0]? | throw (IO.userError "missing shared group lane")
  let fq := firstLane.managedWarmQueue
  let dHist ← fq.destination.open psql #[] .managedWarm
  let writer := fixedWriter (fq.destination.ledger.connection psql)
  let tx : Postgres.Transaction := fun sql ro => writer (WarmPool.Postgres.Managed.plainGuard ++ sql) ro
  let claimants := c.routes.map (·.claimant)
  let fleet : WarmPool.Postgres.Config :=
    ⟨dHist.config.pin.identity, fq.wireHistory, dHist.config.pool, dHist.config.limits, fq.scope, claimants⟩
  let some firstClaimant := claimants[0]? | throw (IO.userError "missing shared group claimant")
  let owners ← (c.routes.zip fq.rule.placements).mapM fun (r, p) => groupOwner tx fleet nixStore p.profile r
  let lanes ← c.lanes.mapM fun lane => do
    let q := lane.managedWarmQueue
    let scope := (Lean.toJson (lane.project, lane.jobset)).compress
    let e ← q.evaluator.open psql #[scope] .ordinary
    let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
      ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩, ⟨tx, tx, dHist.config⟩,
        ⟨q.wireHistory, q.scope⟩, q.rule⟩
    return ({
      rule := q.rule
      policyBytes := NamedEvaluationMaterialization.Postgres.ScheduledObservation.groupPolicyBytes link
      verifyPolicy := NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
      authenticate := DurableQueue.PostgresAdmission.ManagedWarm.Group.authenticateTransfer
        link (NamedPlacement.encodeOffer dHist.config.limits) scope q.evaluationPlacement
    } : DurableQueue.PostgresAdmission.ManagedWarm.SharedLane)
  let cold := c.reserveWhileCold.getD false
  let shared : DurableQueue.PostgresAdmission.ManagedWarm.Shared := {
    writer := tx, config := dHist.config, history := fq.wireHistory, scope := fq.scope
    claimants, owners, lanes
    attach guarded := do
      let pool ← WarmPool.Postgres.Managed.reopen guarded fleet firstClaimant
      return (pool.store, pool.capacity)
    admissible := if cold then some fun claimant => do
      return (← groupRouteState tx fleet (← findRoute c.routes claimant)) != .disabled
      else none
    deferCold := if cold then some fun claimant => do
      return (← groupRouteState tx fleet (← findRoute c.routes claimant)) == .dormant
      else none }
  shared.verify c.realizationBatch
  runBoth (do
    let adviser ← c.remotePlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
    shared.admit c.admissionBatch (fun snapshot => do
      if let some request := adviser then
        unless snapshot.requests.isEmpty do return ← request snapshot
      return snapshot.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause))
    fun _ => shared.visitPage c.realizationBatch

private def replanUnusedGroupM (triggerId : String) (targetClaimant : UInt64)
    (fallback : Option UInt64) : ReaderT GroupEnv IO Unit := fun env => do
  let c := env.config
  let (link, fleet) ← openGroupLink.run env
  let d := link.destination
  let tx := d.writer
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse q.rule.authority)
  let some (_, some (item, key)) ← NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectAnyGroup
      link (NamedPlacement.encodeOffer d.config.limits) scope triggerId.toUTF8 q.evaluationPlacement id
    | throw (IO.userError "missing grouped realization for trigger")
  let cold := c.reserveWhileCold.getD false
  let admissible : UInt64 → IO Bool := fun claimant => do
    let state ← groupRouteState tx fleet (← findRoute c.routes claimant)
    return if cold then state != .disabled else state == .serving
  let openPool (claimant : UInt64) := do
    let pool ← WarmPool.Postgres.Managed.reopen tx fleet claimant
    return (pool.journal, pool.store)
  let outcome ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireAndReplan
    tx d.config q.wireHistory q.scope q.rule item key targetClaimant fallback admissible openPool
  match outcome with
  | .claimed => IO.println "claimed"
  | .retiredUnused => IO.println "retired-unused"
  | .replanned who op assign =>
    IO.println (Json.mkObj [("action", "replanned"), ("claimant", Lean.toJson (toString who)),
      ("operation", Lean.toJson (toString op)), ("assignment", Lean.toJson assign)]).compress


private def replanLostGroupM (triggerId : String) (targetClaimant : UInt64)
    (vanishedText : String) (fallback : Option UInt64) : ReaderT GroupEnv IO Unit := fun env => do
  let c := env.config
  let vanishedActor ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse vanishedText)
  let evidence := s!"pod-terminated:{vanishedActor.text}"
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let e ← q.evaluator.open env.psql #[scope] .ordinary
  let d ← q.destination.open env.psql #[] .managedWarm
  let tx := (q.destination.ledger.connection env.psql).transaction
  let claimants := q.rule.placements.map (·.claimant)
  let fleet : WarmPool.Postgres.Config :=
    ⟨q.destination.ledgerHistory, q.wireHistory, q.destination.pool,
      q.destination.resourceLimits, q.scope, claimants⟩
  let readOnly := fun (read : String → IO String) (sql : String) (ro : Bool) => do
    unless ro do throw (IO.userError "write during claimed-loss replanning observation")
    read sql
  let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
    ⟨⟨readOnly e.source, readOnly e.ledger, e.config⟩, ⟨tx, tx, d.config⟩, ⟨q.wireHistory, q.scope⟩, q.rule⟩
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse q.rule.authority)
  let some (_, some (item, key)) ← NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectAnyGroup
      link (NamedPlacement.encodeOffer d.config.limits) scope triggerId.toUTF8 q.evaluationPlacement id
    | throw (IO.userError "missing grouped realization for trigger")
  let cold := c.reserveWhileCold.getD false
  let admissible : UInt64 → IO Bool := fun claimant => do
    let state ← groupRouteState tx fleet (← findRoute c.routes claimant)
    return if cold then state != .disabled else state == .serving
  let openPool (claimant : UInt64) := do
    let pool ← WarmPool.Postgres.Managed.reopen tx fleet claimant
    return (pool.journal, pool.store, pool.readInstance)
  let outcome ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireClaimedAndReplan
    tx d.config q.wireHistory q.scope q.rule item key targetClaimant vanishedActor evidence
    fallback admissible openPool
  match outcome with
  | .unrecorded => IO.println "unrecorded"
  | .wrongActor => throw (IO.userError "recorded launch belongs to a different worker instance")
  | .retiredClaimed => IO.println "retired-claimed"
  | .replanned who op assign =>
    IO.println (Json.mkObj [("action", "replanned"), ("claimant", Lean.toJson (toString who)),
      ("operation", Lean.toJson (toString op)), ("assignment", Lean.toJson assign)]).compress

private def usage :=
  "usage: hydra-scheduler-postgres (reconcile | execute-realizations | visit-managed-warm) CONFIG --once | schedule-managed-warm-group CONFIG [--once] | schedule-managed-warm-shared-group CONFIG [--once] | replan-unused-managed-warm-group CONFIG TRIGGER_ID CLAIMANT [FALLBACK_CLAIMANT] | replan-lost-managed-warm-group CONFIG TRIGGER_ID CLAIMANT VANISHED_ACTOR [FALLBACK_CLAIMANT] | schedule-managed-warm CONFIG [--once] | " ++
  "refresh-managed-warm CONFIG REVISION INSTANCE | advertise-managed-warm CONFIG [--once] | " ++
  "advertise-managed-warm-group CONFIG [--once] | " ++
  "(install-managed-host | inspect-managed-host) CONFIG | reconcile-managed-host CONFIG VERSION --once | " ++
  "(transfer-managed-host | confirm-managed-host) CONFIG VERSION NEXT_HOLDER"

private inductive SchedulerPostgresCommand where
  | installHost (file : System.FilePath)
  | inspectHost (file : System.FilePath)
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
  | replanLost (psql file triggerId : String) (claimant : UInt64) (actor : String) (fallback : Option UInt64)

private def parseClaimant (label text : String) : Except String UInt64 :=
  match text.toNat? with
  | some n => .ok n.toUInt64
  | none => .error s!"invalid {label} claimant"

private def parseArgs : List String → Except String SchedulerPostgresCommand
  | [_, _, _, "install-managed-host", file] => .ok (.installHost file)
  | [_, _, _, "inspect-managed-host", file] => .ok (.inspectHost file)
  | [psql, _, _, "transfer-managed-host", file, expected, holder] =>
    .ok (.transferHost psql file expected holder false)
  | [psql, _, _, "confirm-managed-host", file, expected, holder] =>
    .ok (.transferHost psql file expected holder true)
  | [psql, _, nixStore, "reconcile-managed-host", file, expected, "--once"] =>
    .ok (.reconcileHost psql nixStore file expected)
  | [psql, _, _, "advertise-managed-warm", file] => .ok (.advertiseWarm psql file false)
  | [psql, _, _, "advertise-managed-warm", file, "--once"] => .ok (.advertiseWarm psql file true)
  | [psql, _, _, "refresh-managed-warm", file, revision, actor] =>
    .ok (.refreshWarm psql file revision actor)
  | [psql, _, _, "reconcile", file, "--once"] => .ok (.reconcile psql file)
  | [psql, _, nixStore, "visit-managed-warm", file, "--once"] => .ok (.visitWarm psql nixStore file)
  | [psql, _, _, "advertise-managed-warm-group", file] => .ok (.advertiseGroup psql file false)
  | [psql, _, _, "advertise-managed-warm-group", file, "--once"] =>
    .ok (.advertiseGroup psql file true)
  | [psql, _, nixStore, "schedule-managed-warm-group", file] =>
    .ok (.scheduleGroup psql nixStore file false)
  | [psql, _, nixStore, "schedule-managed-warm-group", file, "--once"] =>
    .ok (.scheduleGroup psql nixStore file true)
  | [psql, _, nixStore, "schedule-managed-warm-shared-group", file] =>
    .ok (.scheduleSharedGroup psql nixStore file false)
  | [psql, _, nixStore, "schedule-managed-warm-shared-group", file, "--once"] =>
    .ok (.scheduleSharedGroup psql nixStore file true)
  | [psql, nix, nixStore, "schedule-managed-warm", file] =>
    .ok (.scheduleWarm psql nix nixStore file false)
  | [psql, nix, nixStore, "schedule-managed-warm", file, "--once"] =>
    .ok (.scheduleWarm psql nix nixStore file true)
  | [psql, nix, nixStore, "execute-realizations", file, "--once"] =>
    .ok (.executeRealizations psql nix nixStore file)
  | [psql, _, _, "replan-unused-managed-warm-group", file, triggerId, claimant] => do
    let who ← parseClaimant "target" claimant
    return .replanUnused psql file triggerId who none
  | [psql, _, _, "replan-unused-managed-warm-group", file, triggerId, claimant, fallback] => do
    let who ← parseClaimant "target" claimant
    let fb ← parseClaimant "fallback" fallback
    return .replanUnused psql file triggerId who (some fb)
  | [psql, _, _, "replan-lost-managed-warm-group", file, triggerId, claimant, actor] => do
    let who ← parseClaimant "target" claimant
    return .replanLost psql file triggerId who actor none
  | [psql, _, _, "replan-lost-managed-warm-group", file, triggerId, claimant, actor, fallback] => do
    let who ← parseClaimant "target" claimant
    let fb ← parseClaimant "fallback" fallback
    return .replanLost psql file triggerId who actor (some fb)
  | _ => Hydra.Cli.failUsage usage

private def execute : SchedulerPostgresCommand → IO UInt32
  | .installHost file => do
    WarmPool.Systemd.install (← HostConfig.read file).actuator
    return 0
  | .inspectHost file => do
    IO.println (← WarmPool.Systemd.inspect (← HostConfig.read file).actuator)
    return 0
  | .transferHost psql file expected holder confirm => do
    IO.println (← handoff (← HostConfig.read file) psql expected holder confirm)
    return 0
  | .reconcileHost psql nixStore file expected => do
    IO.println (← hostTurn (← HostConfig.read file) psql nixStore expected)
    return 0
  | .advertiseWarm psql file once => advertiseWarm psql file once *> pure 0
  | .refreshWarm psql file revision actor => do
    refreshWarm psql (← Hydra.Cli.parseJsonFile file) revision actor
    IO.println "confirmed"
    return 0
  | .reconcile psql file => do
    let json ← Hydra.Cli.parseJsonFile file
    reconcile (← ReconcileConfig.read json) psql
    return 0
  | .visitWarm psql nixStore file => do
    let config : WarmConfig ← Hydra.Cli.readJsonFile file
    ManagedWarm.validateInventoryBatch config.realizationBatch
    runWarm config psql nixStore none
    return 0
  | .advertiseGroup psql file once => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    let env : GroupEnv := ⟨c, psql⟩
    if once then (advertiseGroupM true).run env
    else poll "managed group advertisement" (c.interval.getD 1000) ((advertiseGroupM false).run env)
    return 0
  | .scheduleGroup psql nixStore file once => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    let env : GroupEnv := ⟨c, psql⟩
    if once then (runGroupM nixStore).run env
    else poll "managed group" (c.interval.getD 1000) ((runGroupM nixStore).run env)
    return 0
  | .scheduleSharedGroup psql nixStore file once => do
    let c ← Hydra.Cli.readJsonWith file SharedGroupConfig.read
    if once then runSharedGroup c psql nixStore
    else poll "managed shared group" (c.interval.getD 1000) (runSharedGroup c psql nixStore)
    return 0
  | .scheduleWarm psql nix nixStore file once => do
    let json ← Hydra.Cli.parseJsonFile file
    let c : WarmConfig ← IO.ofExcept (fromJson? json)
    let config ← AdmissionConfig.read c json nix nixStore
    if once then
      runWarm c psql nixStore (some config)
      if config.mode == .cold then IO.println "managed warm admission pass finished"
      else IO.println "managed warm admission and held visit finished"
    else
      let interval ← IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
        match fields.get? "interval" with
        | none => .ok none
        | some v => some <$> Hydra.Config.Validate.ofExcept (fromJson? (α := Nat) v)
      pollWarm c config psql nixStore (interval.getD 1000)
    return 0
  | .executeRealizations psql nix nixStore file => do
    let config : Config ← Hydra.Cli.readJsonFile file
    run config psql nix nixStore
    return 0
  | .replanUnused psql file triggerId who fb => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    (replanUnusedGroupM triggerId who fb).run ⟨c, psql⟩
    return 0
  | .replanLost psql file triggerId who actor fb => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    (replanLostGroupM triggerId who actor fb).run ⟨c, psql⟩
    return 0

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatchWrappedAt 3 usage parseArgs execute
