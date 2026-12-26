module

public import HydraCompletionApi.ResourceReservation.Json
public import HydraElasticitySchedulerPostgres.WarmPool.PostgresHost
public import HydraFoundation.Config
public import HydraFoundation.Distinct
public import HydraFoundation.Hex
public import HydraNixExecution.LaunchScope
public import HydraNixExecution.NativeResult
public import HydraPlacementRpc.RemotePlanner
public import HydraQueueNix.NamedPlacement.Offer
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedRealizationConsumer
public import HydraSqlPostgres.Service
public import HydraTransport.Grpc

/-! Configuration types, strict JSON decoders, and route/policy helpers for
PostgreSQL-backed scheduled realization and grouped managed warm fleets. -/

@[expose] public section

namespace Hydra.Controller.SchedulerPostgresHost.GroupFleet

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.SchedulerPostgresHost
open Lean (FromJson Json fromJson?)

structure ReconcileConfig where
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

def ReconcileConfig.read (json : Json) : IO ReconcileConfig := do
  let allowed := #["registry", "evaluationOrigin", "realizationOrigin", "evaluationScopes",
    "ledger", "ledgerHistory", "pool", "resourceLimits", "admissionBatch"]
  let c : ReconcileConfig ← IO.ofExcept <| Hydra.Config.decodeStrictObj json allowed
    (fun _ => Hydra.Config.Validate.ofExcept (fromJson? json))
    (s!"unsupported reconcile field: {·}")
  unless 0 < c.admissionBatch && c.admissionBatch ≤ 256 do
    throw (IO.userError "expected admissionBatch in 1 through 256")
  return c

structure Config where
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

def routeEndpoint (r : Route) : Hydra.Transport.Grpc.Endpoint :=
  ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩

def Config.endpoint (c : Config) : Except String Hydra.Transport.Grpc.Endpoint := do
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

def Config.policy (c : Config) (nix nixStore : System.FilePath) : NamedRealizationConsumer.Postgres.Execution.Policy where
  prepare handle := do
    let scope : Hydra.Agent.LaunchScope.Scope :=
      ⟨c.profile, ⟨nixStore, "local"⟩, ⟨nixStore, "local"⟩, "/nix/store", c.systems⟩
    let ⟨_, launch⟩ ← IO.ofExcept (Hydra.Agent.LaunchScope.resolve scope handle.dispatch.descriptor)
    discard <| launch.prepare nix
  accepts handle bytes := (Hydra.Agent.NativeResult.read handle bytes).isSome

structure GroupConfig where
  groupedManaged : Bool
  reserveWhileCold : Option Bool := none
  workerActivationBarrier : Option Bool := none
  project : String
  jobset : String
  managedWarmQueue : NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config
  routes : Array Route
  admissionBatch : Nat
  realizationBatch : Nat
  interval : Option Nat := none
  remotePlanner : Option Hydra.Scheduler.RemotePlanner := none
  deriving FromJson

def validGroupScalarHeader (groupedManaged : Bool) (interval : Option Nat)
    (admissionBatch : Nat) : Bool :=
  groupedManaged && 0 < interval.getD 1000 && interval.getD 1000 < UInt32.size &&
  0 < admissionBatch && admissionBatch ≤ 256

def validGroupRoutes (routes : Array Route) : Bool :=
  !routes.isEmpty && routes.all (fun r => r.valid && Hydra.Transport.Grpc.validClientHost r.host)

def validateGroupQueue (routes : Array Route)
    (q : NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config) : Except String Unit := do
  let d := q.destination
  unless d.registry == d.ledger do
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

structure SharedLaneConfig where
  project : String
  jobset : String
  managedWarmQueue : NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config
  deriving FromJson

structure SharedGroupConfig where
  groupedManaged : Bool
  reserveWhileCold : Option Bool := none
  workerActivationBarrier : Option Bool := none
  lanes : Array SharedLaneConfig
  routes : Array Route
  admissionBatch : Nat
  realizationBatch : Nat
  interval : Option Nat := none
  remotePlanner : Option Hydra.Scheduler.RemotePlanner := none
  deriving FromJson

def SharedGroupConfig.ofSingle (c : GroupConfig) : SharedGroupConfig :=
  { groupedManaged := c.groupedManaged
    reserveWhileCold := c.reserveWhileCold
    workerActivationBarrier := c.workerActivationBarrier
    lanes := #[⟨c.project, c.jobset, c.managedWarmQueue⟩]
    routes := c.routes
    admissionBatch := c.admissionBatch
    realizationBatch := c.realizationBatch
    interval := c.interval
    remotePlanner := c.remotePlanner }

def validateSharedGroupCore (c : SharedGroupConfig) (minLanes : Nat) : Except String Unit := do
  unless c.lanes.size ≥ minLanes &&
      validGroupScalarHeader c.groupedManaged c.interval c.admissionBatch &&
      (minLanes == 1 || validGroupRoutes c.routes) do
    throw (if minLanes == 1 then "invalid grouped managed configuration"
      else "invalid shared grouped managed configuration")
  let some first := c.lanes[0]? | throw "missing shared group lane"
  let fq := first.managedWarmQueue
  let fd := fq.destination
  if minLanes ≥ 2 then
    unless (c.lanes.map fun l => (l.project, l.jobset)).allDistinct &&
        (c.lanes.map (·.managedWarmQueue.evaluator.ledgerHistory)).allDistinct do
      throw "shared grouped lanes require distinct jobsets and evaluator ledgers"
    let evalOrigins := c.lanes.flatMap fun l =>
      #[l.managedWarmQueue.evaluator.evaluationOrigin, l.managedWarmQueue.evaluator.realizationOrigin]
    unless evalOrigins.allDistinct do
      throw "shared grouped lanes require distinct evaluator origins"
  let anyBudget := c.lanes.any (·.managedWarmQueue.evaluationGroupBudget.isSome)
  for lane in c.lanes do
    let q := lane.managedWarmQueue
    let d := q.destination
    unless !lane.project.isEmpty && !lane.jobset.isEmpty &&
        d.ledgerHistory == fd.ledgerHistory && d.evaluationOrigin == fd.evaluationOrigin &&
        d.realizationOrigin == fd.realizationOrigin && d.pool == fd.pool &&
        d.resourceLimits == fd.resourceLimits && d.registry == fd.registry &&
        d.ledger == fd.ledger &&
        q.wireHistory == fq.wireHistory && q.scope == fq.scope do
      throw (if minLanes == 1 then "invalid grouped managed configuration"
        else "shared grouped lanes must bind to the exact same destination fleet and route order")
    validateGroupQueue c.routes q
    if let some policy := q.evaluationGroupBudget then
      unless !policy.pool.trimAscii.isEmpty && policy.maxPerLane.all (· > 0) &&
          q.evaluator.invocationRange.isSome do
        throw "invalid evaluationGroupBudget policy or missing invocationRange"
    if anyBudget then
      match fq.evaluationGroupBudget, q.evaluationGroupBudget with
      | some firstPol, some lanePol =>
        unless firstPol.equiv lanePol do
          throw "shared grouped lanes must specify equivalent evaluationGroupBudget policies"
      | _, _ =>
        throw "all shared grouped lanes must specify evaluationGroupBudget when enabled"
  if anyBudget && minLanes ≥ 2 then
    for i in [:c.lanes.size] do
      for j in [i + 1 : c.lanes.size] do
        let some a := c.lanes[i]? | continue
        let some b := c.lanes[j]? | continue
        match a.managedWarmQueue.evaluator.invocationRange, b.managedWarmQueue.evaluator.invocationRange with
        | some ra, some rb =>
          unless ra.owner != rb.owner &&
              ra.ranges.map (fun r => (r.first, r.last)) == rb.ranges.map (fun r => (r.first, r.last)) &&
              ra.assignment.isOk && rb.assignment.isOk do
            throw "shared grouped lanes with evaluationGroupBudget require disjoint invocation ranges"
        | _, _ =>
          throw "shared grouped lanes with evaluationGroupBudget require disjoint invocation ranges"

def routeArraySchema (unsupported : String → String) : Hydra.Config.SchemaObj Unit :=
  Hydra.Config.SchemaObj.fieldWith "routes"
    (fun json =>
      (Hydra.Config.decodeArray json
        (Hydra.Config.onlyFieldsJson · #["claimant", "host", "port", "timeoutMs"]
          unsupported (allowNull := false))).map (fun _ => ()))

def GroupConfig.read (raw : Json) : Except String GroupConfig :=
  let style : NamedEvaluationMaterialization.Postgres.ScheduledConfig.RefusalStyle := {
    unsupportedKey := (s!"unsupported managed group field: {·}")
    incompatibleKey := (s!"incompatible managed group field: {·}")
  }
  let schema : Hydra.Config.SchemaObj Unit :=
    Hydra.Config.SchemaObj.allow #["groupedManaged", "project", "jobset", "host", "port",
      "admissionBatch", "realizationBatch", "interval", "remotePlanner"] *>
    NamedEvaluationMaterialization.Postgres.ScheduledConfig.groupedModeFlagsSchema style
      (allowControlledIntake := false) (allowScalerElection := true) *>
    Hydra.Config.SchemaObj.nestedObj "managedWarmQueue"
      (NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config.groupedSchema style (allowNull := false))
      style.unsupportedKey (allowNull := false) *>
    routeArraySchema style.unsupportedKey
  Hydra.Config.decodeObj raw fun fields =>
    ((Hydra.Config.Validate.ofExcept (fromJson? (α := GroupConfig) raw)) <*
        schema.checkObj fields style.unsupportedKey (allowNull := false)).andThen fun c =>
      (Hydra.Config.Validate.ofExcept
        (validateSharedGroupCore (SharedGroupConfig.ofSingle c) 1)).map fun _ => c

def SharedGroupConfig.read (raw : Json) : Except String SharedGroupConfig :=
  let style : NamedEvaluationMaterialization.Postgres.ScheduledConfig.RefusalStyle := {
    unsupportedKey := (s!"unsupported shared managed group field: {·}")
    incompatibleKey := (s!"incompatible shared managed group field: {·}")
  }
  let laneSchema : Hydra.Config.SchemaObj Unit :=
    Hydra.Config.SchemaObj.allow #["project", "jobset"] *>
    Hydra.Config.SchemaObj.nestedObj "managedWarmQueue"
      (NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config.groupedSchema style (allowNull := false))
      style.unsupportedKey (allowNull := false)
  let schema : Hydra.Config.SchemaObj Unit :=
    Hydra.Config.SchemaObj.allow #["groupedManaged", "admissionBatch", "realizationBatch",
      "interval", "remotePlanner"] *>
    NamedEvaluationMaterialization.Postgres.ScheduledConfig.groupedModeFlagsSchema style
      (allowControlledIntake := false) (allowScalerElection := false) *>
    Hydra.Config.SchemaObj.fieldWith "lanes"
      (fun json =>
        (Hydra.Config.decodeArray json (fun item =>
          match item.getObj? with
          | .ok obj => laneSchema.checkObj obj style.unsupportedKey (allowNull := false)
          | .error err => .fail err)).map (fun _ => ())) *>
    routeArraySchema style.unsupportedKey
  Hydra.Config.decodeObj raw fun fields =>
    ((Hydra.Config.Validate.ofExcept (fromJson? (α := SharedGroupConfig) raw)) <*
        schema.checkObj fields style.unsupportedKey (allowNull := false)).andThen fun c =>
      (Hydra.Config.Validate.ofExcept (validateSharedGroupCore c 2)).map fun _ => c

def findRoute (routes : Array Route) (claimant : UInt64) : IO Route := do
  let some r := routes.find? (·.claimant == claimant)
    | throw (IO.userError "unconfigured managed group route")
  return r

abbrev decodeHexTextIO := Hydra.Sql.decodeTextBlobIO

end Hydra.Controller.SchedulerPostgresHost.GroupFleet
