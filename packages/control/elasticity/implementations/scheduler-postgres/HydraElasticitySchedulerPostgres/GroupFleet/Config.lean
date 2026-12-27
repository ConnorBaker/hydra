module

public import HydraCompletionApi.ResourceReservation.Json
public import HydraDirectoryPostgres.ExecutorDirectory
public import HydraElasticity.WarmPool.Host
public import HydraElasticityPostgres.Managed.Intake
public import HydraElasticitySystemd.WarmPool
public import HydraFoundation.Config
public import HydraFoundation.Distinct
public import HydraFoundation.Hex
public import HydraNixExecution.LaunchScope
public import HydraNixExecution.NativeResult
public import HydraPlacement.Snapshot
public import HydraPlacementRpc.Grpc
public import HydraPlacementRpc.Grpc.Upload.Client
public import HydraPlacementRpc.RemotePlanner
public import HydraQueue.Directory.ExecutorDirectory
public import HydraQueue.NamedRealizationConsumer.Route
public import HydraQueueNix.DurableQueue.RealizationEligibility
public import HydraQueueNix.NamedPlacement.Offer
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedRealizationConsumer
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraSqlPostgres.Service
public import HydraTransport.Grpc
public import HydraWorker.Control

/-! Configuration types, strict JSON decoders, and route/policy helpers for
PostgreSQL-backed scheduled realization and grouped managed warm fleets. -/

@[expose] public section

namespace Hydra.Controller.SchedulerPostgresHost

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Lean (FromJson Json fromJson?)

-- A managed warm fleet has one named ledger, with independently pinned native
-- and wire histories. Never translate a claim into an ordinary slot here.
structure WarmConfig where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  history : String
  wireHistory : String
  scope : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  claimants : Array UInt64
  route : Route
  profile : String
  realizationBatch : Nat
  controllerTerm : Option WarmPool.Postgres.Managed.Intake.Lease.Term := none
  deriving FromJson

structure AdmissionSource where
  registry : Hydra.Sql.Postgres.ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  worker : String
  admissionBatch : Nat

structure AdmissionFields extends AdmissionSource where
  controlledIntake : Option Bool := none
  reserveWhileCold : Option Bool := none
  remotePlanner : Option Hydra.Scheduler.RemotePlanner := none
  deriving FromJson

inductive IntakeMode where
  | live
  | cold
  | controlled
  deriving BEq

structure AdmissionConfig extends AdmissionSource where
  mode : IntakeMode
  eligibility : Option DurableQueue.RegistrationAdmission.Eligibility
  planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan)

-- The cursor advances over the whole considered page. Send every offer
-- to the configured adviser or fail before that advancement.
def AdmissionConfig.read (c : WarmConfig) (json : Json) (nix nixStore : System.FilePath) :
    IO AdmissionConfig := do
  let fields : AdmissionFields ← IO.ofExcept (fromJson? json)
  let policy ← IO.ofExcept (DurableQueue.RealizationEligibility.readManagedWarm
    json c.route fields.worker c.profile nix nixStore)
  unless 0 < fields.admissionBatch && fields.admissionBatch ≤ 256 &&
      !fields.worker.trimAscii.isEmpty do
    throw (IO.userError "invalid managed warm admission scope")
  let mode : IntakeMode ← match fields.controlledIntake.getD false, fields.reserveWhileCold.getD false with
    | false, false => pure .live
    | false, true => pure .cold
    | true, false => pure .controlled
    | true, true => throw (IO.userError "controlledIntake conflicts with reserveWhileCold")
  if c.controllerTerm.isSome && mode != .controlled then
    throw (IO.userError "expected controlled intake for a managed holder")
  let adviser ← fields.remotePlanner.mapM Hydra.Scheduler.Grpc.Upload.configuredPlanner
  return { fields.toAdmissionSource with
    mode
    eligibility := policy.map (·.eligibility)
    planner := fun snapshot => do
      if let some request := adviser then
        unless snapshot.requests.isEmpty do return ← request snapshot
      return snapshot.plan }

def WarmConfig.validate (c : WarmConfig) : IO Unit := do
  unless Hydra.Agent.LaunchDescriptor.validProfile c.profile do throw (IO.userError "invalid warm profile")
  let r := c.route
  if let some t := c.controllerTerm then
    unless c.claimants == #[t.claimant] && t.claimant == r.claimant && t.history == c.history do
      throw (IO.userError "crossed managed holder assignment")
  unless r.valid && Hydra.Transport.Grpc.validClientHost r.host do
    throw (IO.userError "expected a managed warm IPv4 or DNS endpoint")

-- A configured reservation can wake a worker. A closed gate conveys
-- no dispatch permission. Contraction retains the Service, withdrawal
-- leaves a nonzero revision. The admission port also checks the pinned
-- registration, worker enrollment, claimant and launch policy.
inductive RouteState where
  | disabled
  | dormant
  | serving
  deriving BEq

def routeState (id : ExecutorDirectory.Identity) (r : Route)
    (gate : Option Hydra.Agent.WorkerInstance)
    (snapshot : ExecutorDirectory.Snapshot ExecutorDirectory.Address) : RouteState := Id.run do
  if snapshot.identity != id then return .disabled
  let role := ExecutorDirectory.Role.realization r.claimant
  match snapshot.lookup role with
  | none =>
    return if gate.isNone && snapshot.revision role == 0 then .dormant else .disabled
  | some entry =>
    if entry.draining || entry.route != ⟨r.host, r.port⟩ then return .disabled
    let some actor := gate | return .dormant
    return if entry.worker == actor then .serving else .disabled

-- One fixed unit owns the entire one-claimant fleet and its directory.
-- Keep operator intent separate from the immutable installation. Change
-- the protected intent file only while every reconciler is fenced.
structure HostConfig extends WarmConfig where
  actuator : WarmPool.Systemd.Config
  ss : System.FilePath
  deriving FromJson

def HostConfig.read (path : System.FilePath) : IO HostConfig := do
  let c : HostConfig ← IO.ofExcept ((Json.parse (← IO.FS.readFile path)).bind fromJson?)
  c.validate
  ManagedWarm.validateInventoryBatch c.realizationBatch
  unless c.claimants == #[c.route.claimant] && c.actuator.claimant == c.route.claimant &&
      c.controllerTerm.all (fun t => t.installation == c.actuator.installation) &&
      !c.actuator.installation.isEmpty && c.ss.isAbsolute do
    throw (IO.userError "expected one fixed managed host and claimant")
  let identity := (Lean.toJson [c.actuator.installation, c.history, c.wireHistory,
    c.scope, c.pool, c.route.host, toString c.route.port, c.profile]).compress
  return {c with actuator.installation := identity}

def HostConfig.intent (c : HostConfig) : IO String := do
  let path := System.FilePath.mk (c.actuator.journal.toString ++ ".desired")
  unless (← path.symlinkMetadata).type == .file do throw (IO.userError "expected protected host intent")
  return (← IO.FS.readFile path).trimAscii.toString

def HostConfig.desired (c : HostConfig) : IO Bool := do
  match ← c.intent with
  | "running" => return true
  | "stopped" => return false
  | _ => throw (IO.userError "expected running or stopped")

def HostConfig.fleet (c : HostConfig) : WarmPool.Postgres.Config :=
  ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩

def HostConfig.directoryId (c : HostConfig) : ExecutorDirectory.Identity :=
  ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩

end Hydra.Controller.SchedulerPostgresHost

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
