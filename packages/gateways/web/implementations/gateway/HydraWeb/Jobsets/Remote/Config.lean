module

public import HydraFoundation.Hex
public import HydraFoundation.Config
public import HydraJobsetApi.Service
public import HydraWebLocal.Jobsets.Definition
public import HydraWeb.Jobsets.Durable
public import HydraWeb.Jobsets.IetsDurableEvaluator
public import HydraWeb.Jobsets.EvaluationAdmission
public import HydraWeb.Jobsets.Sharded
public import HydraWeb.Jobsets.Notifications
public import HydraWeb.Jobsets.NamedQueue
public import HydraWeb.Jobsets.Publication
public import HydraWeb.Jobsets.NativeAdmission
public import HydraWeb.Jobsets.NativeWorker
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraRegistryRpc.JobsetRunRegistry.Grpc
public import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
public import HydraRegistrySQLite.JobsetRunRegistry
public import HydraWorkerRecoveryPostgres.RouteConfig
public import HydraEvaluationRpc.Grpc.Endpoint
public import HydraTransport.Grpc

/-! Configuration types, validation, independent registry route opening, and
role selection for remote jobset evaluation and realization gateways. -/

section
@[expose] public section

namespace Hydra.Web.Jobsets.EvaluationAdmission

open Lean
open Hydra.Controller.JobsetRunRegistry (InvocationRange Allocation Assignment ScopeOwners)

/-- Independent registry selection. A replacement address must serve the
same owner under the same complete assignment. -/
structure RegistryRoute where
  authority : String
  invocationRanges : Array InvocationRange
  host : String
  port : Nat
  timeoutMs : Option Nat := none
  scopeOwners : Option Json := none

instance : FromJson RegistryRoute where
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    Hydra.Config.rejectUnknownFields fields
        #["authority", "invocationRanges", "host", "port", "timeoutMs", "scopeOwners"] *>
      (RegistryRoute.mk <$>
        Hydra.Config.field fields "authority" <*>
        Hydra.Config.field fields "invocationRanges" <*>
        Hydra.Config.field fields "host" <*>
        Hydra.Config.field fields "port" <*>
        Hydra.Config.optField fields "timeoutMs" <*>
        pure (fields.get? "scopeOwners"))

/-- Only a successful lookup on the policy-qualified endpoint enables
registration. Every subsequent call uses the same qualified authority. -/
def RegistryRoute.open (route : RegistryRoute) (sqlite database : System.FilePath)
    (config : Config) (authorities : Array String) (managedExecution := false)
    (jobsets : Array Scope := #[]) :
    IO (Hydra.Controller.JobsetRunRegistry.Grpc.ByteRegistry × Pool) := do
  let timeout := route.timeoutMs.getD 2000
  unless !route.host.trimAscii.isEmpty && 0 < route.port && route.port < UInt16.size && timeout > 0 do
    throw (IO.userError "expected an independent trigger listener host, port and positive deadline")
  let allocation ← IO.ofExcept (Allocation.reserve route.authority route.invocationRanges)
  let owners ← IO.ofExcept <| route.scopeOwners.mapM (ScopeOwners.check route.authority route.invocationRanges)
  let probe ← match owners with
    | none => pure ByteArray.empty
    | some plan => do
      for jobset in jobsets do
        unless plan.allows (toJson jobset).compress.toUTF8 do
          throw (IO.userError "jobset is outside the configured registry scope ownership")
      let some scope := plan.scopes[0]? | throw (IO.userError "missing owned probe scope")
      pure scope
  let (pool, policy) ← openIndependent sqlite database route.invocationRanges config authorities managedExecution owners
  let assigned ← IO.ofExcept (Assignment.qualified allocation policy)
  let client := Hydra.Controller.JobsetRunRegistry.Grpc.client assigned.binding
    (pure ⟨route.host, route.port.toUInt16, timeout⟩)
  discard (client.lookup probe ByteArray.empty)
  return (client, pool)

end Hydra.Web.Jobsets.EvaluationAdmission

end

section
public section

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset

open Hydra.Evaluator.Journal (Attempt Terminal)

open Hydra.Completion (GuardedStore Key)

open Hydra.Controller.RealizationHandoff (SelectedIntent)

open DurableEvaluator (Accounting reportConflictMessage)

private def require (cond : Bool) (message : String) : IO Unit := do
  unless cond do throw (IO.userError message)

private def requireSome (value : Option α) (message : String) : IO α :=
  value.elim (throw (IO.userError message)) pure

/-! Configuration types, validation, and role selection for remote jobset
evaluation and realization gateways. -/

structure RemoteEvaluator where
  authority : String
  host : String
  port : Nat
  iets : Option String
  deriving FromJson

private def validEvaluatorRoute (route : RemoteEvaluator) : Bool :=
  !route.authority.trimAscii.isEmpty && Hydra.Transport.Grpc.validClientHost route.host &&
    route.port > 0 && route.port < UInt16.size

structure RemoteProfile where
  project : String
  jobset : String
  profile : String
  managedExecution : Option Bool := none
  nixEvalJobs : Option String := none
  /-- Optional exact NAR identity of the source, retained with the evaluator profile. -/
  inputArtifact : Option InputStaging.Artifact := none
  deriving FromJson

inductive RemoteRegistry where
  | sqlite (database : System.FilePath) (executable : Option System.FilePath)
  | postgres (executable : Option System.FilePath)
      (target : Option Hydra.Agent.RecoveryPostgres.Target)
      (route : Option Hydra.Agent.RecoveryPostgres.Routing.Config)

instance : FromJson RemoteRegistry where
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    ((Prod.mk <$>
        Hydra.Config.optField fields "executable" <*>
        Hydra.Config.field fields "backend").andThen fun
      | (executable, "sqlite") =>
        Hydra.Config.Validate.guard
          (!["postgres", "postgresRoute"].any (fun name =>
            (fields.get? name).any (fun value => value != .null)))
          "remote.registry.postgres and remote.registry.postgresRoute require a PostgreSQL registry" *>
        (RemoteRegistry.sqlite <$> Hydra.Config.field fields "database" <*> pure executable)
      | (executable, "postgres") =>
        Hydra.Config.Validate.guard (!((fields.get? "database").any (· != .null)))
          "remote.registry.database requires a SQLite registry" *>
        ((RemoteRegistry.postgres executable <$>
            Hydra.Config.optField fields "postgres" <*>
            Hydra.Config.optField fields "postgresRoute").andThen fun
          | .postgres _ (some _) (some _) =>
            .fail "configure either remote.registry.postgres or remote.registry.postgresRoute"
          | registry => .ok registry)
      | (_, _) => .fail "expected a sqlite or postgres registry")

structure RemoteReservations where
  pool : String
  slots : Nat
  deriving FromJson

structure RemoteConfig where
  evaluator : Option RemoteEvaluator
  retainedEvaluators : Array RemoteEvaluator := #[]
  profiles : Array RemoteProfile := #[]
  shards : Array ShardConfig.Policy := #[]
  shardReplayReports : Option Nat := none
  /-- Byte budget for rebuilding one retained report from gRPC ranges.
  This reader policy is independent of the registered producer and shard plan. -/
  reportReconstructionBytes : Option Nat := none
  registry : RemoteRegistry
  notifications : Option BuildNotifications.Config := none
  triggerRegistry : Option JobsetRunRegistry.ColocatedSQLite.Route := none
  independentRegistry : Option EvaluationAdmission.RegistryRoute := none
  reservations : Option RemoteReservations := none
  publication : Option Publication.Config := none
  evaluationAdmission : Option EvaluationAdmission.Config := none
  realizationWorker : Option NativeWorker.Config := none
  namedQueue : Option NamedQueue.Config := none
  /-- Publish winning grant identifiers and their reservation flags in catalog pages. -/
  readGrants : Bool := false
  /-- Separate registration and reads from the controllers polling the registry. -/
  headlessReconciliation : Bool := false
  /-- Issue native realization grants only through the shared admission journal. -/
  plannedRealization : Bool := false

instance : FromJson RemoteConfig where
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    RemoteConfig.mk <$>
      Hydra.Config.optField fields "evaluator" <*>
      Hydra.Config.fieldD fields "retainedEvaluators" #[] <*>
      Hydra.Config.fieldD fields "profiles" #[] <*>
      Hydra.Config.fieldD fields "shards" #[] <*>
      Hydra.Config.optField fields "shardReplayReports" <*>
      Hydra.Config.optField fields "reportReconstructionBytes" <*>
      Hydra.Config.field fields "registry" <*>
      Hydra.Config.optField fields "notifications" <*>
      Hydra.Config.optField fields "triggerRegistry" <*>
      Hydra.Config.optField fields "independentRegistry" <*>
      Hydra.Config.optField fields "reservations" <*>
      Hydra.Config.optField fields "publication" <*>
      Hydra.Config.optField fields "evaluationAdmission" <*>
      Hydra.Config.optField fields "realizationWorker" <*>
      Hydra.Config.optField fields "namedQueue" <*>
      Hydra.Config.fieldD fields "readGrants" false <*>
      Hydra.Config.fieldD fields "headlessReconciliation" false <*>
      Hydra.Config.fieldD fields "plannedRealization" false

/-- Apply the native reader default to all routes, including relocated shards. -/
@[expose] public def RemoteConfig.reconstructionBytes (remote : RemoteConfig) : Nat :=
  remote.reportReconstructionBytes.getD Grpc.maxReportBytes

/-- Algebraic classification of valid remote gateway execution topologies.
Derived from `RemoteConfig` so wire JSON format and existing field projections
remain unchanged while mode invariants are checked in one place. -/
inductive ExecutionTopology where
  /-- Direct registration and unscheduled realization (optionally with notifications). -/
  | ordinary
  /-- Split listener/controller with reserved evaluation and fixed or evidenced worker. -/
  | headless (worker : NativeWorker.Config) (evaluationAdmission : EvaluationAdmission.Config)
      (reservations : RemoteReservations) (planned : Bool)
  /-- Scheduled evaluation and realization through a named queue authority. -/
  | scheduled (namedQueue : NamedQueue.Config)
  /-- Sharded evaluation over a fixed partition plan. -/
  | sharded (shards : Array ShardConfig.Policy) (replayReports : Option Nat)

/-- Classify and validate `remote`'s mode switches into a single `ExecutionTopology`. -/
def RemoteConfig.topology (remote : RemoteConfig) : Except String ExecutionTopology := do
  if remote.headlessReconciliation then
    let some worker := remote.realizationWorker
      | throw "headlessReconciliation requires a native realizationWorker"
    match remote.registry with
    | .sqlite .. | .postgres _ (some _) none => pure ()
    | .postgres _ none (some route) =>
      unless route.postgres.isSome && route.database.isNone && route.sqlite.isNone &&
          !remote.plannedRealization && remote.notifications.isNone do
        throw "routed headlessReconciliation requires an external PostgreSQL authority without a planner or notifications"
      if worker.dynamicScope.isSome && worker.publication.isNone then
        throw "routed headlessReconciliation with dynamicScope requires retained worker publication"
    | _ => throw "headlessReconciliation requires one explicit registry authority"
    let some evaluationAdmission := remote.evaluationAdmission
      | throw "headlessReconciliation requires evaluationAdmission and a fixed reserved worker route"
    let some reservations := remote.reservations
      | throw "headlessReconciliation requires evaluationAdmission and a fixed reserved worker route"
    unless remote.evaluator.isSome &&
        remote.triggerRegistry.isNone && remote.namedQueue.isNone && remote.publication.isNone &&
        remote.shards.isEmpty && remote.shardReplayReports.isNone && worker.movableEndpoint != some true &&
        worker.previousEndpoint.isNone && (if worker.dynamicScope.isSome then worker.profiles.isEmpty
          else !worker.profiles.isEmpty && worker.publication.isNone) do
      throw "headlessReconciliation requires evaluationAdmission and a fixed reserved worker route"
    return .headless worker evaluationAdmission reservations remote.plannedRealization
  if let some namedQueue := remote.namedQueue then
    return .scheduled namedQueue
  if !remote.shards.isEmpty then
    return .sharded remote.shards remote.shardReplayReports
  return .ordinary

/-- A separate controller needs both reservation authorities. For routed
writers require an external authority and either fixed profiles or an
evidenced worker with a retained destination. The PostgreSQL adapter checks
the launch stores and opens the receiver for both roles. Replicas must
share the protected receiver and its retention directory. -/
def RemoteConfig.checkHeadless (remote : RemoteConfig) : Except String Unit := do
  unless remote.headlessReconciliation do throw "expected remote.headlessReconciliation = true"
  discard remote.topology

/-- Pin the split controller and listener to the same external route identity
and data cluster. Service names and the elected writer may change. The
enclosing PostgreSQL mode also binds the scope and evaluator policy. Keep
the earlier fixed and direct policy bytes unchanged. -/
@[expose] public def NativeWorker.Policy.postgresBinding (policy : NativeWorker.Policy) (worker : ByteArray)
    (route : Option Hydra.Agent.RecoveryPostgres.Routing.Target) : ByteArray :=
  let binding := policy.binding worker
  match policy, route with
  | .headless, some ⟨.postgres _ identity dataSystemId, _, _⟩ =>
    (Json.mkObj [("routeAuthority", toJson identity), ("dataSystemId", toJson dataSystemId),
      ("policy", toJson (Hydra.Hex.encode binding))]).compress.toUTF8
  | _, _ => binding

/-- A headless gateway registers and reads. Only the separate controller
may initiate reconciliation. The ordinary gateway keeps both wake paths. -/
@[expose] public def RemoteConfig.withGateway (remote : RemoteConfig) (durable : DurableService)
    (list : IO (Array Summary)) (read : String → String → IO (Option Detail))
    (wake : DurableReceipt → BaseIO Bool) (poll : IO α → IO α)
    (use : Hydra.Jobset.Service → IO α) : IO α :=
  if remote.headlessReconciliation then use (durable.gateway list read (fun _ => pure false))
  else poll (use (durable.gateway list read wake))

inductive Reconciliation where
  | detached
  | active (advance : NativeWorker.Pool → Key → Iets.Job → String → IO Unit)
      (planner : Option NativeAdmission.Planner)

/-- One controller step. Leave unknown work, a missing grant and a hold
awaiting retirement eligible for the next recovery pass. -/
@[expose] public def RemoteConfig.advanceWorker (remote : RemoteConfig) (worker : NativeWorker.Pool)
    (key : Key) (job : Iets.Job) (output : String) : IO Unit := do
  let advance := if remote.plannedRealization then worker.advanceGranted else worker.advance
  unless ← advance key job output do
    throw (IO.userError "Native worker completion or retirement remains unconfirmed")

@[expose] public def RemoteConfig.listenerRole (remote : RemoteConfig) : Reconciliation :=
  if remote.headlessReconciliation then .detached else .active remote.advanceWorker none

def pinnedTool (executable : Option System.FilePath) (environment : String) : IO System.FilePath := do
  let path ← match executable with
    | some path => pure path
    | none => System.FilePath.mk <$>
        (requireSome (← IO.getEnv environment) s!"expected an explicit tool or {environment}")
  require path.isAbsolute s!"expected an absolute path for {environment}"
  return path

/-- Audit one committed fixed mixed trigger using the ordinary local SQLite
registry. Resolve the original plan through the configured protected readers.
This path never boots a listener, allocator, worker or background controller. -/
def RemoteConfig.auditShardInventory (remote : RemoteConfig) (config : Config)
    (scope : Scope) (trigger : String) : IO (Option Json) := OptionT.run do
  let .sqlite database executable := remote.registry | failure
  guard (remote.triggerRegistry.isNone && remote.independentRegistry.isNone &&
    remote.namedQueue.isNone && config.jobsets.any (fun j => (j.project, j.name) == scope) &&
    !remote.profiles.any (fun p => (p.project, p.jobset) == scope))
  let #[policy] := remote.shards.filter (fun p => (p.project, p.jobset) == scope) | failure
  let sqlite ← OptionT.lift <| pinnedTool executable "HYDRA_WEB_SQLITE"
  let run ← OptionT.mk <| DurableReceipt.lookup (SQLiteJobsetRunRegistry.lookupReadOnly sqlite database)
    scope trigger
  guard (!policy.replacements.any (·.any (·.invocation == run.attempt.invocation.toNat)))
  let counts ← OptionT.mk <| Sharded.auditPartition sqlite database run policy.plan
    remote.shardReplayReports remote.reconstructionBytes
  return Json.mkObj [("runId", toJson run.attempt.invocation.toNat), ("reports", toJson counts)]

def RemoteConfig.checkNotificationMode (remote : RemoteConfig) : IO Unit :=
  require (!remote.headlessReconciliation && !remote.plannedRealization && remote.namedQueue.isNone &&
      remote.reservations.isNone && remote.publication.isNone && remote.realizationWorker.isNone)
    "remote.notifications requires ordinary unscheduled realization"

/-- Provision only the fixed publisher and its ordered roster. A later
gateway must present the returned identity before opening any writer. -/
def RemoteConfig.provisionNotificationSource (remote : RemoteConfig) : IO String := do
  remote.checkNotificationMode
  let notifications ← requireSome remote.notifications "expected remote.notifications"
  let .postgres executable (some target) none := remote.registry
    | throw (IO.userError "expected a fixed PostgreSQL registry service")
  require (remote.shards.isEmpty && remote.triggerRegistry.isNone) "expected a colocated PostgreSQL source"
  notifications.provision (target.connection (← pinnedTool executable "HYDRA_WEB_PSQL"))

@[expose] public def RemoteEvaluator.endpoint (evaluator : RemoteEvaluator) : Grpc.Endpoint :=
  { host := evaluator.host, port := evaluator.port.toUInt16 }

def configuredProfile (config : RemoteConfig) (jobset : Jobset) : IO Profiles.Profile := do
  let offered := config.profiles.filter fun profile => profile.project == jobset.project && profile.jobset == jobset.name
  let #[profile] := offered | throw (IO.userError s!"expected one remote profile for {jobset.project}/{jobset.name}")
  require (Profiles.validKey profile.profile) "invalid configured evaluation profile"
  return {
    key := profile.profile
    source := jobset.source
    evaluationArgs := jobset.evaluationArgs
    bindingDescriptor := ← IetsDurableEvaluator.bindingDescriptor (profile.managedExecution.getD false)
      profile.nixEvalJobs profile.inputArtifact }

-- Count the distinct profiles selected by the current configuration for
-- each evaluator authority. Retained read routes alone are not placements.

def RemoteConfig.evaluationMachines (remote : RemoteConfig)
    (targets : Array Jobset) : Array Machine := Id.run do
  let single : Array String := match remote.namedQueue.bind (·.evaluationPlacements) with
    | some placements => placements.map (·.authority)
    | none => remote.evaluator.toList.toArray.map (·.authority)
  let mut keys : Std.HashSet String := {}
  for profile in remote.profiles do
    if targets.any (fun job => job.project == profile.project && job.name == profile.jobset) then
      keys := keys.insert profile.profile
  let mut profiles : Std.HashMap String (Std.HashSet String) := {}
  if !keys.isEmpty then
    for authority in single do
      profiles := profiles.insert authority keys
  for shard in remote.shards do
    for worker in shard.plan.workers do
      let group := profiles.getD worker.authority {}
      profiles := profiles.insert worker.authority (group.insert worker.profile)
  return profiles.toArray.mapIdx fun i (_, group) =>
    { role := .evaluation, name := s!"Evaluator {i + 1}", profiles := some group.size }

end Hydra.Web.Jobsets

end
