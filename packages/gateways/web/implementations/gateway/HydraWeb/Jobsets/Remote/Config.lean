module

public import HydraFoundation.Hex
public import HydraFoundation.Config
public import HydraWeb.Jobsets.ReadDetail
public import HydraWeb.Jobsets.Notifications
public import HydraWeb.Jobsets.PostgresNotifications
public import HydraWeb.Jobsets.Sharded
public import HydraWeb.Jobsets.SelectedPublication
public import HydraWeb.Jobsets.EvaluationAdmission
public import HydraWeb.Jobsets.IndependentRegistry
public import HydraWeb.Jobsets.IetsDurableEvaluator
public import HydraWeb.Jobsets.NativeWorker
public import HydraWeb.Jobsets.NativeAdmission
public import HydraWeb.Jobsets.NamedQueue
public import HydraWorkerRecoveryPostgres.RouteConfig
public import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
public import HydraRegistrySQLite.JobsetRunRegistry
public import HydraEvaluationRpc.Grpc.Endpoint

/-! Configuration types, validation, and role selection for remote jobset
evaluation and realization gateways. -/

public section

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset

open Hydra.Completion (Key)

structure RemoteEvaluator where
  authority : String
  host : String
  port : Nat
  iets : Option String
  deriving FromJson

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
    let mkConfig
        (plannedRealization headlessReconciliation : Bool)
        (evaluator : Option RemoteEvaluator)
        (retainedEvaluators : Array RemoteEvaluator)
        (profiles : Array RemoteProfile)
        (shards : Array ShardConfig.Policy)
        (shardReplayReports reportReconstructionBytes : Option Nat)
        (registry : RemoteRegistry)
        (notifications : Option BuildNotifications.Config)
        (independentRegistry : Option EvaluationAdmission.RegistryRoute)
        (triggerRegistry : Option JobsetRunRegistry.ColocatedSQLite.Route)
        (reservations : Option RemoteReservations)
        (publication : Option Publication.Config)
        (evaluationAdmission : Option EvaluationAdmission.Config)
        (readGrants : Bool)
        (namedQueue : Option NamedQueue.Config)
        (realizationWorker : Option NativeWorker.Config) : RemoteConfig :=
      { plannedRealization, headlessReconciliation, evaluator, retainedEvaluators, profiles,
        shards, shardReplayReports, reportReconstructionBytes, registry, notifications,
        independentRegistry, triggerRegistry, reservations, publication, evaluationAdmission,
        readGrants, namedQueue, realizationWorker }
    mkConfig <$>
      Hydra.Config.fieldD fields "plannedRealization" false <*>
      Hydra.Config.fieldD fields "headlessReconciliation" false <*>
      Hydra.Config.optField fields "evaluator" <*>
      Hydra.Config.fieldD fields "retainedEvaluators" #[] <*>
      Hydra.Config.fieldD fields "profiles" #[] <*>
      Hydra.Config.fieldD fields "shards" #[] <*>
      Hydra.Config.optField fields "shardReplayReports" <*>
      Hydra.Config.optField fields "reportReconstructionBytes" <*>
      Hydra.Config.field fields "registry" <*>
      Hydra.Config.optField fields "notifications" <*>
      Hydra.Config.optField fields "independentRegistry" <*>
      Hydra.Config.optField fields "triggerRegistry" <*>
      Hydra.Config.optField fields "reservations" <*>
      Hydra.Config.optField fields "publication" <*>
      Hydra.Config.optField fields "evaluationAdmission" <*>
      Hydra.Config.fieldD fields "readGrants" false <*>
      Hydra.Config.optField fields "namedQueue" <*>
      Hydra.Config.optField fields "realizationWorker"

/-- Apply the native reader default to all routes, including relocated shards. -/
@[expose] public def RemoteConfig.reconstructionBytes (remote : RemoteConfig) : Nat :=
  remote.reportReconstructionBytes.getD Grpc.maxReportBytes

/-- A separate controller needs both reservation authorities. For routed
writers require an external authority and either fixed profiles or an
evidenced worker with a retained destination. The PostgreSQL adapter checks
the launch stores and opens the receiver for both roles. Replicas must
share the protected receiver and its retention directory. -/
def RemoteConfig.checkHeadless (remote : RemoteConfig) : Except String Unit := do
  unless remote.headlessReconciliation do throw "expected remote.headlessReconciliation = true"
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
  unless remote.evaluator.isSome && remote.evaluationAdmission.isSome && remote.reservations.isSome &&
      remote.triggerRegistry.isNone && remote.namedQueue.isNone && remote.publication.isNone &&
      remote.shards.isEmpty && remote.shardReplayReports.isNone && worker.movableEndpoint != some true &&
      worker.previousEndpoint.isNone && (if worker.dynamicScope.isSome then worker.profiles.isEmpty
        else !worker.profiles.isEmpty && worker.publication.isNone) do
    throw "headlessReconciliation requires evaluationAdmission and a fixed reserved worker route"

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
    | none => do
      let some path ← IO.getEnv environment | throw (IO.userError s!"expected an explicit tool or {environment}")
      pure (System.FilePath.mk path)
  unless path.isAbsolute do throw (IO.userError s!"expected an absolute path for {environment}")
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

def RemoteConfig.checkNotificationMode (remote : RemoteConfig) : IO Unit := do
  unless !remote.headlessReconciliation && !remote.plannedRealization && remote.namedQueue.isNone &&
      remote.reservations.isNone && remote.publication.isNone && remote.realizationWorker.isNone do
    throw (IO.userError "remote.notifications requires ordinary unscheduled realization")

/-- Provision only the fixed publisher and its ordered roster. A later
gateway must present the returned identity before opening any writer. -/
def RemoteConfig.provisionNotificationSource (remote : RemoteConfig) : IO String := do
  remote.checkNotificationMode
  let some notifications := remote.notifications | throw (IO.userError "expected remote.notifications")
  let .postgres executable (some target) none := remote.registry
    | throw (IO.userError "expected a fixed PostgreSQL registry service")
  unless remote.shards.isEmpty && remote.triggerRegistry.isNone do
    throw (IO.userError "expected a colocated PostgreSQL source")
  let service := target.connection (← pinnedTool executable "HYDRA_WEB_PSQL")
  notifications.provision service

@[expose] public def RemoteEvaluator.endpoint (evaluator : RemoteEvaluator) : Grpc.Endpoint :=
  { host := evaluator.host, port := evaluator.port.toUInt16 }

def configuredProfile (config : RemoteConfig) (jobset : Jobset) : IO Profiles.Profile := do
  let offered := config.profiles.filter fun profile => profile.project == jobset.project && profile.jobset == jobset.name
  let #[profile] := offered | throw (IO.userError s!"expected one remote profile for {jobset.project}/{jobset.name}")
  unless Profiles.validKey profile.profile do throw (IO.userError "invalid configured evaluation profile")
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
