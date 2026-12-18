import HydraFoundation.EST
import HydraFoundation.Hex
import HydraWeb.Jobsets.ReadDetail
import HydraWeb.Jobsets.Verdict
import HydraWeb.Jobsets.Recovery
import HydraWeb.Jobsets.Notifications
import HydraWeb.Jobsets.PostgresNotifications
import HydraWeb.Jobsets.Sharded
import HydraWeb.Jobsets.SQLiteMode
import HydraWeb.Jobsets.PostgresCatalog
import HydraWeb.Jobsets.PostgresMode
import HydraWeb.Jobsets.SelectedPublication
import HydraWebLocal.Jobsets.OutputPath
import HydraWeb.Jobsets.SharedResult
import HydraWeb.Jobsets.EvaluationAdmission
import HydraWeb.Jobsets.IndependentRegistry
import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraWeb.Jobsets.NativeWorker
import HydraWeb.Jobsets.NativeAdmission
import HydraWeb.Jobsets.NativeFamily
import HydraWeb.Jobsets.NamedQueue
import HydraWeb.Jobsets.NamedPublication
import HydraWeb.Jobsets.NamedCatalog
import HydraWorkerRecoveryPostgres.RouteConfig
import HydraRegistryRealizationApi.RealizationRegistration
import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
import HydraAdmissionPostgres.GrantProposalJournal
import HydraAdmissionSQLite.GrantProposalJournal
import HydraAdmissionSQLite.SharedRealization
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraSqlPostgres.Transaction
import HydraCompletionPostgres.Store
import HydraCompletionSQLite.Store
import HydraEvaluationRpc.Grpc.Endpoint
import HydraTransport.Grpc

/-! Compose the configured remote evaluator and the durable realization path.
An optional shared reservation pool accounts for issued realization calls
across gateways that use one local SQLite registry. -/

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset
open Hydra.Evaluator.Journal (Attempt Terminal)
open Hydra.Completion (GuardedStore Key)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open DurableEvaluator (Accounting reportConflictMessage)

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
  fromJson? json := do
    let fields ← json.getObj?
    let executable ← (fields.get? "executable").mapM (fromJson? (α := System.FilePath))
    match ← json.getObjValAs? String "backend" with
    | "sqlite" =>
      if ["postgres", "postgresRoute"].any (fun name =>
          (fields.get? name).any (fun value => value != .null)) then
        throw "remote.registry.postgres and remote.registry.postgresRoute require a PostgreSQL registry"
      return .sqlite (← json.getObjValAs? System.FilePath "database") executable
    | "postgres" =>
      if (fields.get? "database").any (· != .null) then
        throw "remote.registry.database requires a SQLite registry"
      let target ← (fields.get? "postgres").mapM (fromJson? (α := Option Hydra.Agent.RecoveryPostgres.Target))
      let route ← (fields.get? "postgresRoute").mapM
        (fromJson? (α := Option Hydra.Agent.RecoveryPostgres.Routing.Config))
      if target.join.isSome && route.join.isSome then
        throw "configure either remote.registry.postgres or remote.registry.postgresRoute"
      return .postgres executable target.join route.join
    | _ => throw "expected a sqlite or postgres registry"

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
  fromJson? json := do
    let fields ← json.getObj?
    return {
      plannedRealization := (← (fields.get? "plannedRealization").mapM
        (fromJson? (α := Bool))).getD false
      headlessReconciliation := (← (fields.get? "headlessReconciliation").mapM
        (fromJson? (α := Bool))).getD false
      evaluator := (← (fields.get? "evaluator").mapM (fromJson? (α := Option RemoteEvaluator))).join
      retainedEvaluators := (← (fields.get? "retainedEvaluators").mapM fromJson?).getD #[]
      profiles := (← (fields.get? "profiles").mapM fromJson?).getD #[]
      shards := (← (fields.get? "shards").mapM fromJson?).getD #[]
      shardReplayReports := (← (fields.get? "shardReplayReports").mapM (fromJson? (α := Option Nat))).join
      reportReconstructionBytes := (← (fields.get? "reportReconstructionBytes").mapM
        (fromJson? (α := Option Nat))).join
      registry := ← json.getObjValAs? RemoteRegistry "registry"
      notifications := (← (fields.get? "notifications").mapM
        (fromJson? (α := Option BuildNotifications.Config))).join
      independentRegistry := ← (fields.get? "independentRegistry").mapM
        (fromJson? (α := EvaluationAdmission.RegistryRoute))
      triggerRegistry := (← (fields.get? "triggerRegistry").mapM
        (fromJson? (α := Option JobsetRunRegistry.ColocatedSQLite.Route))).join
      reservations := (← (fields.get? "reservations").mapM (fromJson? (α := Option RemoteReservations))).join
      publication := (← (fields.get? "publication").mapM (fromJson? (α := Option Publication.Config))).join
      evaluationAdmission := (← (fields.get? "evaluationAdmission").mapM
        (fromJson? (α := Option EvaluationAdmission.Config))).join
      readGrants := ← fromJson? (fields.getD "readGrants" (toJson false))
      namedQueue := (← (fields.get? "namedQueue").mapM (fromJson? (α := Option NamedQueue.Config))).join
      realizationWorker := (← (fields.get? "realizationWorker").mapM
        (fromJson? (α := Option NativeWorker.Config))).join }

/-- Apply the native reader default to all routes, including relocated shards. -/
def RemoteConfig.reconstructionBytes (remote : RemoteConfig) : Nat :=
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
def NativeWorker.Policy.postgresBinding (policy : NativeWorker.Policy) (worker : ByteArray)
    (route : Option Hydra.Agent.RecoveryPostgres.Routing.Target) : ByteArray :=
  let binding := policy.binding worker
  match policy, route with
  | .headless, some ⟨.postgres _ identity dataSystemId, _, _⟩ =>
    (Json.mkObj [("routeAuthority", toJson identity), ("dataSystemId", toJson dataSystemId),
      ("policy", toJson (Hydra.Hex.encode binding))]).compress.toUTF8
  | _, _ => binding

/-- The two roles can have different local connection files and writer
rosters. Equality of the stored policy does not establish that either
roster reaches the right history. -/
theorem NativeWorker.Policy.headless_postgres_binding (worker : ByteArray)
    (authority : Hydra.Completion.PromotionRoute.Postgres.Identity) (dataSystemId : Nat)
    (scope : String) (left right : Hydra.Sql.Postgres.Service)
    (xs ys : Array Hydra.Agent.RecoveryPostgres.Routing.Writer) :
    postgresBinding .headless worker (some ⟨.postgres left authority dataSystemId, scope, xs⟩) =
      postgresBinding .headless worker (some ⟨.postgres right authority dataSystemId, scope, ys⟩) := rfl

/-- A headless gateway registers and reads. Only the separate controller
may initiate reconciliation. The ordinary gateway keeps both wake paths. -/
def RemoteConfig.withGateway (remote : RemoteConfig) (durable : DurableService)
    (list : IO (Array Summary)) (read : String → String → IO (Option Detail))
    (wake : DurableReceipt → BaseIO Bool) (poll : IO α → IO α)
    (use : Hydra.Jobset.Service → IO α) : IO α :=
  if remote.headlessReconciliation then use (durable.gateway list read (fun _ => pure false))
  else poll (use (durable.gateway list read wake))

/-- In the separated role neither a trigger nor startup uses the supplied
reconciliation callback. Registration and both observations are unchanged. -/
theorem RemoteConfig.headless_gateway {remote : RemoteConfig}
    (separate : remote.headlessReconciliation = true) (durable : DurableService)
    (list : IO (Array Summary)) (read : String → String → IO (Option Detail))
    (wake : DurableReceipt → BaseIO Bool) (poll : IO α → IO α)
    (use : Hydra.Jobset.Service → IO α) :
    remote.withGateway durable list read wake poll use =
      use (durable.gateway list read (fun _ => pure false)) := by
  simp [withGateway, separate]

private abbrev TriggerRegistry := JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
private abbrev IntentRegistry := RealizationHandoff.Registry Attempt (List String) String ByteArray

private structure ReservedPublication where
  destination : Publication.Destination
  pool : SharedRealization.Pool
    (Hydra.Completion.Evidenced.Decision ByteArray) (Hydra.Completion.Evidenced.Observation ByteArray)

private structure NativeDriver where
  advance : Key → Iets.Job → String → IO Unit
  admission : Option NativeAdmission.Controller

private inductive Reconciliation where
  | detached
  | active (advance : NativeWorker.Pool → Key → Iets.Job → String → IO Unit)
      (planner : Option NativeAdmission.Planner)

private structure Stores where
  triggers : TriggerRegistry
  intents : IntentRegistry
  completion : GuardedStore
  shared : Option SharedResult.Pool
  publication : Option Publication.Gateway
  reservedPublication : Option ReservedPublication
  evaluation : Option EvaluationAdmission.Pool
  worker : Option NativeWorker.Observer
  driver : Option NativeDriver
  catalog : Option (Array Jobset → String → CatalogQuery → IO CatalogResult) := none
  notifications : Option (BuildNotifications.PostgresAccess × EvaluationAdmission.PostgresPolicy) := none

private def pinnedTool (executable : Option System.FilePath) (environment : String) : IO System.FilePath := do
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
    (scope : Scope) (trigger : String) : IO (Option Json) := do
  let .sqlite database executable := remote.registry | return none
  unless remote.triggerRegistry.isNone && remote.independentRegistry.isNone &&
      remote.namedQueue.isNone && config.jobsets.any (fun j => (j.project, j.name) == scope) &&
      !remote.profiles.any (fun p => (p.project, p.jobset) == scope) do return none
  let #[policy] := remote.shards.filter (fun p => (p.project, p.jobset) == scope) | return none
  let sqlite ← pinnedTool executable "HYDRA_WEB_SQLITE"
  let some run ← DurableReceipt.lookup (SQLiteJobsetRunRegistry.lookupReadOnly sqlite database)
      scope trigger | return none
  if policy.replacements.any (·.any (·.invocation == run.attempt.invocation.toNat)) then return none
  let some counts ← Sharded.auditPartition sqlite database run policy.plan
      remote.shardReplayReports remote.reconstructionBytes | return none
  return some (Json.mkObj [("runId", toJson run.attempt.invocation.toNat), ("reports", toJson counts)])

private def RemoteConfig.checkNotificationMode (remote : RemoteConfig) : IO Unit := do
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

/-- Open the proposal journal only for the planned controller. A detached
listener still checks the persistent policy during store bootstrap. -/
private def openDriver (role : Reconciliation)
    (reservations : Option RemoteReservations) (worker : Option NativeWorker.Pool)
    (openJournal : String → IO (GrantProposalJournal.Journal UInt64 UInt64 String)) :
    IO (Option NativeDriver) := do
  let .active advance planner := role | return none
  let admission ← planner.mapM fun plan => do
    let (some pool, some native) := (reservations, worker)
      | throw (IO.userError "planned realization requires a reserved native worker")
    let journal ← openJournal ("native-realization/" ++ pool.pool)
    NativeAdmission.openWith journal pool.pool pool.slots native plan
  return worker.map fun pool => ⟨advance pool, admission⟩

private def RemoteRegistry.open (config : RemoteRegistry) (direct : Option Config)
    (reservations : Option RemoteReservations) (publication : Option Publication.Config)
    (evaluation : Option (EvaluationAdmission.Config × Array String))
    (worker : Option NativeWorker.Config) (managedEvaluation scheduled : Bool)
    (policy : NativeWorker.Policy) (readGrants : Bool)
    (role : Reconciliation) (notifications : Option BuildNotifications.Config)
    (independent : Option EvaluationAdmission.RegistryRoute) : IO Stores := do
  let last := UInt64.ofNatLT (UInt64.size - 1) (by decide)
  match config with
  | .sqlite database executable =>
    let sqlite ← pinnedTool executable "HYDRA_WEB_SQLITE"
    let localRegistry ← SQLiteJobsetRunRegistry.openRegistry sqlite database
    let (triggers, evaluation) ← match independent with
      | none => pure (localRegistry, ← EvaluationAdmission.openSQLite sqlite database evaluation managedEvaluation)
      | some route => do
        let some (config, authorities) := evaluation
          | throw (IO.userError "independent registration requires evaluator admission")
        let scopes := direct.toArray.flatMap fun gateway => gateway.jobsets.map fun j => (j.project, j.name)
        let (registry, pool) ← route.open sqlite database config authorities managedEvaluation scopes
        pure (registry, some pool)
    let first := if scheduled then DurableQueue.firstRealization else 0
    let intents ← SQLiteRealizationRegistration.openRegistration sqlite database first last
    let completion ← Hydra.Completion.SQLite.openGuardedStore sqlite database
    if scheduled then
      return ⟨triggers, intents, completion, none, none, none, none, none, none, none, none⟩
    let some gateway := direct | throw (IO.userError "missing direct execution tools")
    let tools := gateway.tools
    if let some worker := worker then
      let some declared := reservations | throw (IO.userError "native worker dispatch requires a reservation pool")
      unless worker.movableEndpoint == some true || worker.dynamicScope.isSome do
        SQLiteMode.bind sqlite database (.nativeWorker (policy.binding (worker.binding tools)))
      let native ← NativeWorker.openSQLite sqlite database declared.pool declared.slots.toUInt64 worker tools policy
      let driver ← openDriver role reservations (some native)
        (SQLiteGrantProposalJournal.openJournal sqlite database)
      return ⟨triggers, intents, completion, none, none, none, evaluation, some native.observer, driver, none, none⟩
    match reservations, publication with
    | some declared, some configuration =>
      let destination ← Publication.openDestination tools configuration
      let pool ← SharedRealization.openEvidenceSQLite sqlite database declared.pool declared.slots.toUInt64
      let binding ← IO.ofExcept (SharedResult.reservedBinding gateway destination.binding)
      SQLiteMode.bind sqlite database (.reservedRetained binding)
      return ⟨triggers, intents, completion, none, none, some ⟨destination, pool⟩, evaluation, none, none, none, none⟩
    | some declared, none =>
      SQLiteMode.bind sqlite database (.sharedResult (← IO.ofExcept (SharedResult.binding gateway)))
      let shared ← SharedRealization.openEvidenceSQLite sqlite database declared.pool declared.slots.toUInt64
      return ⟨triggers, intents, completion, some shared, none, none, evaluation, none, none, none, none⟩
    | none, some configuration =>
      let gateway ← Publication.openGateway sqlite database tools configuration
      SQLiteMode.bind sqlite database (.retained gateway.binding)
      return ⟨triggers, intents, completion, none, some gateway, none, evaluation, none, none, none, none⟩
    | none, none =>
      SQLiteMode.bind sqlite database .ordinary
      return ⟨triggers, intents, completion, none, none, none, evaluation, none, none, none, none⟩
  | .postgres executable target routed =>
    let some gateway := direct | throw (IO.userError "missing direct execution tools")
    let tools := gateway.tools
    if worker.isSome && target.isNone && routed.isNone then
      throw (IO.userError "native PostgreSQL realization requires an explicit registry service")
    if routed.isSome && worker.isNone then
      throw (IO.userError "remote.registry.postgresRoute requires native worker realization")
    if reservations.isSome && worker.isNone then
      throw (IO.userError "direct shared gateway realization requires a SQLite registry")
    if publication.isSome then throw (IO.userError "retained gateway publication requires a SQLite registry")
    if evaluation.isSome && target.isNone && routed.isNone then
      throw (IO.userError "shared PostgreSQL evaluation requires an explicit registry service or route")
    let psql ← pinnedTool executable "HYDRA_WEB_PSQL"
    let service := target.map (·.connection psql)
    let route ← routed.mapM (·.resolve psql "HYDRA_WEB_SQLITE")
    let scope := route.map (·.scope)
    let evaluationPolicy ← IO.ofExcept (EvaluationAdmission.postgresPolicy evaluation managedEvaluation scope)
    let managed ← (worker.filter (·.dynamicScope.isSome)).mapM fun config => do
      let some declared := reservations
        | throw (IO.userError "dynamicScope requires a reservation pool")
      NativeWorker.prepareEvidencePostgres service route declared.pool declared.slots.toUInt64 config tools policy
    let access ← notifications.mapM fun config => do
      let some fixed := service | throw (IO.userError "expected a fixed PostgreSQL notification source")
      config.postgres fixed
    let execute := match managed, route, service with
      | some prepared, _, _ => prepared.execute
      | none, some route, _ => route.transaction
      | none, none, some service => service.transaction
      | none, none, none => Hydra.Sql.Postgres.transactionOn { cmd := psql.toString }
    -- Bind every handle before schema bootstrap. A projection-only check
    -- cannot prevent a grant or resolution from crossing publishers.
    let execute := access.elim execute (·.publisher.transaction)
    let triggers ← PostgresJobsetRunRegistry.openWith execute
    let intents ← PostgresRealizationRegistration.openWith execute 0 last
    let completion ← Hydra.Completion.Postgres.openGuardedWith execute
    if let some prepared := managed then
      let (native, binding, evidence, evaluation) ← NativeWorker.openEvidencePostgres prepared evaluationPolicy
      let catalog := PostgresCatalog.read execute native binding route evaluationPolicy.poolBinding
        evidence.pool evidence.slots.toNat (readGrants := readGrants) (evidence := some evidence)
      let driver ← openDriver role reservations (some native) (PostgresGrantProposalJournal.openWith execute)
      return ⟨triggers, intents, completion, none, none, none, evaluation, some native.observer, driver, some catalog, none⟩
    let native ← worker.mapM fun worker => do
      let some declared := reservations
        | throw (IO.userError "native worker dispatch requires a reservation pool")
      if let some route := route then
        let (store, _) ← Hydra.Agent.RecoveryPostgres.Routing.openPool route declared.pool declared.slots.toUInt64
        return ← NativeWorker.openWith store worker tools
      let some service := service
        | throw (IO.userError "native PostgreSQL realization requires an explicit registry service")
      NativeWorker.openPostgres service declared.pool declared.slots.toUInt64 worker tools
    let binding := worker.map fun config => policy.postgresBinding (config.binding tools) route
    let evaluation ← EvaluationAdmission.openPostgres execute evaluationPolicy
      (PostgresMode.statement binding scope evaluationPolicy.poolBinding)
    let driver ← openDriver role reservations native (PostgresGrantProposalJournal.openWith execute)
    let catalog := do
      let worker ← native
      let declared ← reservations
      let policy ← binding
      return PostgresCatalog.read execute worker policy route evaluationPolicy.poolBinding
        declared.pool declared.slots (readGrants := readGrants)
    return ⟨triggers, intents, completion, none, none, none, evaluation, native.map (·.observer), driver, catalog,
      access.map (·, evaluationPolicy)⟩

def RemoteEvaluator.endpoint (evaluator : RemoteEvaluator) : Grpc.Endpoint :=
  { host := evaluator.host, port := evaluator.port.toUInt16 }

private def configuredProfile (config : RemoteConfig) (jobset : Jobset) : IO Profiles.Profile := do
  let offered := config.profiles.filter fun profile => profile.project == jobset.project && profile.jobset == jobset.name
  let #[profile] := offered | throw (IO.userError s!"expected one remote profile for {jobset.project}/{jobset.name}")
  unless Profiles.validKey profile.profile do throw (IO.userError "invalid configured evaluation profile")
  return {
    key := profile.profile
    source := jobset.source
    evaluationArgs := jobset.evaluationArgs
    bindingDescriptor := ← IetsDurableEvaluator.bindingDescriptor (profile.managedExecution.getD false)
      profile.nixEvalJobs profile.inputArtifact }

private structure BuildObservation where
  active : Bool := false
  result : Option (Except String Realized) := none

private def buildKey (key : Key) : UInt64 × UInt64 := (key.request, key.generation)

private structure RunObservation where
  attempt : Attempt
  builds : Std.HashMap (UInt64 × UInt64) BuildObservation := {}
  message : Option String := none
  reportConflict : Option String := none

private structure AccountingSnapshot where
  grant : Option NamedQueue.EvaluationGrant
  receipt : DurableReceipt
  source : ByteArray
  marker : Terminal EvaluationOutcome
  retained : Array (SelectedIntent × Key)

private def AccountingSnapshot.agrees (left right : AccountingSnapshot) : Bool :=
  left.grant == right.grant && left.receipt == right.receipt && left.source.data == right.source.data &&
    left.marker.reportCount == right.marker.reportCount && left.marker.outcome == right.marker.outcome &&
    decide (left.retained = right.retained)

private inductive AccountingWork where
  | checking (task : Task Accounting)
  | checked (result : Accounting)

private def AccountingWork.busy : AccountingWork → BaseIO Bool
  | .checking task => return !(← IO.hasFinished task)
  | .checked _ => pure false

private abbrev AccountingEntry := AccountingSnapshot × AccountingWork

-- Keep reconciliation separate from replay of the two historical handles
-- in a browser comparison. Each slot owns at most one task. An unfinished
-- task stays in its slot until its result can be read.
private structure AccountingCache where
  latest : AccountingEntry
  historical : List AccountingEntry := []

private structure RemoteService where
  targets : Array Jobset
  remote : RemoteConfig
  durable : DurableService
  evaluator : DurableEvaluator.Resolver ByteArray
  stores : Stores
  scheduled : Option NamedQueue.Gateway
  direct : Option (Runtime × String)
  observations : Std.Mutex (Std.HashMap Scope RunObservation)
  recovery : Recovery
  accounting : Std.Mutex (Std.HashMap Scope AccountingCache)
  shardDatabase : Option (System.FilePath × System.FilePath)
  namedPublication : Option NamedPublication.Observer := none

private def RemoteService.note (service : RemoteService) (run : DurableReceipt)
    (update : RunObservation → RunObservation) : BaseIO Unit := service.observations.atomically do
  let records ← get
  let current := records[run.scope]?
  if current.any (fun previous => previous.attempt.invocation > run.attempt.invocation) then return
  let observed := (current.filter fun previous => previous.attempt == run.attempt).getD { attempt := run.attempt }
  set (records.insert run.scope (update observed))

private def RemoteService.noteBuild (service : RemoteService) (run : DurableReceipt) (key : Key)
    (update : BuildObservation → BuildObservation) : BaseIO Unit :=
  service.note run fun observed =>
    let key := buildKey key
    let value := update (observed.builds[key]?.getD {})
    { observed with builds := observed.builds.insert key value }

private def RemoteService.withBuildActivity (service : RemoteService) (run : DurableReceipt) (key : Key)
    (action : IO α) : IO α := do
  service.noteBuild run key ({ · with active := true, result := none })
  try action
  finally
    service.noteBuild run key ({ · with active := false })

private def RemoteService.observeBuild (service : RemoteService) (run : DurableReceipt) (key : Key)
    (action : IO (Option (Except String Realized))) : IO Unit :=
  service.withBuildActivity run key do
    if let some result ← action then service.noteBuild run key ({ · with result := some result })

private def RemoteService.unconfirmedPublication (service : RemoteService) (run : DurableReceipt)
    (key : Key) (message : String) : IO α := do
  service.noteBuild run key ({ · with result := some (.error message) })
  throw (IO.userError message)

private def RemoteService.dispatcher (service : RemoteService) : IO (Runtime × String) := do
  let some direct := service.direct | throw (IO.userError "scheduled gateways cannot dispatch builds")
  return direct

private def RemoteService.buildUnreserved (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) : IO Unit := do
  let (runtime, _) ← service.dispatcher
  let evidence ← WorkEvidence.decode intent
  let input : Invocation := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
  let admission : Admission := ⟨input, ⟨intent.origin.name, intent.origin.selection⟩,
    ⟨evidence.derivationPath, evidence.outputs⟩⟩
  if let some publication := service.stores.publication then
    let some work ← publication.acquire key admission | do
      if let some message ← publication.resume key admission then
        service.unconfirmedPublication run key message
      return ()
    return ← service.observeBuild run key do
      match ← runtime.observeBundleFrom evidence.originStore admission with
      | .ok realized =>
        if let some message ← publication.complete key admission realized then
          service.unconfirmedPublication run key message
        return some (.ok realized.result)
      | .error failure =>
        if let .failed _ := failure then
          unless ← publication.fail key work do return none
        return some (.error failure.message)
  let store := service.stores.completion
  store.reserve key
  let some assignment ← store.assign key none | return ()
  service.observeBuild run key do
    let realized := (← runtime.observeBundleFrom evidence.originStore admission).map ObservedRealization.result
    let outcome : Option Hydra.Completion.Outcome := match realized with
      | .ok _ => some .succeeded
      | .error (.failed _) => some .failed
      | .error (.unconfirmed _) => none
    if let some decision := outcome then
      let result ← store.resolve key assignment decision
      unless result == .committed || result == .alreadyCommitted do return none
    return some (realized.mapError JobsetDispatch.Failure.message)

private def sharedWork (store : String) (intent : SelectedIntent)
    (evidence : WorkEvidence) : PublicationDispatch.Description :=
  let output := intent.origin.selection
  ⟨evidence.derivationPath, evidence.originStore.getD store, intent.ordinal,
    intent.origin.name, output, (evidence.outputs.find? (·.1 == output)).bind Prod.snd⟩

/-- Recheck the retained parent and requested output before acquiring or
recovering a direct shared grant. A work descriptor alone omits the parent. -/
def selectedForShared (run : DurableReceipt) (intent : SelectedIntent) (e : WorkEvidence) : Bool :=
  decide (intent.origin.attempt = run.attempt) &&
    (run.selectedOutputs intent.origin.name (e.outputs.map Prod.fst)).contains intent.origin.selection

private def RemoteService.buildShared (service : RemoteService) (pool : SharedResult.Pool)
    (run : DurableReceipt) (intent : SelectedIntent) (key : Key) : IO Bool := do
  let (runtime, store) ← service.dispatcher
  let evidence ← WorkEvidence.decode intent
  unless selectedForShared run intent evidence do return false
  if ← IO.checkCanceled then return false
  let work := sharedWork store intent evidence
  let lease ← match ← pool.acquire key work.encode with
    | .full => throw (IO.userError "All shared realization slots are held")
    | .alreadyAccounted =>
      if let .pending ← pool.read key then return false
      unless ← SharedResult.recover pool key work do
        throw (IO.userError "The shared realization has no confirmed exact terminal receipt")
      return true
    | .acquired lease => pure lease
  service.withBuildActivity run key do
    let input : Invocation := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
    let admission : Admission := ⟨input, ⟨intent.origin.name, intent.origin.selection⟩,
      ⟨evidence.derivationPath, evidence.outputs⟩⟩
    match ← runtime.observeBundleFrom evidence.originStore admission with
    | .ok realized =>
      unless ← SharedResult.complete lease work.origin intent.ordinal admission realized do
        throw (IO.userError "The exact shared realization decision is unconfirmed")
      return true
    | .error failure =>
      -- The configured dispatcher only reports this before invoking Nix work.
      let finished ← match failure with
        | .failed _ =>
          unless ← lease.complete .failed do
            throw (IO.userError "The exact shared realization decision is unconfirmed")
          pure true
        | .unconfirmed _ => pure false
      service.noteBuild run key ({ · with result := some (.error failure.message) })
      return finished

-- A claimed launch alone must not put the evaluator attempt in the recovery
-- cache. Revisit the retained preparation without issuing another launch.
private def RemoteService.buildReservedPublication (service : RemoteService) (publication : ReservedPublication)
    (run : DurableReceipt) (intent : SelectedIntent) (key : Key) : IO Bool := do
  let (runtime, store) ← service.dispatcher
  let evidence ← WorkEvidence.decode intent
  unless selectedForShared run intent evidence do return false
  let input : Invocation := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
  let admission : Admission := ⟨input, ⟨intent.origin.name, intent.origin.selection⟩,
    ⟨evidence.derivationPath, evidence.outputs⟩⟩
  let origin := evidence.originStore.getD store
  let expected := Publication.describe origin intent.ordinal admission
  let descriptor := expected.encode
  if ← IO.checkCanceled then return false
  let lease ← match ← publication.pool.acquire key descriptor with
    | .full => throw (IO.userError "All shared realization slots are held")
    | .alreadyAccounted =>
      return ← publication.destination.recover publication.pool key expected
    | .acquired lease => pure lease
  service.withBuildActivity run key do
    match ← runtime.observeBundleFrom evidence.originStore admission with
    | .error failure =>
      let confirmed ← match failure with
        | .failed _ =>
          unless ← lease.complete .failed do return false
          pure true
        | .unconfirmed _ => pure false
      service.noteBuild run key ({ · with result := some (.error failure.message) })
      return confirmed
    | .ok realized =>
      match ← (publication.destination.propose lease origin intent.ordinal admission realized).toBaseIO with
      | .error cause => service.unconfirmedPublication run key cause.toString
      | .ok none => service.unconfirmedPublication run key "The receiving closure's current retention could not be confirmed"
      | .ok (some decision) =>
        unless ← lease.complete decision do return false
        service.noteBuild run key ({ · with result := some (.ok realized.result) })
        return true

/-- One controller step. Leave unknown work, a missing grant and a hold
awaiting retirement eligible for the next recovery pass. -/
def RemoteConfig.advanceWorker (remote : RemoteConfig) (worker : NativeWorker.Pool)
    (key : Key) (job : Iets.Job) (output : String) : IO Unit := do
  let advance := if remote.plannedRealization then worker.advanceGranted else worker.advance
  unless ← advance key job output do
    throw (IO.userError "Native worker completion or retirement remains unconfirmed")

/-- In planned mode a completed step requires the consumer of an existing
grant to confirm a terminal decision and no remaining hold for that grant. -/
theorem RemoteConfig.planned_step {remote : RemoteConfig} (planned : remote.plannedRealization = true)
    (worker : NativeWorker.Pool) (key : Key) (job : Iets.Job) (output : String)
    (s t : ST.Internal.Void IO.RealWorld) :
    remote.advanceWorker worker key job output s = .ok () t ↔
      worker.advanceGranted key job output s = .ok true t := by
  simp only [advanceWorker, planned, ite_true]
  constructor
  · intro done
    obtain ⟨b, _, called, finish⟩ := Hydra.EST.bind_ok.mp done
    cases b <;> cases finish
    exact called
  · intro called
    exact Hydra.EST.bind_ok.mpr ⟨_, _, called, rfl⟩

private def RemoteService.build (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) : IO Bool := do
  if service.stores.worker.isSome then
    let some driver := service.stores.driver
      | throw (IO.userError "native realization requires the reconciliation controller")
    let evidence ← WorkEvidence.decode intent
    if ← IO.checkCanceled then return false
    service.observeBuild run key do
      driver.advance key ⟨evidence.derivationPath, evidence.outputs⟩ intent.origin.selection
      return none
    return true
  if let some publication := service.stores.reservedPublication then
    return ← service.buildReservedPublication publication run intent key
  match service.stores.shared with
  | none =>
    service.buildUnreserved run intent key
    return true
  | some pool => service.buildShared pool run intent key

/-- A detached native reader cannot fall through to local execution,
even if a caller attempts to dispatch registered work through it. -/
theorem RemoteService.detached_build (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) (native : service.stores.worker.isSome)
    (detached : service.stores.driver = none) :
    service.build run intent key =
      throw (IO.userError "native realization requires the reconciliation controller") := by
  simp [build, native, detached]
  rfl

private def RemoteService.recordAccounting (service : RemoteService) (run : DurableReceipt)
    (source : ByteArray) (marker : Terminal EvaluationOutcome) (retained : Array (SelectedIntent × Key)) : BaseIO Unit :=
  service.accounting.atomically do
    let recorded ← get
    let cache : Option AccountingCache := recorded[run.scope]?
    if let some (snapshot, work) := cache.map (·.latest) then
      if snapshot.receipt.attempt.invocation > run.attempt.invocation then return
      if ← work.busy then return
    let ordered := retained.qsort (fun left right => left.2.request < right.2.request)
    let snapshot := ⟨none, run, source, marker, ordered⟩
    set (recorded.insert run.scope ⟨(snapshot, .checked .accounted), cache.elim [] AccountingCache.historical⟩)

private def awaitBuilds (tasks : Array (Task (Except IO.Error Bool))) (evaluation : Except IO.Error Unit) : IO Bool := do
  let mut failure := evaluation
  let mut complete := true
  for task in tasks do
    match ← IO.wait task with
    | .ok settled => complete := complete && settled
    | .error cause => failure := .error cause
  IO.ofExcept failure
  return complete

/-- A worker may have claimed a launch without yet supplying its result.
Revisit only the same native grant while discovery is open. After the
consumer returns, the ordinary recovery sweep owns further retries. -/
private def RemoteService.advanceWhileOpen (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) (consuming : Std.Mutex Bool) : IO Bool := do
  if service.stores.worker.isNone then return ← service.build run intent key
  repeat
    if ← IO.checkCanceled then return false
    match ← (service.build run intent key).toBaseIO with
    | .ok result => return result
    | .error cause =>
      unless ← consuming.atomically get do throw cause
      service.noteBuild run key ({ · with result := some (.error cause.toString) })
      IO.sleep 2000
      unless ← consuming.atomically get do throw cause

private def RemoteService.coordinateSingle (service : RemoteService) (run : DurableReceipt) : IO Bool := do
  let session ← service.evaluator.open run
  let tasks ← IO.mkRef (#[] : Array (Task (Except IO.Error Bool)))
  let confirmed ← IO.mkRef (#[] : Array (SelectedIntent × Key))
  let consuming ← Std.Mutex.new true
  let consumed ← (do
    let consumed ← session.coordinate service.stores.intents 32 { maxIdlePolls := 1200, wait := IO.sleep 250 }
      fun intent key => do
        confirmed.modify (·.push (intent, key))
        let task ← IO.asTask (prio := .dedicated) (service.advanceWhileOpen run intent key consuming)
        tasks.modify (·.push task)
    match consumed with
    | .ok marker => service.recordAccounting run session.source marker (← confirmed.get)
    | .error (.materialization (.conflictingReport ordinal name)) =>
      let message := reportConflictMessage ordinal name
      service.note run fun observed => { observed with reportConflict := some message }
      throw (IO.userError message)
    | .error (.polling cause) => throw (IO.userError s!"Cannot recover the original evaluator journal: {repr cause}")
    | .error _ => throw (IO.userError "The retained report prefix could not be consumed completely")).toBaseIO
  consuming.atomically (set false)
  awaitBuilds (← tasks.get) consumed

private def RemoteService.coordinate (service : RemoteService) (run : DurableReceipt) : IO Bool := do
  if run.binding.producer.shards.isNone then return ← service.coordinateSingle run
  let some (sqlite, database) := service.shardDatabase
    | throw (IO.userError "No SQLite authority is configured for the retained shard plan")
  let policy := service.remote.shards.find? fun policy => (policy.project, policy.jobset) == run.scope
  let tasks ← Std.Mutex.new (#[] : Array (Task (Except IO.Error Bool)))
  let consumed ← (Sharded.coordinate sqlite database service.stores.intents run service.stores.evaluation
    service.remote.shardReplayReports (policy.map (·.plan)) (reconstructionBytes := service.remote.reconstructionBytes)
    (replacements := (policy.bind (·.replacements)).getD #[])
    fun intent key => do
      let task ← IO.asTask (prio := .dedicated) (service.build run intent key)
      tasks.atomically (modify (·.push task))).toBaseIO
  awaitBuilds (← tasks.atomically get) consumed

private def RemoteService.reconcile (service : RemoteService) (run : DurableReceipt)
    (automatic : Bool := false) : BaseIO Bool := do
  if service.scheduled.isSome then return true
  unless (run.binding.producer.shards.isSome && run.binding.producer.operation.isSome) ||
      service.evaluator.available run do
    return true
  service.recovery.schedule run (fun retained => do
    service.note retained fun observed => { observed with message := none }
    match ← (service.coordinate retained).toBaseIO with
    | .ok complete => return complete
    | .error cause =>
      service.note retained fun observed => { observed with message := some cause.toString }
      return false) (automatic := automatic)

private def listRegistrations (durable : DurableService) (targets : Array Jobset) : IO (Array Summary) :=
  targets.mapM fun jobset => do
    let latest ← durable.latest (jobset.project, jobset.name)
    -- Listing registrations must not start detail reads against evaluators or workers.
    return ⟨jobset.project, jobset.name, jobset.enabled, latest.map fun r =>
      .registered r.attempt.invocation.toNat r.binding.producer.historyEpoch⟩

private def RemoteService.list (service : RemoteService) : IO (Array Summary) :=
  listRegistrations service.durable service.targets

abbrev EvaluationRead := Except IO.Error
  (DurableEvaluator.Session ByteArray × Except Remote.Error DurableEvaluation)

/-- A scheduled read is a pull, never a start request. Resolve only after
grant recovery and report citation checks have both succeeded. -/
def RemoteEvaluator.inspect (routes : Array RemoteEvaluator)
    (assignment : DurableReceipt → IO (Option (NamedQueue.EvaluationGrant × Array (SelectedIntent × Key))))
    (run : DurableReceipt) (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    IO (Option (NamedQueue.EvaluationGrant × Array (SelectedIntent × Key) × EvaluationRead)) := do
  let some (grant, rows) ← assignment run | return none
  let resolver := DurableEvaluator.Resolver.combine <| routes.map fun (route : RemoteEvaluator) =>
    IetsDurableEvaluator.observer route.authority route.endpoint grant.authority
      (fun job _ => WorkEvidence.encode job.drvPath job.outputs) reconstructionBytes
  let result ← (do
    let session ← resolver.open run
    return (session, ← session.observe)).toBaseIO
  return some (grant, rows, result)

private def classifyEvaluation (result : EvaluationRead) :
    EvaluationStatus × Option (Terminal EvaluationOutcome × DurableEvaluator.Session ByteArray) :=
  match result with
  | .ok (session, .ok (.sealed terminal)) =>
    let status : EvaluationStatus := match terminal.outcome with
      | .succeeded => ⟨.succeeded, none⟩
      | .refused message | .failed message => ⟨.failed, some message⟩
    (status, some (terminal, session))
  | .ok (_, .ok .registered) => (⟨.pending, some "Registered with no observed evaluator binding"⟩, none)
  | .ok (_, .ok .boundOpen) => (⟨.pending, some "The evaluator journal remains open"⟩, none)
  | .ok (_, .error cause) => (⟨.pending, some s!"Cannot validate evaluator journal: {repr cause}"⟩, none)
  | .error cause => (⟨.pending, some s!"Cannot read evaluator journal: {cause}"⟩, none)

private def RemoteService.evaluation (service : RemoteService) (run : DurableReceipt) :
    IO (EvaluationStatus × Option (Terminal EvaluationOutcome × DurableEvaluator.Session ByteArray)) := do
  if run.binding.producer.shards.isSome then
    let some (sqlite, database) := service.shardDatabase
      | return (⟨.pending, some "The retained shard registry is unavailable"⟩, none)
    match ← (Sharded.evaluation sqlite database service.stores.intents run).toBaseIO with
    | .ok observation => return (observation, none)
    | .error cause => return (⟨.pending, some s!"Cannot observe the retained shard parent: {cause}"⟩, none)
  return classifyEvaluation (← (do
    let session ← service.evaluator.open run
    return (session, ← session.observe)).toBaseIO)

private def checkReportAccounting (session : DurableEvaluator.Session ByteArray)
    (marker : Terminal EvaluationOutcome) (retained : Array (SelectedIntent × Key)) : IO Accounting := do
  -- Replay the same acceptance and selection policy against a read-only snapshot of the registry.
  let registry : IntentRegistry := {
    observe := pure retained
    ensure := fun intent => do
      let some (previous, key) := retained.find? (fun entry => decide (entry.1.origin = intent.origin))
        | throw (IO.userError "A selected report is awaiting its durable realization registration")
      if previous.ordinal == intent.ordinal && previous.evidence.data == intent.evidence.data then
        return .registered key
      return .conflict }
  session.account registry 32 marker retained.size

private def readAccounting (accounts : Std.Mutex (Std.HashMap Scope AccountingCache))
    (recovery : Recovery) (receipt : DurableReceipt)
    (grant : Option NamedQueue.EvaluationGrant)
    (session : DurableEvaluator.Session ByteArray) (marker : Terminal EvaluationOutcome)
    (retained : Array (SelectedIntent × Key)) : BaseIO Accounting := accounts.atomically do
  let recorded ← get
  let expected : AccountingSnapshot := ⟨grant, receipt, session.source, marker, retained⟩
  let cache : Option AccountingCache := recorded[receipt.scope]?
  -- Invocation order selects a slot only. Reuse still requires the exact
  -- receipt, evaluator grant, journal binding, seal and retained work.
  let newer := cache.filter fun c => c.latest.1.receipt.attempt.invocation > receipt.attempt.invocation
  let history := cache.elim [] AccountingCache.historical
  let same := fun (entry : AccountingEntry) => entry.1.receipt.attempt == receipt.attempt
  let checking : Accounting := .pending (some "Checking the retained evaluator reports")
  let current := if newer.isSome then history.find? same else cache.map AccountingCache.latest
  -- Keep the other half of a comparison. On a miss prefer evicting the
  -- least recently used finished entry and leave live checks running.
  let mut keep := history.filter (!same ·)
  if newer.isSome then
    if let [recent, older] := keep then
      if ← older.2.busy then
        if ← recent.2.busy then return checking
        keep := [older]
      else keep := [recent]
  let save := fun (work : AccountingWork) => recorded.insert receipt.scope <|
    match newer with
    | some c => { c with historical := (expected, work) :: keep }
    | none => ⟨(expected, work), history⟩
  let mut pending := checking
  if let some (snapshot, work) := current then
    let result ← match work with
      | .checked result => pure result
      | .checking task =>
        if !(← IO.hasFinished task) then return checking
        IO.wait task
    if snapshot.agrees expected then
      match result with
      | .pending _ true => pending := result
      | _ =>
        set (save (.checked result))
        return result
  -- Recovery only records the latest attempt. An older run must be able
  -- to check its own read-only snapshot even during a recovery sweep.
  if newer.isNone then
    if ← recovery.isActive receipt.attempt then return pending
  let task ← BaseIO.asTask (prio := .dedicated) do
    let checked ← (checkReportAccounting session marker retained).toBaseIO
    match checked with
    | .ok result => return result
    | .error cause => return .pending (some s!"Cannot account for the evaluator reports: {cause}") true
  set (save (.checking task))
  return pending

/-- Only a successful decision with a matching direct result supplies a
historical path and worker label. No path is inferred from the report. -/
def Realized.confirm (outputs : Array (String × Option String)) (name : String)
    (status : Status) (candidate : Option Realized) : Option Realized :=
  candidate.filter fun r => status == .succeeded && OutputPath.agrees outputs name r.path

/-- Exact conditions under which a direct result remains visible in history. -/
theorem Realized.confirm_iff (outputs name status candidate) (r : Realized) :
    Realized.confirm outputs name status candidate = some r ↔
      candidate = some r ∧ status = .succeeded ∧ OutputPath.agrees outputs name r.path = true := by
  simp [Realized.confirm, Option.filter_eq_some_iff]

/-- Select the source of an output at the same time as its historical read.
An unavailable shared receipt is distinct from an ordinary local read. -/
inductive DirectResult where
  /-- Use the process-local observation for this work. -/
  | ordinary
  /-- Use only the shared result of the winning assignment. -/
  | shared (winner : Option Realized)
  /-- The native worker supplies a result and an optional publication observation. -/
  | native (observed : Option Realized) (publication : Option (Hydra.Jobset.Publication × Option String))
  /-- Check the retained publication against the report and any cached path. -/
  | retained (publication : Option (Hydra.Jobset.Publication × Option String))

/-- Construct the caller's build from the selected authority. A configured
publication supplies its own path independently of historical success. -/
def directBuild (selection : Selection) (job : Iets.Job) (history : Hydra.Completion.Observation)
    (active : Bool) (cached : Option (Except String Realized)) (source : DirectResult) : Build :=
  let status := directStatus history active
  let previous := cached.bind Except.toOption
  let message := cached.bind fun value => match value with | .error cause => some cause | .ok _ => none
  let build : Build := { selection, status, derivationPath := job.drvPath, message }
  let showResult := fun candidate =>
    let result := Realized.confirm job.outputs selection.output status candidate
    { build with outputPath := result.map (·.path), worker := result.bind (·.worker) }
  match source with
  | .ordinary => showResult previous
  | .shared winner => showResult winner
  | .native observed publication =>
    { build with
      outputPath := if publication.isSome then publication.bind Prod.snd else observed.map (·.path)
      worker := observed.bind (·.worker)
      publication := publication.map Prod.fst }
  | .retained publication =>
    let checked := publication.map
      (OutputPath.checkRetained job.outputs selection.output (previous.map (·.path)))
    { build with
      outputPath := checked.bind Prod.snd
      worker := previous.bind (·.worker)
      publication := checked.map Prod.fst }

/-- The path and label come from one successful result. Shared history
requires the winner even if this process has another matching result.
Ordinary history uses only the local observation for this work. -/
theorem directBuild_result_iff (selection job history active cached winner) (r : Realized) :
    let shows := fun source =>
      let b := directBuild selection job history active cached source
      b.outputPath = some r.path ∧ b.worker = r.worker
    let paired := fun source =>
      let b := directBuild selection job history active cached source
      b.outputPath = none → b.worker = none
    let valid := history = .terminal .succeeded ∧ OutputPath.agrees job.outputs selection.output r.path = true
    (shows (.shared winner) ↔ winner = some r ∧ valid) ∧
      (shows .ordinary ↔ cached = some (.ok r) ∧ valid) ∧
      paired (.shared winner) ∧ paired .ordinary := by
  have status : directStatus history active = .succeeded ↔ history = .terminal .succeeded := by
    rcases history with _ | _ | (_ | _ | _) <;> cases active <;> simp [directStatus]
  have pair (v : Option Realized) :
      (v.map (·.path) = some r.path ∧ v.bind (·.worker) = r.worker) ↔ v = some r := by
    rcases v with _ | ⟨p,w⟩ <;> cases r <;> simp
  have absent (v : Option Realized) :
      v.map (·.path) = none → v.bind (·.worker) = none := by
    cases v <;> simp
  refine ⟨?_, ?_, absent _, absent _⟩
  · simp only [directBuild, pair, Realized.confirm_iff, status]
  simp only [directBuild, pair, Realized.confirm_iff, status]
  rcases cached with _ | (_ | _) <;> simp [Except.toOption]

private def RemoteService.readUnreserved (service : RemoteService) (observed : Option RunObservation)
    (intent : SelectedIntent) (key : Key) : IO Build := do
  let evidence ← WorkEvidence.decode intent
  let localWork := observed.bind (fun run => run.builds[buildKey key]?)
  let job : Iets.Job := ⟨evidence.derivationPath, evidence.outputs⟩
  let selection : Selection := ⟨intent.origin.name, intent.origin.selection⟩
  let (history, source) ←
    if let some worker := service.stores.worker then do
      let (history, result, publication) ← worker.observePublication key job selection.output
      pure (history, DirectResult.native result publication)
    else if let some shared := service.stores.shared then do
      let (_, store) ← service.dispatcher
      let (history, winner) ← SharedResult.observe shared key (sharedWork store intent evidence)
      pure (history, .shared winner)
    else do
      match service.stores.publication with
      | some gateway =>
        let (history, publication) ← gateway.read key
        pure (history, .retained publication)
      | none => pure (← service.stores.completion.read key, .ordinary)
  return directBuild selection job history (localWork.any (·.active)) (localWork.bind (·.result)) source

/-- In the shared branch the gateway passes exactly the winner returned by
the authoritative read to the display function, even if no result survived. -/
private theorem RemoteService.readUnreserved_shared
    {service : RemoteService} {intent : SelectedIntent} {key : Key}
    {s u v t : ST.Internal.Void IO.RealWorld} {pool runtime store evidence history winner}
    (direct : service.stores.worker = none) (shared : service.stores.shared = some pool)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (origin : service.dispatcher u = .ok (runtime, store) v)
    (read : SharedResult.observe pool key (sharedWork store intent evidence) v = .ok (history, winner) t)
    (observed : Option RunObservation) :
    let work := observed.bind (fun run => run.builds[buildKey key]?)
    service.readUnreserved observed intent key s =
      .ok (directBuild ⟨intent.origin.name, intent.origin.selection⟩
        ⟨evidence.derivationPath, evidence.outputs⟩ history (work.any (·.active))
        (work.bind (·.result)) (.shared winner)) t := by
  dsimp only [readUnreserved]
  refine Hydra.EST.bind_ok.mpr ⟨_, _, decoded, ?_⟩
  simp only [direct, shared]
  refine Hydra.EST.bind_ok.mpr ⟨_, _, origin, ?_⟩
  exact Hydra.EST.bind_ok.mpr ⟨_, _, read, rfl⟩

/-- Without an external result source the completion read contributes
only status. The local observation is selected by the same work key. -/
private theorem RemoteService.readUnreserved_ordinary
    {service : RemoteService} {intent : SelectedIntent} {key : Key}
    {s u t : ST.Internal.Void IO.RealWorld} {evidence history}
    (direct : service.stores.worker = none) (ordinary : service.stores.shared = none)
    (noPublication : service.stores.publication = none)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (read : service.stores.completion.read key u = .ok history t)
    (observed : Option RunObservation) :
    let work := observed.bind (fun run => run.builds[buildKey key]?)
    service.readUnreserved observed intent key s =
      .ok (directBuild ⟨intent.origin.name, intent.origin.selection⟩
        ⟨evidence.derivationPath, evidence.outputs⟩ history (work.any (·.active))
        (work.bind (·.result)) .ordinary) t := by
  dsimp only [readUnreserved]
  refine Hydra.EST.bind_ok.mpr ⟨_, _, decoded, ?_⟩
  simp only [direct, ordinary, noPublication]
  exact Hydra.EST.bind_ok.mpr ⟨_, _, read, rfl⟩

private def scheduledBuild (scheduled : NamedQueue.Gateway) (observer : Option NamedPublication.Observer)
    (started : Nat) (intent : SelectedIntent) (key : Key)
    (context : Option (DurableReceipt × NamedQueue.EvaluationGrant)) : IO NamedPublication.Pending := do
  let (entry, message) ← scheduled.progress key
  let evidence ← WorkEvidence.decode intent
  let selection : Selection := ⟨intent.origin.name, intent.origin.selection⟩
  match entry with
  | .terminal winner .succeeded =>
    let query : NamedResult.Query := ⟨key, winner, selection, evidence.derivationPath, evidence.outputs⟩
    let some result ← scheduled.results started query | return ⟨fun _ => pure (query.build none), none⟩
    let publication := do
      let observe ← observer
      let (receipt, grant) ← context
      return observe.read receipt grant intent query result
    let some (scope, route) := scheduled.activityRoute result.handle.dispatch.claimant
      | return ⟨fun _ => pure (query.build (some result)), publication⟩
    return { observe := publication, finish := fun deadline => do
      let untilMs := min deadline ((← IO.monoMsNow) + route.timeoutMs)
      return query.build (some (← result.withActivities scope route untilMs)) }
  | .terminal _ outcome =>
    return { finish := fun _ => pure (Build.scheduled selection
      (directStatus (.terminal outcome) false) evidence.derivationPath evidence.outputs none) }
  | .unknown | .pending _ =>
    -- An assignment describes the scheduler's decision, independently of
    -- physical execution. Prefer any more specific provider observation.
    let diagnostic := message.getD (if entry == .unknown then
        "No scheduler entry was observed for this realization."
      else if entry.assignment.isNone then
        "The scheduler reports a pending realization without an assignment."
      else "The scheduler reports an assignment. Execution is unconfirmed.")
    return { finish := fun _ => pure (Build.scheduled selection .pending evidence.derivationPath
      evidence.outputs (some diagnostic)) }

private def RemoteService.readBuild (service : RemoteService) (observed : Option RunObservation) (started : Nat)
    (intent : SelectedIntent) (key : Key) (context : Option (DurableReceipt × NamedQueue.EvaluationGrant)) :
    IO NamedPublication.Pending := do
  if let some scheduled := service.scheduled then
    return ← scheduledBuild scheduled service.namedPublication started intent key context
  let build ← service.readUnreserved observed intent key
  return { finish := fun _ => pure build }

private def readNative (worker : NativeWorker.Observer) (observed : Option RunObservation)
    (row : SelectedIntent × Key) : IO NativeFamily.Row := do
  let (intent, key) := row
  let evidence ← WorkEvidence.decode intent
  let localWork := observed.bind (fun run => run.builds[buildKey key]?)
  let job : Iets.Job := ⟨evidence.derivationPath, evidence.outputs⟩
  let selection : Selection := ⟨intent.origin.name, intent.origin.selection⟩
  let ((history, result, publication), member) ← worker.inspect key job selection.output
  let build := directBuild selection job history (localWork.any (·.active))
    (localWork.bind (·.result)) (.native result publication)
  return ⟨intent, key, build, member⟩

private def RemoteService.readRun (service : RemoteService) (receipt : DurableReceipt) :
    IO (DurableService.Displayed receipt) := do
  let observed ← service.observations.atomically do
    return ((← get)[receipt.scope]?).filter (·.attempt == receipt.attempt)
  let (grant, scheduledRows, evaluation, marker) ← match service.scheduled with
    | none => do pure (none, #[], ← service.evaluation receipt)
    | some scheduled => do
      let routes := service.remote.evaluator.toList.toArray ++ service.remote.retainedEvaluators
      match ← RemoteEvaluator.inspect routes scheduled.evaluation receipt service.remote.reconstructionBytes with
      | none => pure (none, #[], ⟨.pending, some "Awaiting an evaluator grant"⟩, none)
      | some (winner, rows, result) => pure (some winner, rows, classifyEvaluation result)
  let sharded := receipt.binding.producer.shards.isSome
  let evaluation := if sharded && evaluation.status == .pending then
    { evaluation with message := (observed.bind (·.message)).or evaluation.message }
  else evaluation
  let selected ← match service.scheduled with
    | some _ => pure scheduledRows
    | none => pure ((← service.stores.intents.observe).filter (·.1.origin.attempt == receipt.attempt))
  let started ← IO.monoMsNow
  let pending ← match service.stores.reservedPublication with
    | none => match service.scheduled, service.stores.worker with
      | none, some worker => do
        let rows ← selected.mapM (readNative worker observed)
        let withheld ← NativeFamily.unavailable worker.destination receipt.binding.selections rows
        pure (rows.map fun row => { finish := fun _ => pure (NativeFamily.display withheld row.build) })
      | _, _ => selected.mapM fun (intent, key) =>
        service.readBuild observed started intent key (grant.map (receipt, ·))
    | some reserved => do
      let (_, store) ← service.dispatcher
      let requests ← selected.mapM fun (intent, key) => do
        let evidence ← WorkEvidence.decode intent
        let localWork := observed.bind (fun run => run.builds[buildKey key]?)
        return ({
          key, work := sharedWork store intent evidence, outputs := evidence.outputs
          active := localWork.any (·.active), cached := localWork.bind (·.result) } : Publication.Request)
      let builds ← reserved.destination.readSelected reserved.pool receipt.binding.selections requests
      pure (builds.map fun build => { finish := fun _ => pure build })
  let accounting ← if sharded then
      pure (if evaluation.status == .succeeded || evaluation.status == .failed then .accounted
        else .pending evaluation.message)
    else match marker, observed.bind (·.reportConflict) with
      | some _, some message => pure (.rejected message)
      | some (terminal, session), none =>
        readAccounting service.accounting service.recovery receipt grant session terminal selected
      | none, message => pure (.pending message)
  -- All primary observations precede the separate page budget for diagnostics.
  let deadline := (← IO.monoMsNow) + 1000
  let builds ← pending.mapM fun row => row.finish deadline
  let builds ← match service.scheduled with
    | none => pure builds
    | some _ => match service.namedPublication with
      | none => pure builds
      | some observer => NamedPublication.enrich observer.deadlineMs pending builds
  return displayRun receipt evaluation builds accounting (observed.bind (·.message))

-- A retained run link allows an explicit detail read without probing
-- every worker or evaluator to serve the overview.
private def RemoteService.steps (service : RemoteService) : IO (Array StepSummary) := do
  return (← service.list).map Summary.registrationSteps

private def RemoteService.read (service : RemoteService) : String → String → IO (Option Detail) :=
  -- Only the historical run route requests a receiver observation.
  service.durable.readDetail service.targets { service with namedPublication := none }.readRun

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
  unless routeNames.toList.eraseDups.length == routeNames.size do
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
    | some (_, _, registry) => { stores with triggers := registry }
  let (scheduled, stores, observe) ← match remote.namedQueue with
    | none =>
      let catalog := match shardDatabase, remote.triggerRegistry with
        | some (sqlite, database), none => if remote.independentRegistry.isSome then none
          else some (NamedCatalog.readRegistry sqlite database)
        | _, _ => stores.catalog
      pure (none, { stores with catalog }, none)
    | some queue => do
      let some (sqlite, database) := shardDatabase | throw (IO.userError "no SQLite queue source")
      let (gateway, lineage, identity) ← NamedQueue.openSQLiteWithIdentity
        sqlite database queue stores.triggers WorkEvidence.encode
      -- Attached registrations must be observed through their own listener.
      let catalog := if remote.triggerRegistry.isSome then none else
        some (NamedCatalog.read sqlite database queue lineage identity (readGrants := remote.readGrants))
      pure (some gateway, { stores with catalog }, publication.map fun capability =>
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
  return ⟨jobsets, remote, durable, evaluator, stores, scheduled, runtime,
    ← Std.Mutex.new {}, ← Recovery.create, ← Std.Mutex.new {}, shardDatabase, observe⟩

-- Count the distinct profiles selected by the current configuration for
-- each evaluator authority. Retained read routes alone are not placements.
private def RemoteConfig.evaluationMachines (remote : RemoteConfig)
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

private def RemoteService.operations (service : RemoteService) (evaluators : Array Machine) :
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

/-- The roster is a configuration projection. The optional pool reading
comes from the installed queue callback after the jobset listing. -/
theorem RemoteService.operations_queue {service : RemoteService} {evaluators : Array Machine}
    {s t : ST.Internal.Void IO.RealWorld} {status : Operations}
    (read : service.operations evaluators s = .ok status t) :
    status.realizationRoutes = service.remote.namedQueue.bind (·.realizationRoutes) ∧
      ∃ a b c d e, service.list a = .ok status.jobsets b ∧
        (service.scheduled.elim (pure none) (·.routeChecks)) b = .ok status.realizationChecks c ∧
        (service.scheduled.elim (pure none) (·.routeHolds)) c = .ok status.realizationHolds d ∧
        (service.scheduled.elim (pure none) (·.resources)) d = .ok status.resources e ∧
        (service.scheduled.elim (pure none) (·.routeLoads)) e = .ok status.realizationLoads t := by
  unfold operations at read
  cases hw : service.remote.realizationWorker
  case' none =>
    cases hd : service.direct
    case' some pair => obtain ⟨_, _⟩ := pair
    all_goals simp only [hw, hd] at read
    case' some => obtain ⟨_, _, _, read⟩ := EST.bind_ok.mp read
  case' some => simp only [hw] at read
  all_goals
    obtain ⟨⟨_, _⟩, a, _, read⟩ := EST.bind_ok.mp read
    obtain ⟨_, b, listed, read⟩ := EST.bind_ok.mp read
    obtain ⟨_, c, checked, read⟩ := EST.bind_ok.mp read
    obtain ⟨_, d, holds, read⟩ := EST.bind_ok.mp read
    obtain ⟨_, e, resources, read⟩ := EST.bind_ok.mp read
    obtain ⟨_, _, loads, read⟩ := EST.bind_ok.mp read
    cases read
    exact ⟨rfl, a, b, c, d, e, listed, checked, holds, resources, loads⟩

/-- For a consumer using the disclosed configuration, the displayed IDs
are in route order, without duplicates, and exactly index its client map. -/
theorem RemoteService.operations_roster {service : RemoteService} {evaluators : Array Machine}
    {s t : ST.Internal.Void IO.RealWorld} {status : Operations}
    {queue : NamedQueue.Config} {roster : NamedQueue.SchedulerRoster}
    {connect : NamedRealizationConsumer.Route → α} {clients : Std.HashMap UInt64 α}
    (read : service.operations evaluators s = .ok status t)
    (scheduled : service.remote.namedQueue = some queue)
    (disclosed : queue.schedulerRoster = some roster)
    (built : roster.consumer.clients connect = .ok clients) :
    ∃ ids, status.realizationRoutes = some ids ∧
      ids = roster.consumer.realizationWorkers.map (·.claimant) ∧
      ids.toList.Nodup ∧ ∀ k, k ∈ ids ↔ k ∈ clients := by
  obtain ⟨unique, keys⟩ := NamedRealizationConsumer.Config.client_keys built
  refine ⟨_, ?_, rfl, by simpa using unique, fun k => (keys k).symm⟩
  simp [(operations_queue read).1, scheduled, NamedQueue.Config.realizationRoutes, disclosed]

/-- With the opened gateway installed for the same configuration, any
reported holds preserve the provider's ordered response, including zeros.
The list, worker checks and resource reading retain their own IO steps. -/
theorem RemoteService.operations_routeHolds {service : RemoteService} {evaluators : Array Machine}
    {sqlite database : System.FilePath} {queue : NamedQueue.Config} {gateway : NamedQueue.Gateway}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {lineage : Hydra.Completion.LedgerLineage} {identity : String}
    {u v s t : ST.Internal.Void IO.RealWorld} {status : Operations} {rows : Array RouteHold}
    (opened : NamedQueue.openSQLiteWithIdentity sqlite database queue registry encode u =
      .ok (gateway, lineage, identity) v)
    (configured : service.remote.namedQueue = some queue)
    (installed : service.scheduled = some gateway)
    (read : service.operations evaluators s = .ok status t)
    (reported : status.realizationHolds = some rows) :
    queue.checkRoster database = .ok () ∧ queue.readRouteHolds = true ∧
    status.realizationRoutes = some (rows.map (·.claimant)) ∧
    queue.realizationRoutes = some (rows.map (·.claimant)) ∧
    ∃ a b c d e, service.list a = .ok status.jobsets b ∧
      gateway.routeChecks b = .ok status.realizationChecks c ∧
      Hydra.Completion.ResourceReservedSQLite.scopedHeldCounts sqlite queue.ledger lineage identity queue.pool
        DurableQueue.firstRealization DurableQueue.lastRealization (rows.map (·.claimant)) c =
          .ok (rows.map (fun row => (row.claimant, row.held))) d ∧
      gateway.resources d = .ok status.resources e ∧
      gateway.routeLoads e = .ok status.realizationLoads t := by
  obtain ⟨checked, bound⟩ := NamedQueue.openSQLiteWithIdentity_holds opened
  obtain ⟨routes, a, b, c, d, e, listed, checks, holds, resources, loads⟩ := operations_queue read
  rw [configured] at routes
  rw [installed] at checks holds resources loads
  change gateway.routeHolds c = _ at holds
  rw [bound, reported] at holds
  obtain ⟨enabled, ids, counts⟩ := NamedQueue.readRouteHolds_exact holds
  exact ⟨checked, enabled, routes.trans ids, ids, a, b, c, d, e, listed, checks, counts, resources, loads⟩

/-- The installed load rows follow the configured scheduler order. The
sample read and its guard follow the independent capacity observation. -/
theorem RemoteService.operations_routeLoads {service : RemoteService} {evaluators : Array Machine}
    {sqlite database : System.FilePath} {queue : NamedQueue.Config} {gateway : NamedQueue.Gateway}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {lineage : Hydra.Completion.LedgerLineage} {identity : String}
    {u v s t : ST.Internal.Void IO.RealWorld} {status : Operations} {rows : Array RouteLoad}
    (opened : NamedQueue.openSQLiteWithIdentity sqlite database queue registry encode u =
      .ok (gateway, lineage, identity) v)
    (configured : service.remote.namedQueue = some queue)
    (installed : service.scheduled = some gateway)
    (read : service.operations evaluators s = .ok status t)
    (reported : status.realizationLoads = some rows) :
    status.realizationRoutes = some (rows.map (·.claimant)) ∧
    ∃ manifest e, queue.routeLoads = some manifest ∧ manifest.history = lineage.identity ∧
      manifest.scope = identity ∧
      RouteLoad.observe manifest.sources NamedQueue.readMeter
        (NamedQueue.loadGuard sqlite queue lineage identity) RouteLoad.utcMs e = .ok rows t := by
  obtain ⟨_, _, _, bound⟩ := NamedQueue.openSQLiteWithIdentity_observations opened
  obtain ⟨routes, _, _, _, _, e, _, _, _, _, loads⟩ := operations_queue read
  rw [configured] at routes
  rw [installed] at loads
  change gateway.routeLoads e = _ at loads
  rw [bound, reported] at loads
  obtain ⟨ids, manifest, disclosed, history, scope, measured⟩ := NamedQueue.readRouteLoads_exact loads
  exact ⟨routes.trans ids, manifest, e, disclosed, history, scope, measured⟩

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

private def RemoteService.withGateway (service : RemoteService) (poll : IO α → IO α)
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
  let readHolds : IO (Option (Array RouteHold)) := do
    let some (claimant, read) := holdReader | return none
    let counts ← read.toBaseIO
    return counts.toOption.bind (NamedQueue.checkedHolds #[claimant])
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

private def RemoteConfig.listenerRole (remote : RemoteConfig) : Reconciliation :=
  if remote.headlessReconciliation then .detached else .active remote.advanceWorker none

/-- Both registry adapters use this constructor after checking their
persistent worker policy. A separate listener receives neither a native
advance operation nor an admission controller, even on the first open. -/
theorem RemoteConfig.headless_driver (remote : RemoteConfig)
    (separate : remote.headlessReconciliation = true) (worker journal) :
    openDriver remote.listenerRole remote.reservations worker journal = pure none := by
  simp [listenerRole, separate, openDriver]

private def openDirect (config : Config) (remote : RemoteConfig) : IO RemoteService :=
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
