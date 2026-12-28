module

public import HydraWeb.Jobsets.Remote.Config
import all HydraWeb.Jobsets.Remote.Config
public import HydraWeb.Jobsets.SQLiteMode
public import HydraWeb.Jobsets.PostgresMode
public import HydraWeb.Jobsets.NativeAdmission
public import HydraWeb.Jobsets.PostgresCatalog
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryPostgres.RealizationRegistration
public import HydraRegistrySQLite.RealizationRegistration
public import HydraAdmissionPostgres.GrantProposalJournal
public import HydraAdmissionSQLite.GrantProposalJournal
public import HydraAdmissionSQLite.SharedRealization
public import HydraSqlPostgres.Transaction
public import HydraCompletionPostgres.Store
public import HydraCompletionSQLite.Store

/-! Durable registry, admission, completion, and publication store opening. -/

section
public section

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset
open Hydra.Evaluator.Journal (Attempt Terminal)
open Hydra.Completion (GuardedStore Key)

/-! Durable registry, admission, completion, and publication store opening. -/

abbrev TriggerRegistry := JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray

abbrev IntentRegistry := RealizationHandoff.Registry Attempt (List String) String ByteArray

structure ReservedPublication where
  private mk ::
  destination : Publication.Destination
  pool : SharedRealization.Pool
    (Hydra.Completion.Evidenced.Decision ByteArray) (Hydra.Completion.Observation (Hydra.Completion.Evidenced.Decision ByteArray))

structure NativeDriver where
  private mk ::
  advance : Key → Iets.Job → String → IO Unit
  admission : Option NativeAdmission.Controller

/-- Mutually exclusive realization backend held by `Stores`.
Makes overlapping combinations (e.g. `shared` alongside `worker` or `publication`) unrepresentable. -/
inductive RealizationBackend where
  /-- Process-local guarded completion only. -/
  | ordinary
  /-- Shared realization pool retaining observed results without publication. -/
  | shared (pool : SharedResult.Pool)
  /-- Guarded completion with retained publication gateway. -/
  | retained (gateway : Publication.Gateway)
  /-- Shared realization pool with retained publication destination. -/
  | reservedRetained (publication : ReservedPublication)
  /-- Dedicated native worker observer and optional reconciliation driver. -/
  | native (observer : NativeWorker.Observer) (driver : Option NativeDriver)

structure Stores where
  private mk ::
  triggers : TriggerRegistry
  intents : IntentRegistry
  completion : GuardedStore
  realization : RealizationBackend
  evaluation : Option EvaluationAdmission.Pool
  catalog : Option (Array Jobset → String → CatalogQuery → IO CatalogResult) := none
  notifications : Option (BuildNotifications.PostgresAccess × EvaluationAdmission.PostgresPolicy) := none

/-- Projection: shared realization pool, if active. -/
@[expose] public def Stores.shared (stores : Stores) : Option SharedResult.Pool :=
  match stores.realization with | .shared pool => some pool | _ => none

/-- Projection: retained publication gateway, if active. -/
@[expose] public def Stores.publication (stores : Stores) : Option Publication.Gateway :=
  match stores.realization with | .retained gateway => some gateway | _ => none

/-- Projection: reserved retained publication backend, if active. -/
@[expose] public def Stores.reservedPublication (stores : Stores) : Option ReservedPublication :=
  match stores.realization with | .reservedRetained pub => some pub | _ => none

/-- Projection: native worker observer, if active. -/
@[expose] public def Stores.worker (stores : Stores) : Option NativeWorker.Observer :=
  match stores.realization with | .native obs _ => some obs | _ => none

/-- Projection: native worker reconciliation driver, if active. -/
@[expose] public def Stores.driver (stores : Stores) : Option NativeDriver :=
  match stores.realization with | .native _ driver => driver | _ => none

def Stores.withTriggers (stores : Stores) (triggers : TriggerRegistry) : Stores :=
  { stores with triggers }

def Stores.withCatalog (stores : Stores)
    (catalog : Option (Array Jobset → String → CatalogQuery → IO CatalogResult)) : Stores :=
  { stores with catalog }

/-- Open the proposal journal only for the planned controller. A detached
listener still checks the persistent policy during store bootstrap. -/
def openDriver (role : Reconciliation)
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

private def openSQLiteStores (database : System.FilePath) (executable : Option System.FilePath)
    (direct : Option Config) (reservations : Option RemoteReservations)
    (publication : Option Publication.Config)
    (evaluation : Option (EvaluationAdmission.Config × Array String))
    (worker : Option NativeWorker.Config) (managedEvaluation scheduled : Bool)
    (policy : NativeWorker.Policy) (role : Reconciliation)
    (independent : Option EvaluationAdmission.RegistryRoute) : IO Stores := do
  let last := UInt64.ofNatLT (UInt64.size - 1) (by decide)
  let sqlite ← pinnedTool executable "HYDRA_WEB_SQLITE"
  let localRegistry ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let (triggers, evaluation) ← match independent with
    | none => pure (localRegistry, ← EvaluationAdmission.openSQLite sqlite database evaluation managedEvaluation)
    | some route => do
      let (config, authorities) ← requireSome evaluation "independent registration requires evaluator admission"
      let scopes := direct.toArray.flatMap fun gateway => gateway.jobsets.map fun j => (j.project, j.name)
      let (registry, pool) ← route.open sqlite database config authorities managedEvaluation scopes
      pure (registry, some pool)
  let first := if scheduled then DurableQueue.firstRealization else 0
  let intents ← SQLiteRealizationRegistration.openRegistration sqlite database first last
  let completion ← Hydra.Completion.SQLite.openGuardedStore sqlite database
  if scheduled then
    return ⟨triggers, intents, completion, .ordinary, none, none, none⟩
  let gateway ← requireSome direct "missing direct execution tools"
  let tools := gateway.tools
  if let some worker := worker then
    let declared ← requireSome reservations "native worker dispatch requires a reservation pool"
    match worker.scope with
    | .staticProfiles _ .fixed =>
      SQLiteMode.bind sqlite database (.nativeWorker (policy.binding (worker.binding tools)))
    | .staticProfiles _ (.movable _) | .dynamic .. => pure ()
    let native ← NativeWorker.openSQLite sqlite database declared.pool declared.slots.toUInt64 worker tools policy
    let driver ← openDriver role reservations (some native)
      (SQLiteGrantProposalJournal.openJournal sqlite database)
    return ⟨triggers, intents, completion, .native native.observer driver, evaluation, none, none⟩
  match reservations, publication with
  | some declared, some configuration =>
    let destination ← Publication.openDestination tools configuration
    let pool ← SharedRealization.openEvidenceSQLite sqlite database declared.pool declared.slots.toUInt64
    let binding ← IO.ofExcept (SharedResult.reservedBinding gateway destination.binding)
    SQLiteMode.bind sqlite database (.reservedRetained binding)
    return ⟨triggers, intents, completion, .reservedRetained ⟨destination, pool⟩, evaluation, none, none⟩
  | some declared, none =>
    SQLiteMode.bind sqlite database (.sharedResult (← IO.ofExcept (SharedResult.binding gateway)))
    let shared ← SharedRealization.openEvidenceSQLite sqlite database declared.pool declared.slots.toUInt64
    return ⟨triggers, intents, completion, .shared shared, evaluation, none, none⟩
  | none, some configuration =>
    let gateway ← Publication.openGateway sqlite database tools configuration
    SQLiteMode.bind sqlite database (.retained gateway.binding)
    return ⟨triggers, intents, completion, .retained gateway, evaluation, none, none⟩
  | none, none =>
    SQLiteMode.bind sqlite database .ordinary
    return ⟨triggers, intents, completion, .ordinary, evaluation, none, none⟩

private def openPostgresStores (executable : Option System.FilePath)
    (source : PostgresRegistrySource)
    (direct : Option Config) (reservations : Option RemoteReservations)
    (publication : Option Publication.Config)
    (evaluation : Option (EvaluationAdmission.Config × Array String))
    (worker : Option NativeWorker.Config) (managedEvaluation : Bool)
    (policy : NativeWorker.Policy) (readGrants : Bool)
    (role : Reconciliation) (notifications : Option BuildNotifications.Config) : IO Stores := do
  let last := UInt64.ofNatLT (UInt64.size - 1) (by decide)
  let gateway ← requireSome direct "missing direct execution tools"
  let tools := gateway.tools
  let (target, routed) := match source with
    | .unspecified => (none, none)
    | .target t => (some t, none)
    | .routed r => (none, some r)
  require (!(worker.isSome && target.isNone && routed.isNone))
    "native PostgreSQL realization requires an explicit registry service"
  require (!(routed.isSome && worker.isNone))
    "remote.registry.postgresRoute requires native worker realization"
  require (!(reservations.isSome && worker.isNone))
    "direct shared gateway realization requires a SQLite registry"
  require publication.isNone "retained gateway publication requires a SQLite registry"
  require (!(evaluation.isSome && target.isNone && routed.isNone))
    "shared PostgreSQL evaluation requires an explicit registry service or route"
  let psql ← pinnedTool executable "HYDRA_WEB_PSQL"
  let service := target.map (·.connection psql)
  let route ← routed.mapM (·.resolve psql "HYDRA_WEB_SQLITE")
  let scope := route.map (·.scope)
  let evaluationPolicy ← IO.ofExcept (EvaluationAdmission.postgresPolicy evaluation managedEvaluation scope)
  let managed ← (worker.filter (·.dynamicScope.isSome)).mapM fun config => do
    let declared ← requireSome reservations "dynamicScope requires a reservation pool"
    NativeWorker.prepareEvidencePostgres service route declared.pool declared.slots.toUInt64 config tools policy
  let access ← notifications.mapM fun config => do
    let fixed ← requireSome service "expected a fixed PostgreSQL notification source"
    config.postgres fixed
  let execute ← match managed, route, service with
    | some prepared, _, _ => pure prepared.execute
    | none, some route, _ => pure route.transaction
    | none, none, some service => pure service.transaction
    | none, none, none =>
      throw (IO.userError "PostgreSQL registry requires an explicit service or postgresRoute")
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
    return ⟨triggers, intents, completion, .native native.observer driver, evaluation, some catalog, none⟩
  let native ← worker.mapM fun worker => do
    let declared ← requireSome reservations "native worker dispatch requires a reservation pool"
    if let some route := route then
      let (store, _) ← Hydra.Agent.RecoveryPostgres.Routing.openPool route declared.pool declared.slots.toUInt64
      return ← NativeWorker.openWith store worker tools
    let service ← requireSome service "native PostgreSQL realization requires an explicit registry service"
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
  let realization : RealizationBackend := match native with
    | some pool => .native pool.observer driver
    | none => .ordinary
  return ⟨triggers, intents, completion, realization, evaluation, catalog,
    access.map (·, evaluationPolicy)⟩

def RemoteRegistry.open (config : RemoteRegistry) (direct : Option Config)
    (reservations : Option RemoteReservations) (publication : Option Publication.Config)
    (evaluation : Option (EvaluationAdmission.Config × Array String))
    (worker : Option NativeWorker.Config) (managedEvaluation scheduled : Bool)
    (policy : NativeWorker.Policy) (readGrants : Bool)
    (role : Reconciliation) (notifications : Option BuildNotifications.Config)
    (independent : Option EvaluationAdmission.RegistryRoute) : IO Stores :=
  match config with
  | .sqlite database executable =>
    openSQLiteStores database executable direct reservations publication evaluation worker
      managedEvaluation scheduled policy role independent
  | .postgres executable source =>
    openPostgresStores executable source direct reservations publication evaluation worker
      managedEvaluation policy readGrants role notifications

end Hydra.Web.Jobsets

end
