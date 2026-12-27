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
import Std.Data.ExtTreeMap
import Std.Data.ExtTreeSet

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

/-- PostgreSQL registry connection source: either unspecified (parsed without
`postgres` or `postgresRoute`), a fixed writer target, or an external routed config.
Mutually exclusive so configuring both `postgres` and `postgresRoute` is unrepresentable. -/
inductive PostgresRegistrySource where
  | unspecified
  | target (config : Hydra.Agent.RecoveryPostgres.Target)
  | routed (config : Hydra.Agent.RecoveryPostgres.Routing.Config)

inductive RemoteRegistry where
  | sqlite (database : System.FilePath) (executable : Option System.FilePath)
  | postgres (executable : Option System.FilePath) (source : PostgresRegistrySource)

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
        ((Prod.mk <$>
            Hydra.Config.optField (α := Hydra.Agent.RecoveryPostgres.Target) fields "postgres" <*>
            Hydra.Config.optField (α := Hydra.Agent.RecoveryPostgres.Routing.Config) fields "postgresRoute").andThen fun
          | (some _, some _) =>
            .fail "configure either remote.registry.postgres or remote.registry.postgresRoute"
          | (some target, none) => .ok (.postgres executable (.target target))
          | (none, some route) => .ok (.postgres executable (.routed route))
          | (none, none) => .ok (.postgres executable .unspecified))
      | (_, _) => .fail "expected a sqlite or postgres registry")

structure RemoteReservations where
  pool : String
  slots : Nat
  deriving FromJson

/-- Mutually exclusive evaluator and trigger-registry topology for ordinary direct gateways. -/
inductive EvaluatorTopology where
  /-- Single evaluator (or none for notification-only / test configs) with optional retained readers. -/
  | single (evaluator : Option RemoteEvaluator) (retained : Array RemoteEvaluator := #[])
      (triggerRegistry : Option JobsetRunRegistry.ColocatedSQLite.Route := none)
      (evaluationAdmission : Option EvaluationAdmission.Config := none)
  /-- Direct pooled evaluation with an independent trigger registry listener. -/
  | independent (evaluator : Option RemoteEvaluator) (retained : Array RemoteEvaluator := #[])
      (route : EvaluationAdmission.RegistryRoute)
      (evaluationAdmission : EvaluationAdmission.Config)
  /-- Static sharded evaluation over a fixed partition plan (SQLite only). -/
  | sharded (evaluator : Option RemoteEvaluator) (retained : Array RemoteEvaluator := #[])
      (shards : Array ShardConfig.Policy) (replayReports : Option Nat := none)
      (triggerRegistry : Option JobsetRunRegistry.ColocatedSQLite.Route := none)
      (evaluationAdmission : Option EvaluationAdmission.Config := none)

/-- Mutually exclusive realization backend configuration for ordinary direct gateways. -/
inductive DirectRealization where
  /-- Process-local guarded completion only, with optional build notifications. -/
  | ordinary (notifications : Option BuildNotifications.Config := none)
  /-- Shared realization pool retaining observed results without publication. -/
  | shared (reservations : RemoteReservations)
  /-- Guarded completion with retained publication gateway. -/
  | retained (publication : Publication.Config)
  /-- Shared realization pool with retained publication destination. -/
  | reservedRetained (reservations : RemoteReservations) (publication : Publication.Config)
  /-- Dedicated native worker route backed by a reservation pool. -/
  | nativeWorker (reservations : RemoteReservations) (worker : NativeWorker.Config)

/-- Algebraic top-level execution mode of a remote jobset gateway.
Makes invalid pairwise combinations of `headlessReconciliation`, `plannedRealization`,
`namedQueue`, `shards`, `independentRegistry`, `notifications`, `reservations`,
`publication`, and `realizationWorker` unrepresentable. -/
inductive ExecutionMode where
  /-- Direct registration, evaluation, and realization inside this gateway. -/
  | ordinary (evaluators : EvaluatorTopology := .single none)
      (realization : DirectRealization := .ordinary)
  /-- Split listener/controller separating registration and reads from reconciling controllers. -/
  | headless (evaluator : RemoteEvaluator) (retained : Array RemoteEvaluator := #[])
      (evaluationAdmission : EvaluationAdmission.Config)
      (reservations : RemoteReservations) (worker : NativeWorker.Config)
      (planned : Bool := false)
  /-- Scheduled evaluation and realization controlled exclusively by a named queue authority. -/
  | scheduled (evaluator : Option RemoteEvaluator) (retained : Array RemoteEvaluator := #[])
      (namedQueue : NamedQueue.Config)
      (triggerRegistry : Option JobsetRunRegistry.ColocatedSQLite.Route := none)

structure RemoteConfig where
  profiles : Array RemoteProfile := #[]
  /-- Byte budget for rebuilding one retained report from gRPC ranges.
  This reader policy is independent of the registered producer and shard plan. -/
  reportReconstructionBytes : Option Nat := none
  registry : RemoteRegistry
  /-- Publish winning grant identifiers and their reservation flags in catalog pages. -/
  readGrants : Bool := false
  mode : ExecutionMode := .ordinary

def classifyMode
    (evaluator : Option RemoteEvaluator)
    (retainedEvaluators : Array RemoteEvaluator)
    (shards : Array ShardConfig.Policy)
    (shardReplayReports : Option Nat)
    (notifications : Option BuildNotifications.Config)
    (triggerRegistry : Option JobsetRunRegistry.ColocatedSQLite.Route)
    (independentRegistry : Option EvaluationAdmission.RegistryRoute)
    (reservations : Option RemoteReservations)
    (publication : Option Publication.Config)
    (evaluationAdmission : Option EvaluationAdmission.Config)
    (realizationWorker : Option NativeWorker.Config)
    (namedQueue : Option NamedQueue.Config)
    (headlessReconciliation plannedRealization : Bool) : Except String ExecutionMode := do
  if plannedRealization && !headlessReconciliation then
    throw "plannedRealization requires headlessReconciliation"
  if headlessReconciliation then
    if notifications.isSome then
      throw "remote.notifications requires ordinary unscheduled realization"
    let some worker := realizationWorker
      | throw "headlessReconciliation requires a native realizationWorker"
    let some evalAdm := evaluationAdmission
      | throw "headlessReconciliation requires evaluationAdmission and a fixed reserved worker route"
    let some res := reservations
      | throw "headlessReconciliation requires evaluationAdmission and a fixed reserved worker route"
    let some eval := evaluator
      | throw "headlessReconciliation requires evaluationAdmission and a fixed reserved worker route"
    unless triggerRegistry.isNone && independentRegistry.isNone && namedQueue.isNone &&
        publication.isNone && shards.isEmpty && shardReplayReports.isNone do
      throw "headlessReconciliation requires evaluationAdmission and a fixed reserved worker route"
    return .headless eval retainedEvaluators evalAdm res worker plannedRealization
  if let some queue := namedQueue then
    if notifications.isSome then
      throw "remote.notifications requires ordinary unscheduled realization"
    if independentRegistry.isSome then
      throw "independentRegistry requires direct pooled evaluation with SQLite admission"
    unless shards.isEmpty && shardReplayReports.isNone && reservations.isNone &&
        publication.isNone && evaluationAdmission.isNone && realizationWorker.isNone do
      throw "namedQueue requires SQLite and exclusive scheduler control of evaluation and realization"
    return .scheduled evaluator retainedEvaluators queue triggerRegistry
  if notifications.isSome &&
      (reservations.isSome || publication.isSome || realizationWorker.isSome || !shards.isEmpty) then
    throw "remote.notifications requires ordinary unscheduled realization"
  let realization : DirectRealization ← match realizationWorker, reservations, publication with
    | some worker, some res, none =>
      unless shards.isEmpty do
        throw "native realization requires reservations and a dedicated worker route"
      pure (.nativeWorker res worker)
    | some _, _, _ =>
      throw "native realization requires reservations and a dedicated worker route"
    | none, some res, some pub => pure (.reservedRetained res pub)
    | none, some res, none => pure (.shared res)
    | none, none, some pub => pure (.retained pub)
    | none, none, none => pure (.ordinary notifications)
  let evaluators : EvaluatorTopology ← match independentRegistry with
    | some route =>
      let some evalAdm := evaluationAdmission
        | throw "independentRegistry requires direct pooled evaluation with SQLite admission"
      unless triggerRegistry.isNone && notifications.isNone && shards.isEmpty &&
          shardReplayReports.isNone && realizationWorker.isNone do
        throw "independentRegistry requires direct pooled evaluation with SQLite admission"
      pure (.independent evaluator retainedEvaluators route evalAdm)
    | none =>
      if !shards.isEmpty then
        pure (.sharded evaluator retainedEvaluators shards shardReplayReports triggerRegistry evaluationAdmission)
      else
        pure (.single evaluator retainedEvaluators triggerRegistry evaluationAdmission)
  return .ordinary evaluators realization

instance : FromJson RemoteConfig where
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    ((fun evaluator retainedEvaluators profiles shards shardReplayReports reportReconstructionBytes
        registry notifications triggerRegistry independentRegistry reservations publication
        evaluationAdmission realizationWorker namedQueue readGrants headlessReconciliation plannedRealization =>
        (evaluator, retainedEvaluators, profiles, shards, shardReplayReports, reportReconstructionBytes,
         registry, notifications, triggerRegistry, independentRegistry, reservations, publication,
         evaluationAdmission, realizationWorker, namedQueue, readGrants, headlessReconciliation, plannedRealization)) <$>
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
      Hydra.Config.fieldD fields "plannedRealization" false).andThen fun
        (evaluator, retainedEvaluators, profiles, shards, shardReplayReports, reportReconstructionBytes,
         registry, notifications, triggerRegistry, independentRegistry, reservations, publication,
         evaluationAdmission, realizationWorker, namedQueue, readGrants, headlessReconciliation, plannedRealization) =>
        Hydra.Config.Validate.ofExcept <| do
          let mode ← classifyMode evaluator retainedEvaluators shards shardReplayReports notifications
            triggerRegistry independentRegistry reservations publication evaluationAdmission
            realizationWorker namedQueue headlessReconciliation plannedRealization
          return { profiles, reportReconstructionBytes, registry, readGrants, mode }

/-- Projection: configured primary evaluator, if any. -/
@[expose] public def RemoteConfig.evaluator (remote : RemoteConfig) : Option RemoteEvaluator :=
  match remote.mode with
  | .ordinary (.single e ..) _ | .ordinary (.independent e ..) _ | .ordinary (.sharded e ..) _
  | .scheduled e .. => e
  | .headless e .. => some e

/-- Projection: retained read-only evaluator routes. -/
@[expose] public def RemoteConfig.retainedEvaluators (remote : RemoteConfig) : Array RemoteEvaluator :=
  match remote.mode with
  | .ordinary (.single _ r ..) _ | .ordinary (.independent _ r ..) _ | .ordinary (.sharded _ r ..) _
  | .headless _ r .. | .scheduled _ r .. => r

/-- Projection: configured static shard policies, if sharded. -/
@[expose] public def RemoteConfig.shards (remote : RemoteConfig) : Array ShardConfig.Policy :=
  match remote.mode with | .ordinary (.sharded _ _ s ..) _ => s | _ => #[]

/-- Projection: optional replay report limit for sharded evaluation. -/
@[expose] public def RemoteConfig.shardReplayReports (remote : RemoteConfig) : Option Nat :=
  match remote.mode with | .ordinary (.sharded _ _ _ replay ..) _ => replay | _ => none

/-- Projection: configured build notifications, if ordinary realization. -/
@[expose] public def RemoteConfig.notifications (remote : RemoteConfig) : Option BuildNotifications.Config :=
  match remote.mode with | .ordinary _ (.ordinary n) => n | _ => none

/-- Projection: colocated trigger registry route, if configured. -/
@[expose] public def RemoteConfig.triggerRegistry (remote : RemoteConfig) :
    Option JobsetRunRegistry.ColocatedSQLite.Route :=
  match remote.mode with
  | .ordinary (.single _ _ t _) _ | .ordinary (.sharded _ _ _ _ t _) _ | .scheduled _ _ _ t => t
  | _ => none

/-- Projection: independent trigger registry route, if configured. -/
@[expose] public def RemoteConfig.independentRegistry (remote : RemoteConfig) :
    Option EvaluationAdmission.RegistryRoute :=
  match remote.mode with | .ordinary (.independent _ _ r _) _ => some r | _ => none

/-- Projection: shared realization reservation pool, if configured. -/
@[expose] public def RemoteConfig.reservations (remote : RemoteConfig) : Option RemoteReservations :=
  match remote.mode with
  | .ordinary _ (.shared r) | .ordinary _ (.reservedRetained r _)
  | .ordinary _ (.nativeWorker r _) | .headless _ _ _ r _ _ => some r
  | _ => none

/-- Projection: retained publication configuration, if configured. -/
@[expose] public def RemoteConfig.publication (remote : RemoteConfig) : Option Publication.Config :=
  match remote.mode with
  | .ordinary _ (.retained p) | .ordinary _ (.reservedRetained _ p) => some p
  | _ => none

/-- Projection: evaluator reservation pool configuration, if configured. -/
@[expose] public def RemoteConfig.evaluationAdmission (remote : RemoteConfig) :
    Option EvaluationAdmission.Config :=
  match remote.mode with
  | .ordinary (.single _ _ _ a) _ | .ordinary (.independent _ _ _ a) _
  | .ordinary (.sharded _ _ _ _ _ a) _ => a
  | .headless _ _ a .. => some a
  | .scheduled .. => none

/-- Projection: dedicated native realization worker configuration, if configured. -/
@[expose] public def RemoteConfig.realizationWorker (remote : RemoteConfig) :
    Option NativeWorker.Config :=
  match remote.mode with
  | .ordinary _ (.nativeWorker _ w) | .headless _ _ _ _ w _ => some w
  | _ => none

/-- Projection: scheduled named queue configuration, if configured. -/
@[expose] public def RemoteConfig.namedQueue (remote : RemoteConfig) : Option NamedQueue.Config :=
  match remote.mode with | .scheduled _ _ q _ => some q | _ => none

/-- Projection: whether this configuration splits listener and controller roles. -/
@[expose] public def RemoteConfig.headlessReconciliation (remote : RemoteConfig) : Bool :=
  match remote.mode with | .headless .. => true | _ => false

/-- Projection: whether this configuration uses advisory realization planning. -/
@[expose] public def RemoteConfig.plannedRealization (remote : RemoteConfig) : Bool :=
  match remote.mode with | .headless _ _ _ _ _ true => true | _ => false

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
  match remote.mode with
  | .headless _ _ evalAdm res worker planned =>
    match remote.registry with
    | .sqlite .. | .postgres _ (.target _) => pure ()
    | .postgres _ (.routed route) =>
      unless route.postgres.isSome && route.database.isNone && route.sqlite.isNone && !planned do
        throw "routed headlessReconciliation requires an external PostgreSQL authority without a planner or notifications"
      if let .dynamic _ none := worker.scope then
        throw "routed headlessReconciliation with dynamicScope requires retained worker publication"
    | .postgres _ .unspecified =>
      throw "headlessReconciliation requires one explicit registry authority"
    let scopeOk := match worker.scope with
      | .dynamic _ _ => true
      | .staticProfiles profiles .fixed => !profiles.isEmpty
      | .staticProfiles _ (.movable _) => false
    unless scopeOk do
      throw "headlessReconciliation requires evaluationAdmission and a fixed reserved worker route"
    return .headless worker evalAdm res planned
  | .scheduled _ _ queue _ =>
    return .scheduled queue
  | .ordinary (.sharded _ _ shards replay ..) _ =>
    return .sharded shards replay
  | .ordinary .. =>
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
  match remote.mode with
  | .headless .. => use (durable.gateway list read (fun _ => pure false))
  | _ => poll (use (durable.gateway list read wake))

inductive Reconciliation where
  | detached
  | active (advance : NativeWorker.Pool → Key → Iets.Job → String → IO Unit)
      (planner : Option NativeAdmission.Planner)

/-- One controller step. Leave unknown work, a missing grant and a hold
awaiting retirement eligible for the next recovery pass. -/
@[expose] public def RemoteConfig.advanceWorker (remote : RemoteConfig) (worker : NativeWorker.Pool)
    (key : Key) (job : Iets.Job) (output : String) : IO Unit := do
  let advance := match remote.mode with
    | .headless _ _ _ _ _ true => worker.advanceGranted
    | _ => worker.advance
  unless ← advance key job output do
    throw (IO.userError "Native worker completion or retirement remains unconfirmed")

@[expose] public def RemoteConfig.listenerRole (remote : RemoteConfig) : Reconciliation :=
  match remote.mode with
  | .headless .. => .detached
  | _ => .active remote.advanceWorker none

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
  match remote.mode with
  | .ordinary _ (.ordinary _) => pure ()
  | _ => throw (IO.userError "remote.notifications requires ordinary unscheduled realization")

/-- Provision only the fixed publisher and its ordered roster. A later
gateway must present the returned identity before opening any writer. -/
def RemoteConfig.provisionNotificationSource (remote : RemoteConfig) : IO String := do
  remote.checkNotificationMode
  let notifications ← requireSome remote.notifications "expected remote.notifications"
  let .postgres executable (.target target) := remote.registry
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
  let mut keys : Std.ExtTreeSet String compare := {}
  for profile in remote.profiles do
    if targets.any (fun job => job.project == profile.project && job.name == profile.jobset) then
      keys := keys.insert profile.profile
  let mut profiles : Std.ExtTreeMap String (Std.ExtTreeSet String compare) compare := {}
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
