module

public import HydraFoundation.Hex
public import HydraFoundation.Config.Derive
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
import HydraFoundation.Distinct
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
      pure plan.probe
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

open Hydra.Completion (Key)

private def require (cond : Bool) (message : String) : IO Unit := do
  unless cond do throw (IO.userError message)

private def requireSome (value : Option α) (message : String) : IO α :=
  value.elim (throw (IO.userError message)) pure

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

@[expose] def RemoteProfile.scope (p : RemoteProfile) : Scope := (p.project, p.jobset)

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

/-- Wire fields in diagnostic order. Unknown keys may belong to the enclosing gateway.
Only a `RemoteConfig` can be used to open a service. -/
structure RemoteOptions where
  evaluator : Option RemoteEvaluator := none
  retainedEvaluators : Array RemoteEvaluator := #[]
  profiles : Array RemoteProfile := #[]
  shards : Array ShardConfig.Policy := #[]
  shardReplayReports : Option Nat := none
  /-- Reader policy independent of the registered producer and shard plan. -/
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
  /-- Publish winning grant identifiers and reservation flags in catalog pages. -/
  readGrants : Bool := false
  headlessReconciliation : Bool := false
  plannedRealization : Bool := false
  deriving Hydra.Config.ConfigFromJson

/-- Only ordinary, unscheduled completion can publish notifications. -/
@[expose] def RemoteOptions.ordinaryCompletion (r : RemoteOptions) : Bool :=
  !r.headlessReconciliation && r.namedQueue.isNone && r.reservations.isNone &&
    r.publication.isNone && r.realizationWorker.isNone

/-- Reject the first incompatible switch. A replay limit is meaningful only
for static shards: ignore it on an ordinary unsharded gateway, but reject
it on a split, scheduled or independent gateway. Registry, tool and worker
validation still belong to opening the service. -/
@[expose] def RemoteOptions.checkMode (r : RemoteOptions) : Except String (Option Nat) :=
  let unsharded := r.shards.isEmpty && r.shardReplayReports.isNone
  let independentError := "independentRegistry requires direct pooled evaluation with SQLite admission"
  if r.plannedRealization && !r.headlessReconciliation then
    .error "plannedRealization requires headlessReconciliation"
  else if r.notifications.isSome && !(r.ordinaryCompletion && r.shards.isEmpty) then
    .error "remote.notifications requires ordinary unscheduled realization"
  else if r.headlessReconciliation then
    if r.realizationWorker.isNone then
      .error "headlessReconciliation requires a native realizationWorker"
    else if r.evaluationAdmission.isSome && r.reservations.isSome && r.evaluator.isSome &&
        r.triggerRegistry.isNone && r.independentRegistry.isNone && r.namedQueue.isNone &&
        r.publication.isNone && unsharded then .ok none
    else .error "headlessReconciliation requires evaluationAdmission and a fixed reserved worker route"
  else if r.namedQueue.isSome then
    if r.independentRegistry.isSome then .error independentError
    else if unsharded && r.reservations.isNone && r.publication.isNone &&
        r.evaluationAdmission.isNone && r.realizationWorker.isNone then .ok none
    else .error "namedQueue requires SQLite and exclusive scheduler control of evaluation and realization"
  else if r.realizationWorker.isSome && !(r.reservations.isSome && r.publication.isNone && r.shards.isEmpty) then
    .error "native realization requires reservations and a dedicated worker route"
  else if r.independentRegistry.isSome && !(r.evaluationAdmission.isSome && r.triggerRegistry.isNone &&
      r.notifications.isNone && unsharded && r.realizationWorker.isNone) then .error independentError
  else .ok (if r.shards.isEmpty then none else r.shardReplayReports)

/-- All fields except the normalized replay limit are exactly the checked
inputs. The witness is erased; accessing a field never reconstructs a mode. -/
structure RemoteConfig extends RemoteOptions where
  checked : ∃ limit, ({ toRemoteOptions with shardReplayReports := limit } : RemoteOptions).checkMode =
    .ok shardReplayReports
  /-- Group on first use, sharing across startup checks and fresh registrations.
  Audit and provisioning need no table. -/
  private grouped : Thunk (Std.HashMap Scope (List RemoteProfile))
  private exactProfiles : ∀ k, grouped.get[k]?.getD [] = profiles.toList.filter (·.scope == k)

def RemoteConfig.check (options : RemoteOptions) : Except String RemoteConfig :=
  match h : options.checkMode with
  | .error message => .error message
  | .ok limit =>
    let profiles := options.profiles
    .ok ⟨{ options with shardReplayReports := limit }, ⟨options.shardReplayReports, h⟩,
      Thunk.mk (fun _ => profiles.toList.groupByKey RemoteProfile.scope),
      List.getElem?_groupByKey profiles.toList RemoteProfile.scope⟩

instance : FromJson RemoteConfig where
  fromJson? json := fromJson? json >>= RemoteConfig.check

/-- Apply the native reader default to all routes, including relocated shards. -/
@[expose] public def RemoteConfig.reconstructionBytes (remote : RemoteConfig) : Nat :=
  remote.reportReconstructionBytes.getD Grpc.maxReportBytes

/-- Recover the mandatory worker directly from a checked split configuration. -/
theorem RemoteConfig.hasWorker (remote : RemoteConfig)
    (h : remote.headlessReconciliation) : remote.realizationWorker.isSome := by
  obtain ⟨limit, ok⟩ := remote.checked
  cases w : remote.realizationWorker with
  | some => rfl
  | none =>
    simp only [RemoteOptions.checkMode, h, w, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, Option.isNone_none, ↓reduceIte] at ok
    split at ok <;> cases ok

/-- A separate controller needs both reservation authorities. For routed
writers require an external authority and either fixed profiles or an
evidenced worker with a retained destination. The PostgreSQL adapter checks
the launch stores and opens the receiver for both roles. Replicas must
share the protected receiver and its retention directory. -/
def RemoteConfig.checkHeadless (remote : RemoteConfig) : Except String Unit := do
  let worker ← if h : remote.headlessReconciliation then
      pure (remote.realizationWorker.get (remote.hasWorker h))
    else throw "expected remote.headlessReconciliation = true"
  match remote.registry with
  | .sqlite .. | .postgres _ (.target _) => pure ()
  | .postgres _ (.routed route) =>
    unless route.postgres.isSome && route.database.isNone && route.sqlite.isNone && !remote.plannedRealization do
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

/-- Provision only the fixed publisher and its ordered roster. A later
gateway must present the returned identity before opening any writer. -/
def RemoteConfig.provisionNotificationSource (remote : RemoteConfig) : IO String := do
  require remote.ordinaryCompletion "remote.notifications requires ordinary unscheduled realization"
  let notifications ← requireSome remote.notifications "expected remote.notifications"
  let .postgres executable (.target target) := remote.registry
    | throw (IO.userError "expected a fixed PostgreSQL registry service")
  require (remote.shards.isEmpty && remote.triggerRegistry.isNone) "expected a colocated PostgreSQL source"
  notifications.provision (target.connection (← pinnedTool executable "HYDRA_WEB_PSQL"))

@[expose] public def RemoteEvaluator.endpoint (evaluator : RemoteEvaluator) : Grpc.Endpoint :=
  { host := evaluator.host, port := evaluator.port.toUInt16 }

/-- A managed lane has just one profile. Skip table construction in that case. -/
def RemoteConfig.profilesAt (config : RemoteConfig) (scope : Scope) : List RemoteProfile :=
  if config.profiles.size ≤ 1 then config.profiles.toList.filter (·.scope == scope)
  else config.grouped.get[scope]?.getD []

/-- Never choose the first of several profiles, even identical ones. -/
theorem RemoteConfig.profilesAt_eq (config : RemoteConfig) (scope : Scope) :
    config.profilesAt scope = (config.profiles.filter fun p =>
      p.project == scope.1 && p.jobset == scope.2).toList := by
  rw [profilesAt, Array.toList_filter]
  split
  · rfl
  · exact config.exactProfiles scope

def configuredProfile (config : RemoteConfig) (jobset : Jobset) : IO Profiles.Profile := do
  let [profile] := config.profilesAt (jobset.project, jobset.name)
    | throw (IO.userError s!"expected one remote profile for {jobset.project}/{jobset.name}")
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
  if !remote.profiles.isEmpty then
    for job in targets do
      for profile in remote.profilesAt (job.project, job.name) do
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
