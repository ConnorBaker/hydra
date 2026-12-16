import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryRpc.JobsetRunRegistry.Grpc
import HydraCompletionPostgres.Store
import HydraCompletionSQLite.Reserved
import HydraCompletionPostgres.Reserved
import HydraSqlSQLite.Client
import HydraCompletionSql.Codec
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.JournalAuthority
import HydraWeb.Jobsets.Durable

/-! One durable pool for direct producers at the configured evaluators. The
jobset registry fixes pool configuration before it accepts any trigger. -/

namespace Hydra.Web.Jobsets.EvaluationAdmission

open Lean Hydra.Completion Hydra.Evaluator
open Hydra.Controller.RemoteEvaluationWork (Descriptor Endpoint GrantCall begin settle)

/-- A named quota for configured Iets producer processes. -/
structure Config where
  pool : String
  slots : Nat
  deriving FromJson

structure Pool where
  private mk ::
  private store : ReservedStore
  private authorities : Array String

/-- The exact retained request and trusted route for a producer in this pool. -/
structure Producer where
  private mk ::
  private store : ReservedStore
  private endpoint : Endpoint Grpc.Start.Error
  private call : GrantCall

/-- Refuse contradictory journal observations before settling a reservation.
Keep the original grant and the endpoint's authority checks intact. -/
def Producer.checkPages (producer : Producer)
    (check : Journal.Page ByteArray ByteArray ByteArray → IO Unit) : Producer :=
  let endpoint := match producer.endpoint with
    | .legacy route => Endpoint.legacy { route with reader := JournalAuthority.checkPages route.reader check }
    | .bound route => Endpoint.bound { route with reader := route.reader.checkPages check }
  { producer with endpoint }

private def claimant : UInt64 := 0

private structure Quota where
  policy : Json
  slots : UInt64
  authorities : Array String

private def quota (config : Config) (authorities : Array String) (managedExecution : Bool) : Except String Quota := do
  unless !config.pool.trimAscii.isEmpty && 0 < config.slots && config.slots < UInt64.size do
    throw "shared evaluation requires a named pool and positive uint64 slot limit"
  let authorities := authorities.toList.eraseDups.toArray.qsort (· < ·)
  unless !authorities.isEmpty && authorities.all (!·.trimAscii.isEmpty) do
    throw "shared evaluation requires a configured evaluator authority"
  let scope := match authorities with
    | #[authority] => ("authority", toJson authority)
    | _ => ("authorities", toJson authorities)
  let capacity := [scope, ("pool", toJson config.pool), ("slots", toJson config.slots)]
  let execution := if managedExecution then [("producerPolicy", ManagedIets.profileDescriptor)] else []
  return ⟨Json.mkObj (capacity ++ execution), config.slots.toUInt64, authorities⟩

private def bind (sqlite database : System.FilePath) (binding : String) : IO Unit := do
  let encoded := Sql.encodeBlob binding.toUTF8
  let result ← Hydra.Sql.SQLite.query sqlite database s!"
    BEGIN IMMEDIATE;
    CREATE TABLE IF NOT EXISTS hydra_web_evaluator_pool (
      singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
      binding BLOB NOT NULL
    ) STRICT;
    INSERT INTO hydra_web_evaluator_pool VALUES (1, X'{encoded}')
    ON CONFLICT DO NOTHING;
    DELETE FROM hydra_web_evaluator_pool WHERE singleton = 1 AND changes() = 1
      AND length(binding) > 0 AND EXISTS (SELECT 1 FROM hydra_jobset_runs);
    SELECT COALESCE((SELECT CASE WHEN binding = X'{encoded}'
      THEN 'ready' ELSE 'different' END FROM hydra_web_evaluator_pool), 'used');
    COMMIT;"
  unless result == "ready" do
    throw (IO.userError s!"the SQLite jobset registry cannot change its evaluator admission policy: {result}")

/-- Bind all gateways sharing this registry to one deployment mode. The
reserved tables share the database with the triggers while keeping evaluation
quota and realization quota independent. An older registry with accepted work
can remain in direct mode. Enabling a pool requires an unused registry. -/
def openSQLite (sqlite database : System.FilePath) (configured : Option (Config × Array String))
    (managedExecution : Bool := false) :
    IO (Option Pool) := do
  let database ← Hydra.Sql.SQLite.absoluteDatabasePath database
  let some (config, authorities) := configured | do
    bind sqlite database ""
    return none
  let configured ← IO.ofExcept (quota config authorities managedExecution)
  let binding := configured.policy.compress
  discard (Sql.encodeDispatchDescriptor binding)
  bind sqlite database binding
  let store ← ReservedSQLite.openScopedStore sqlite database binding configured.slots "evaluation"
  return some ⟨store, configured.authorities⟩

open Hydra.Controller.JobsetRunRegistry (AdmissionPolicy InvocationRange Allocation Assignment)

/-- Independent registry selection. A replacement address must serve the
same owner under the same complete assignment. -/
structure RegistryRoute where
  authority : String
  invocationRanges : Array InvocationRange
  host : String
  port : Nat
  timeoutMs : Option Nat := none
  deriving FromJson

/-- Pin the deployment mode and entire range plan alongside the quota.
Different owners may share this ledger. Return its actual lineage so a new
database at the same path cannot present the original registry authority. -/
def openIndependent (sqlite database : System.FilePath) (ranges : Array InvocationRange)
    (config : Config) (authorities : Array String) (managedExecution := false) :
    IO (Pool × AdmissionPolicy) := do
  let database ← Hydra.Sql.SQLite.absoluteDatabasePath database
  let configured ← IO.ofExcept (quota config authorities managedExecution)
  let manifest := ranges.qsort (fun a b => a.first < b.first)
  let binding := (Json.mkObj [("quota", configured.policy), ("invocationRanges", toJson manifest)]).compress
  discard (Sql.encodeDispatchDescriptor binding)
  bind sqlite database binding
  let store ← ReservedSQLite.openScopedStore sqlite database binding configured.slots "evaluation"
  let some ledger := store.lineage | throw (IO.userError "missing evaluation reservation history")
  return (⟨store, configured.authorities⟩, ⟨ledger.identity, configured.policy⟩)

/-- Only a successful lookup on the policy-qualified endpoint enables
registration. Every subsequent call uses the same qualified authority. -/
def RegistryRoute.open (route : RegistryRoute) (sqlite database : System.FilePath)
    (config : Config) (authorities : Array String) (managedExecution := false) :
    IO (Hydra.Controller.JobsetRunRegistry.Grpc.ByteRegistry × Pool) := do
  let timeout := route.timeoutMs.getD 2000
  unless !route.host.trimAscii.isEmpty && 0 < route.port && route.port < UInt16.size && timeout > 0 do
    throw (IO.userError "expected an independent trigger listener host, port and positive deadline")
  let allocation ← IO.ofExcept (Allocation.reserve route.authority route.invocationRanges)
  let (pool, policy) ← openIndependent sqlite database route.invocationRanges config authorities managedExecution
  let assigned ← IO.ofExcept (Assignment.qualified allocation policy)
  let client := Hydra.Controller.JobsetRunRegistry.Grpc.client assigned.binding
    (pure ⟨route.host, route.port.toUInt16, timeout⟩)
  discard (client.lookup ByteArray.empty ByteArray.empty)
  return (client, pool)

/-- An exact admission configuration for the registration writer. A routed
policy names the protected logical scope independently of its physical writer. -/
structure PostgresPolicy where
  private mk ::
  private pool : Option Quota
  private binding : String

/-- Canonicalize the authorized journal roster and retain the writer scope. -/
def postgresPolicy (configured : Option (Config × Array String)) (managedExecution : Bool := false)
    (routeScope : Option String := none) : Except String PostgresPolicy := do
  if routeScope.any (·.trimAscii.isEmpty) then throw "shared evaluation requires a nonempty writer scope"
  let pool ← configured.mapM fun (config, authorities) => quota config authorities managedExecution
  let binding := (Json.mkObj [("quota", toJson (pool.map (·.policy))), ("routeScope", toJson routeScope)]).compress
  return ⟨pool, binding⟩

/-- The opt-in policy belongs to the same startup comparison as the other
gateway services. An ordinary evaluator keeps the previous gateway identity. -/
def PostgresPolicy.poolBinding (policy : PostgresPolicy) : Option ByteArray :=
  policy.pool.map fun _ => policy.binding.toUTF8

/-- Require the original evaluator policy even when no quota was configured. -/
def PostgresPolicy.checkMode (policy : PostgresPolicy) : String :=
  s!"PERFORM FROM hydra_web_gateway.evaluation_mode
       WHERE singleton AND binding = decode('{Sql.encodeBlob policy.binding.toUTF8}', 'hex') FOR SHARE;
     IF NOT FOUND THEN RAISE EXCEPTION 'PostgreSQL evaluator policy changed'; END IF;"

private def bindPostgres (policy : PostgresPolicy) : String :=
  let binding := Sql.encodeBlob policy.binding.toUTF8
  let pooled := if policy.pool.isSome then "true" else "false"
  s!"
    SELECT pg_advisory_xact_lock(hashtext('hydra_web_gateway.completion_mode'));
    CREATE SCHEMA IF NOT EXISTS hydra_web_gateway;
    CREATE TABLE IF NOT EXISTS hydra_web_gateway.evaluation_mode (
      singleton boolean PRIMARY KEY CHECK (singleton),
      binding bytea NOT NULL
    );
    DO $bind_evaluation$
    BEGIN
      IF NOT EXISTS (SELECT 1 FROM hydra_web_gateway.evaluation_mode) THEN
        IF {pooled} THEN
          LOCK TABLE hydra_jobset_run_registry.runs IN SHARE MODE;
          IF EXISTS (SELECT 1 FROM hydra_jobset_run_registry.runs) THEN
            RAISE EXCEPTION 'PostgreSQL evaluator admission requires an unused jobset registry';
          END IF;
        END IF;
        INSERT INTO hydra_web_gateway.evaluation_mode VALUES (true, decode('{binding}', 'hex'));
      ELSIF NOT EXISTS (SELECT 1 FROM hydra_web_gateway.evaluation_mode
          WHERE singleton AND binding = decode('{binding}', 'hex')) THEN
        RAISE EXCEPTION 'PostgreSQL jobset registry uses a different evaluator admission policy';
      END IF;
    END $bind_evaluation$;"

/-- Compare the immutable gateway policy and provision a dedicated evaluation
pool in one transaction. The trigger registry is already provisioned. A
trusted startup extension may bind other services in that same transaction.
Every subsequent pool operation uses the supplied authority, including reads. -/
def openPostgres (execute : Postgres.Transaction) (policy : PostgresPolicy) (extension := "") : IO (Option Pool) := do
  let bootstrap := extension ++ "\n" ++ bindPostgres policy
  let some configured := policy.pool | do
    unless (← execute bootstrap false).isEmpty do
      throw (IO.userError "unexpected PostgreSQL evaluator policy response")
    return none
  let store ← ReservedPostgres.openEvaluationWith execute policy.binding configured.slots bootstrap
  return some ⟨store, configured.authorities⟩

/-- Choose Start and reads together from the retained identity. A malformed
provisioned identity cannot select legacy calls. Web admission uses the
original producer only and never requests its cancellation. -/
def endpointFor (authority : String) (transport : Grpc.Endpoint)
    (reconstructionBytes : Nat := Grpc.maxReportBytes) : IO (Endpoint Grpc.Start.Error) := do
  if authority.startsWith JournalAuthority.marker then
    let id ← IO.ofExcept (JournalAuthority.parse authority)
    return Endpoint.grpcProtected id claimant transport reconstructionBytes
  return Endpoint.grpc authority claimant transport reconstructionBytes

/-- Construct the same grant independently of current gateway state. The
caller supplies the original attempt, profile bytes, and retained operation. -/
def Pool.producer (pool : Pool) (authority : String) (transport : Grpc.Endpoint) (request : Profiles.Request)
    (profileBinding operation : ByteArray) (reconstructionBytes : Nat := Grpc.maxReportBytes) : IO Producer := do
  unless pool.authorities.contains authority do
    throw (IO.userError "The retained evaluator authority is outside the configured pool")
  let descriptor ← IO.ofExcept (Descriptor.create request.attempt authority request.profile profileBinding operation)
  let call : GrantCall :=
    ⟨⟨request.attempt.invocation, request.attempt.number⟩, 0, ⟨claimant, none, descriptor.encode⟩⟩
  return ⟨pool.store, ← endpointFor authority transport reconstructionBytes, call⟩

/-- Interpret the single-evaluator route retained by a trigger. -/
def Pool.forRun (pool : Pool) (authority : String) (transport : Grpc.Endpoint) (run : DurableReceipt)
    (reconstructionBytes : Nat := Grpc.maxReportBytes) : IO Producer := do
  let retained := run.binding.producer
  unless retained.authority == some authority do
    throw (IO.userError "The retained run belongs to another evaluator journal authority")
  let some operation := retained.operation
    | throw (IO.userError "The retained evaluation has no exact operation token")
  pool.producer authority transport ⟨run.attempt, retained.profile⟩ retained.journalSource operation reconstructionBytes

/-- Match an already open invocation to its original grant before streaming. -/
def Producer.checkOpen (producer : Producer) : IO Unit := do
  let call := producer.call
  let some (.recorded (.granted _)) ← producer.store.lookupGrantReceipt call.key call.operation call.request
    | throw (IO.userError "The open evaluation has no matching grant in the configured pool")

/-- Return whether the exact journal has a terminal marker. A managed command
exit needs separate whole-cgroup evidence for either outcome. The legacy direct
route trusts an ordinary successful exit for the directly configured process.
A verified prelaunch marker accounts for a producer that never started. -/
def Producer.observeTerminal (producer : Producer) : IO Bool := do
  match ← settle IetsInventoryProfile.executionDecoder producer.store producer.endpoint producer.call (·.quiescent true) with
  | .ok .open => pure false
  | .ok (.awaitingQuiescence _) | .ok (.settled ..) => pure true
  | _ => throw (IO.userError "Could not verify the original evaluator terminal observation")

/-- Acquire or replay the exact reserved placement. A capacity refusal leaves
it eligible for reconciliation. A verified terminal binding allows report
replay without another Start RPC, including while an exact hold remains
charged awaiting physical evidence. -/
def Producer.openJournal (producer : Producer) : IO (Except Grpc.Start.Error Profiles.Opening) := do
  let store := producer.store
  let call := producer.call
  store.reserve call.key
  match ← store.grant call.key call.operation call.request with
  | .reservationRefused => throw (IO.userError "Waiting for an evaluator slot")
  | .grant (.recorded (.granted _)) =>
    if ← producer.observeTerminal then return .ok .observed
    match ← begin store producer.endpoint call with
    | .ok started => return .ok (.admission started)
    | .error (.start cause) => return .error cause
    | .error .notDispatched =>
      unless ← producer.observeTerminal do
        throw (IO.userError "The evaluator grant has no eligible dispatch or terminal observation")
      return .ok .observed
    | .error _ => throw (IO.userError "No matching admission of the reserved evaluation was confirmed")
  | _ => throw (IO.userError "The evaluator slot belongs to a different retained operation")

/-- The single-evaluator session needs only permission to read an existing
journal. Shard observers keep the distinction via `openJournal`. -/
def Producer.start (producer : Producer) : IO (Except Grpc.Start.Error Profiles.Admission) := do
  return (← producer.openJournal).map fun
    | .admission answer => answer
    | .observed => .existing

end Hydra.Web.Jobsets.EvaluationAdmission
