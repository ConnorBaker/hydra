import HydraAdmission.AdmissionLoop
import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.Evidence
import HydraCompletionPostgres.ResourceReserved
import HydraDirectoryNamed.ExecutorDirectory
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed
import HydraNixExecution.LaunchScope
import HydraNixExecution.NativeResult
import HydraPlacement.Snapshot
import HydraQueue.NamedRealizationConsumer.Route
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgres.NamedRealizationConsumer.Round
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.WorkerDispatch.Grpc

/-! Visit existing holds or schedule one pass on preconfigured authorities. Configuration
selects the owner and its services, never an individual job or grant. -/

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Lean (FromJson Json fromJson?)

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
  unless r.valid && (Hydra.Transport.Grpc.ipv4Address? r.host).isSome do
    throw "expected an IPv4 worker endpoint with a valid port and positive deadline"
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
      c.evaluationScopes⟩, ⟨c.workerHistory, c.token, c.worker, c.route.claimant⟩, pool,
      c.policy nix nixStore, WorkerDispatch.ScopedTransport.viaGrpc
        (WorkerDispatch.ScopedTransport.endpointCall endpoint)⟩
  round.runOnce c.realizationBatch

-- A managed warm fleet has one named ledger, with independently pinned native
-- and wire histories. Never translate a claim into an ordinary slot here.
private structure WarmConfig where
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
  deriving FromJson

private structure AdmissionConfig where
  registry : Hydra.Sql.Postgres.ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  worker : String
  admissionBatch : Nat
  deriving FromJson

private def runWarm (c : WarmConfig) (psql nixStore : System.FilePath)
    (admission : Option AdmissionConfig) : IO Unit := do
  unless Hydra.Agent.LaunchDescriptor.validProfile c.profile do throw (IO.userError "invalid warm profile")
  -- Check the configured route here. The worker checks the derivation system at launch.
  let launch : Hydra.Agent.LaunchScope.Scope :=
    ⟨c.profile, ⟨nixStore, "local"⟩, ⟨nixStore, "local"⟩, "/nix/store", #[]⟩
  let r := c.route
  unless r.valid && (Hydra.Transport.Grpc.ipv4Address? r.host).isSome do
    throw (IO.userError "expected a managed warm IPv4 endpoint")
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩
  let fleet : WarmPool.Postgres.Config :=
    ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩
  let tx := (c.postgres.connection psql).transaction
  let managed ← WarmPool.Postgres.Managed.reopen tx fleet r.claimant
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let address : ExecutorDirectory.Address := ⟨r.host, r.port⟩
  -- The gate and directory are independent observations. The worker
  -- decides Start against the protected activation in its own transaction.
  let available : IO (LiveAdmission.Routes UInt64 UInt64 String) := do
    let some actor ← WarmPool.Postgres.Managed.admitted tx fleet r.claimant
      | throw (IO.userError "managed warm gate is closed")
    return (← directory.read).routes id fun role entry =>
      decide (role = .realization r.claimant ∧ entry.route = address ∧ entry.worker = actor)
  let owner : ManagedWarm.Owner := {
    writer := tx, pool := fleet.pool, limits := fleet.limits, store := managed.store
    claimant := r.claimant, scope := fleet.scope
    supports work := decide (Hydra.Agent.LaunchScope.acceptsRoute launch work)
    verify row := do
      unless (← available) row.call do
        throw (IO.userError "unconfirmed managed warm directory route")
    challenge := Hydra.Agent.Grpc.RouteCheck.client endpoint (fleet.route r.claimant)
    transport := WorkerDispatch.ScopedTransport.viaGrpc (WorkerDispatch.ScopedTransport.endpointCall endpoint)
    accept handle bytes := (Hydra.Agent.NativeResult.read handle bytes .named).isSome
  }
  let some config := admission | do
    let (active, completed) ← ManagedWarm.runOnce owner c.realizationBatch
    IO.println s!"managed warm realization visits: {active} active, {completed} evidenced"
    return
  let some pin := managed.store.lineage | throw (IO.userError "missing managed warm history")
  -- Refuse a missing or crossed held observer before admitting new work.
  discard <| DurableQueue.HeldRound.Postgres.Cursor.openSource tx
    ⟨ManagedWarm.role r.claimant, pin, fleet.pool, fleet.limits, .managedWarm⟩ c.realizationBatch
  let source := (config.registry.connection psql).transaction
  let roster : DurableQueue.PostgresAdmission.Identity.Config :=
    ⟨pin, ⟨config.evaluationOrigin, config.realizationOrigin⟩, fleet.pool, fleet.limits, #[]⟩
  let target : DurableQueue.PostgresAdmission.ManagedWarm.Target := {
    worker := config.worker, claimant := owner.claimant, supports := owner.supports, available
    attach guarded := do
      let pool ← WarmPool.Postgres.Managed.reopen guarded fleet r.claimant
      return (pool.store, pool.capacity) }
  let .stopped ← DurableQueue.PostgresAdmission.ManagedWarm.runOnce source tx roster target
      config.admissionBatch "managed-warm" (fun snapshot => pure snapshot.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause)
    | throw (IO.userError "interrupted managed warm admission")
  ManagedWarm.runPage owner c.realizationBatch
  IO.println "managed warm admission and held visit finished"

private def usage :=
  "usage: hydra-scheduler-postgres (execute-realizations | visit-managed-warm | schedule-managed-warm) CONFIG --once"

def main : List String → IO UInt32
  | [_, _, _, "--help"] | [_, _, _, "-h"] => IO.println usage *> pure 0
  | [psql, _, nixStore, "visit-managed-warm", file, "--once"] => do
    let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
    runWarm config psql nixStore none
    return 0
  | [psql, _, nixStore, "schedule-managed-warm", file, "--once"] => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    runWarm (← IO.ofExcept (fromJson? json)) psql nixStore (some (← IO.ofExcept (fromJson? json)))
    return 0
  | [psql, nix, nixStore, "execute-realizations", file, "--once"] => do
    let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
    run config psql nix nixStore
    return 0
  | _ => throw (IO.userError usage)
