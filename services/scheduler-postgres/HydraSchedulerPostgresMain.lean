import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.Evidence
import HydraCompletionPostgres.ResourceReserved
import HydraNixExecution.LaunchScope
import HydraNixExecution.NativeResult
import HydraQueue.NamedRealizationConsumer.Route
import HydraQueuePostgres.NamedRealizationConsumer.Round
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorkerRpc.WorkerDispatch.Grpc

/-! Visit one page on preconfigured fixed authorities. Configuration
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

private def usage := "usage: hydra-scheduler-postgres execute-realizations CONFIG --once"

def main : List String → IO UInt32
  | [_, _, _, "--help"] | [_, _, _, "-h"] => IO.println usage *> pure 0
  | [psql, nix, nixStore, "execute-realizations", file, "--once"] => do
    let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
    run config psql nix nixStore
    return 0
  | _ => throw (IO.userError usage)
