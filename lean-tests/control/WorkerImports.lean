import Lean.Meta.Basic
import HydraWorkerSession.Protocol.WorkerControl.Exchange
import HydraWorkerLaws.ExecutionAuthority.Caches
import HydraWorker.ExecutionAuthority.Completion
import HydraWorkerLaws.ExecutionAuthority.Launch
import HydraWorkerLaws.ExecutionAuthority.Settlement
import HydraWorker.NamedAuthority.Completion
import HydraWorkerLaws.SupervisedExecution
import HydraQueue.NamedRealizationConsumer
import HydraQueueLaws.WorkerDispatch.Projected
import HydraWorkerLaws.ExecutionAuthority.Observation
import HydraWorkerLaws.Protocol.NamedAuthority

/- Check the full closure, including private dependencies. The session,
worker and observation proofs share launch and journal interfaces. A
deployment imports its chosen execution, storage and RPC adapters. -/
open Lean

run_meta do
  let loaded := (← getEnv).header.moduleNames
  let providers := [`HydraSql, `HydraWorkerRecoverySQLite, `HydraNix, `HydraStore,
    `HydraWorkerFilesystem, `HydraWorkerRpc, `HydraNixExecution, `Grpc, `Proto]
  let found := loaded.filter fun name =>
    providers.any (·.isPrefixOf name) ||
      (name.getRoot.toString.startsWith "Hydra" &&
        ["SQLite", "Postgres", "Grpc"].any (name.toString.contains ·))
  unless found.isEmpty do
    throwError "Worker interfaces imported deployment adapters: {found}"
