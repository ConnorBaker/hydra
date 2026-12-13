import Lean.Meta.Basic
import HydraWorker.Protocol.WorkerControl.Exchange
import HydraWorkerLaws.ExecutionAuthority.Caches
import HydraWorker.ExecutionAuthority.Completion
import HydraWorkerLaws.ExecutionAuthority.Origin
import HydraWorkerLaws.ExecutionAuthority.Retirement
import HydraWorker.ExecutionBoundary
import HydraWorker.NamedAuthority.Completion
import HydraWorkerLaws.SupervisedExecution
import HydraQueue.NamedRealizationConsumer
import HydraQueue.WorkerDispatch.Projected

/- Check the full closure, including private dependencies. The session,
worker and observation proofs share launch and journal interfaces. A
deployment imports its chosen execution, storage and RPC adapters. -/
open Lean

run_meta do
  let loaded := (← getEnv).header.moduleNames
  let adapters := [`HydraWorker.Agent, `HydraWorker.Recovery, `HydraWorker.ReservationScope,
    `HydraSql.Sql]
  let providers := [`HydraNix.Nix, `HydraNix.Iets, `HydraWorkerRpc, `HydraNixExecution, `Grpc, `Proto]
  let found := loaded.filter fun name =>
    adapters.contains name || providers.any (·.isPrefixOf name) ||
      (name.getRoot.toString.startsWith "Hydra" &&
        ["SQLite", "Postgres", "Grpc"].any (name.toString.contains ·))
  unless found.isEmpty do
    throwError "Worker interfaces imported deployment adapters: {found}"
