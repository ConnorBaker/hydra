import Lean.Meta.Basic
import Hydra.Protocol.WorkerControl.Exchange
import Hydra.Agent.ExecutionAuthority.Caches
import Hydra.Agent.ExecutionAuthority.Completion
import Hydra.Agent.ExecutionAuthority.Origin
import Hydra.Agent.ExecutionAuthority.Retirement
import Hydra.Agent.ExecutionBoundary
import Hydra.Agent.NamedAuthority.Completion
import Hydra.Agent.SupervisedExecution
import Hydra.Controller.NamedRealizationConsumer
import Hydra.Controller.WorkerDispatch.Projected

/- Check the full closure, including private dependencies. The session,
worker and observation proofs share launch and journal interfaces. A
deployment imports its chosen execution, storage and RPC adapters. -/
open Lean

run_meta do
  let loaded := (← getEnv).header.moduleNames
  let adapters := [`Hydra.Agent, `Hydra.Agent.Recovery, `Hydra.Agent.ReservationScope,
    `Hydra.Completion.Sql]
  let providers := [`Hydra.Store.Nix, `Hydra.Evaluator.Iets, `Grpc, `Proto]
  let found := loaded.filter fun name =>
    adapters.contains name || providers.any (·.isPrefixOf name) ||
      ((`Hydra).isPrefixOf name &&
        ["SQLite", "Postgres", "Grpc"].any (name.toString.contains ·))
  unless found.isEmpty do
    throwError "Worker interfaces imported deployment adapters: {found}"
