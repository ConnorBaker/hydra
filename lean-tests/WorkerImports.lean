import Lean.Meta.Basic
import Hydra.Protocol.WorkerControl.Exchange
import Hydra.Agent.ExecutionAuthority.Caches
import Hydra.Controller.NamedRealizationConsumer
import Hydra.Controller.WorkerDispatch.Projected

/- The worker command session, cache observation and named consumer can
share the launch journal interface without loading a database adapter. -/
open Lean

run_meta do
  let loaded := (← getEnv).header.moduleNames
  let adapters := [`Hydra.Agent.Recovery, `Hydra.Agent.ReservationScope,
    `Hydra.Completion.Sql, `Hydra.Completion.SQLiteHistory, `Hydra.Completion.ResourceReservedSQLite,
    `Hydra.Controller.NamedRealizationConsumer.SQLite]
  let found := adapters.filter (loaded.contains ·)
  unless found.isEmpty do
    throwError "Worker interfaces imported database adapters: {found}"
