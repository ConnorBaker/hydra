import Lean.Meta.Basic
import Hydra.Controller.DurableQueue
import Hydra.Controller.RemoteEvaluationWork
import Hydra.Controller.RemoteEvaluationWork.Quiescence
import Hydra.Evaluator.PhaseTelemetry
import Hydra.Evaluator.Profiles
import Hydra.Scheduler.HeldLoad
import Hydra.Scheduler.PhaseTelemetry
import Hydra.Scheduler.RecordingForecast

/- Check the full import closure, including private dependencies. Importing
the Hydra umbrella here would also load the concrete execution adapters. -/
open Lean

run_meta do
  let loaded := (← getEnv).header.moduleNames
  let adapters := [`Hydra.Usage.CgroupV2, `Hydra.Usage.SystemdTelemetry,
    `Hydra.Evaluator.ManagedIets, `Hydra.Evaluator.ManagedIets.Telemetry,
    `Hydra.Agent.NixExecutionBoundary]
  let found := adapters.filter (loaded.contains ·)
  unless found.isEmpty do
    throwError "Portable modules imported platform adapters: {found}"
