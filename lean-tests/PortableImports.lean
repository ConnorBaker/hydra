import Lean.Meta.Basic
import HydraQueue.DurableQueue
import HydraAdmission.RemoteEvaluationWork
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraEvaluation.PhaseTelemetry
import HydraEvaluation.Profiles
import HydraForecast.HeldLoad
import HydraForecast.PhaseTelemetry
import HydraForecast.RecordingForecast

/- Check the full import closure, including private dependencies. Importing
the Hydra umbrella here would also load the concrete execution adapters. -/
open Lean

run_meta do
  let loaded := (← getEnv).header.moduleNames
  let adapters := [`HydraMetering.CgroupV2, `HydraMetering.SystemdTelemetry,
    `HydraEvaluation.ManagedIets, `HydraEvaluation.ManagedIets.Telemetry,
    `HydraNixExecution.NixExecutionBoundary]
  let found := adapters.filter (loaded.contains ·)
  unless found.isEmpty do
    throwError "Portable modules imported platform adapters: {found}"
