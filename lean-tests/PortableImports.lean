import Lean.Meta.Basic
import HydraQueueSQLite.DurableQueue
import HydraAdmission.RemoteEvaluationWork
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraEvaluation.PhaseTelemetry
import HydraEvaluation.Profiles
import HydraEvaluation.Usage
import HydraForecast.HeldLoad
import HydraForecastProfiles.PhaseTelemetry
import HydraForecast.RecordingForecast

/- Check the full import closure, including private dependencies. Importing
the Hydra umbrella here would also load the concrete execution adapters. -/
open Lean

run_meta do
  let loaded := (← getEnv).header.moduleNames
  let found := loaded.filter fun name =>
    name.getRoot == `HydraMeteringLinux || name.getRoot == `HydraMeteringDarwin ||
      name.getRoot == `HydraEvaluationLinux ||
      name == `HydraNixExecution.NixExecutionBoundary
  unless found.isEmpty do
    throwError "Portable modules imported platform adapters: {found}"
