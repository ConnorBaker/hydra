import Lean.Meta.Basic
import HydraQueueSQLite.DurableQueue
import HydraAdmission.RemoteEvaluationWork
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraEvaluation.PhaseTelemetry
import HydraEvaluationNixCache.Profiles
import HydraEvaluation.Usage
import HydraPlanning.HeldLoad
import HydraPlanningFiles.PhaseTelemetry
import HydraPlanningFiles.RecordingForecast
import HydraEvaluationNixCacheLaws.Profiles

/- Check the full import closure, including private dependencies. Importing
the Hydra umbrella here would also load the concrete execution adapters. -/
open Lean

run_meta do
  let loaded := (← getEnv).header.moduleNames
  let found := loaded.filter fun name =>
    name.getRoot == `HydraMeteringLinux || name.getRoot == `HydraMeteringDarwin ||
      name.getRoot == `HydraEvaluationLinux ||
      name == `HydraNixExecutionRecovery.Boundary
  unless found.isEmpty do
    throwError "Portable modules imported platform adapters: {found}"
