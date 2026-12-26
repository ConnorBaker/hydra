module

import HydraFoundationIo.ServiceCli
import HydraPlanningFiles.RecordingForecast
import HydraPlanningFiles.PhaseTelemetry
import HydraPlanning.RecordingForecast.Coverage

open Cli Hydra.ServiceCli Hydra.Scheduler.PhaseTelemetry
open Lean

private def runForecast (p : Parsed) : IO UInt32 := do
  let file := p.positionalArg! "config" |>.as! System.FilePath
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let coverage ← IO.ofExcept (Hydra.Scheduler.RecordingForecast.Coverage.parse json)
  if (← IO.ofExcept json.getObj?).contains "recordings" then
    let config ← IO.ofExcept (fromJson? json)
    let report ← Hydra.Scheduler.RecordingForecast.generate config
    if let some mode := coverage then
      IO.ofExcept ((report.checkCoverage mode).mapError (·.message))
    IO.println (toJson report).compress
    return 0
  if coverage.isSome then throw (IO.userError "coverage requires recordings")
  let config : Config ← IO.ofExcept (fromJson? json)
  let sqlite := config.sqlite.or ((← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
  IO.println (toJson (← generate sqlite config)).compress
  return 0

private def cmd : Cmd := `[Cli|
  "hydra-phase-forecast" VIA runForecast;
  "Generate a scheduling phase forecast from telemetry or recordings."

  ARGS:
    config : System.FilePath; "Path to JSON forecast configuration."
]

public def main (args : List String) : IO UInt32 :=
  runWithCleanup (pure ()) cmd args
