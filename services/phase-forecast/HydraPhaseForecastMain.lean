import HydraForecastProfiles.PhaseTelemetry
import HydraForecast.RecordingForecast.Coverage

open Hydra.Scheduler.PhaseTelemetry
open Lean

private def run (file : String) : IO UInt32 := do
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

private def usage := "usage: hydra-phase-forecast CONFIG"

def main : List String → IO UInt32
  | ["--help"] | ["-h"] => IO.println usage *> pure 0
  | [file] => run file
  | _ => throw (IO.userError usage)
