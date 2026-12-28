module

public import HydraPlanning.RecordingForecast
import Std.Time

namespace Hydra.Scheduler.RecordingForecast

open Lean Hydra.Usage PhaseRecording

/-- Load the original recording files without changing their reference events. -/
public def readHistory (files : Array System.FilePath) : IO (Array Recording) :=
  files.mapM fun path => do IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)

/-- Read every configured envelope before selecting a unique citation.
Acquisition records today's read independently of the replay cut. -/
public def generate (config : Config) : IO Report := do
  IO.ofExcept config.check
  let history ← readHistory config.recordings
  let acquiredAtMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  IO.ofExcept (project config (byCitation history) acquiredAtMs)

end Hydra.Scheduler.RecordingForecast
