module

public import HydraPlanning.RecordingForecast
public import HydraPlanning.Planning.RecordingFile
public import HydraPlanning.Planning.Measured
public import HydraPlanningFiles.RecordingForecast
public import HydraPlanningFiles.Planning.Baseline.File
import Lean.Data.Json

namespace Hydra.Controller.Planning.RecordingFile

open Hydra.Scheduler Hydra.Completion Lean

private def reportRefusal (log : String → BaseIO Unit) (reason : RecordingForecast.Refusal) :
    BaseIO Unit :=
  log s!"hydra-scheduler: {reason.message}"

/-- Read a protected manifest afresh for a checked first plan using a caller-supplied log sink. -/
public def refineWithLog (log : String → BaseIO Unit) (clock : IO Nat) (file : System.FilePath)
    (lineage : Option LedgerLineage) (pool : String)
    (planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement UInt64 UInt64 String := fun offers incumbent => do
  if incumbent.selected.isEmpty then return .disabled
  let some authority := lineage | return .unavailable
  try
    authority.verify
    let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let mode ← match RecordingForecast.Coverage.parse raw with
      | .ok mode => pure mode
      | .error reason =>
        log s!"hydra-scheduler: {reason}"
        return .unavailable
    let .ok calls := raw.getObjValAs? (Array Expected) "offers" | return .unavailable
    unless (raw.getObjValAs? String "domain").toOption == some authority.domain &&
        (raw.getObjValAs? String "ledger").toOption == some authority.identity &&
        (raw.getObjValAs? String "pool").toOption == some pool &&
        (raw.getObjValAs? String "snapshotId").toOption == some offers.snapshot.id &&
        (raw.getObjValAs? Nat "validUntilMs").isOk &&
        matchesCalls offers calls do return .unavailable
    let (feed, acquired) ← if (← IO.ofExcept raw.getObj?).contains "baseline" then do
        let report ← Baseline.generate clock raw
        pure (report, report.cutMs)
      else do
        let config ← IO.ofExcept (fromJson? raw)
        let report ← RecordingForecast.generate config
        pure (report, ← clock)
    let observer := if mode.isSome then reportRefusal log else fun _ => pure ()
    Measured.compareCovered (mode.getD .common) observer clock authority planner offers.snapshot
      incumbent feed acquired
  catch _ => return .unavailable

/-- Read a protected manifest afresh for a checked first plan. Require
a scoped, expiring forecast. The report checks worker and work kind and
the comparison needs all alternatives of every selected request. -/
@[expose] public def refine (clock : IO Nat) (file : System.FilePath) (lineage : Option LedgerLineage)
    (pool : String) (planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement UInt64 UInt64 String :=
  refineWithLog (fun message => discard <| (IO.eprintln message).toBaseIO) clock file lineage pool planner

end Hydra.Controller.Planning.RecordingFile
