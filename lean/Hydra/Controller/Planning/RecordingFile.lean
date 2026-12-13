module

public import Hydra.Controller.Planning.Measured
import Hydra.Controller.Planning.Baseline
import Lean.Data.Json

/-! Bind a trusted recording forecast configuration to local grants before
reading historical profiles. The planner sees only the projected snapshot.
The manifest and recording paths must be protected and bounded by the
operator. Clock alignment, history provenance and baselines are external. -/

namespace Hydra.Controller.Planning.RecordingFile

open Hydra.Scheduler Hydra.Completion Lean

/-- Additional local fields on each recording offer. The request names
the generation. The descriptor includes any named capacity binding. -/
public structure Expected where
  /-- Queue request ID. -/
  request : String
  /-- Alternative within the request. -/
  alternative : String
  /-- Canonical decimal operation ID. -/
  operation : String
  /-- Canonical decimal claimant ID. -/
  claimant : String
  /-- Original first-grant descriptor, before planning. -/
  descriptor : String
  deriving FromJson

/-- Check the manifest even on alternatives the first planner did not choose. -/
public def matchesCalls (capture : Offers UInt64 UInt64 String) (rows : Array Expected) : Bool :=
  rows.all fun row => (capture.callFor row.request row.alternative).any fun call =>
    call.val.request.expected.isNone && toString call.val.operation == row.operation &&
    toString call.val.request.claimant == row.claimant && call.val.request.descriptor == row.descriptor

/-- Every listed placement has exactly the recorded first-grant inputs in
this capture. Request and alternative lookup uses the original binding. -/
public theorem matchesCalls_iff (capture : Offers UInt64 UInt64 String) (rows : Array Expected) :
    matchesCalls capture rows = true ↔ ∀ row ∈ rows, ∃ call,
      capture.callFor row.request row.alternative = some call ∧
      call.val.request.expected = none ∧ toString call.val.operation = row.operation ∧
      toString call.val.request.claimant = row.claimant ∧ call.val.request.descriptor = row.descriptor := by
  rw [matchesCalls, Array.all_eq_true, Array.forall_mem_iff_forall_getElem]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  cases capture.callFor rows[i].request rows[i].alternative <;> simp [and_assoc]

private def reportRefusal (reason : RecordingForecast.Refusal) : BaseIO Unit := do
  discard <| (IO.eprintln s!"hydra-scheduler: {reason.message}").toBaseIO

/-- Read a protected manifest afresh for a checked first plan. Require
a scoped, expiring forecast. The report checks worker and work kind and
the comparison needs all alternatives of every selected request. -/
public def refine (clock : IO Nat) (file : System.FilePath) (lineage : Option LedgerLineage)
    (pool : String) (planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement UInt64 UInt64 String := fun offers incumbent => do
  if incumbent.selected.isEmpty then return .disabled
  let some authority := lineage | return .unavailable
  try
    authority.verify
    let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let mode ← match RecordingForecast.Coverage.parse raw with
      | .ok mode => pure mode
      | .error reason =>
        IO.eprintln s!"hydra-scheduler: {reason}"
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
    let observer := if mode.isSome then reportRefusal else fun _ => pure ()
    Measured.compareCovered (mode.getD .common) observer clock authority planner offers.snapshot
      incumbent feed acquired
  catch _ => return .unavailable

end Hydra.Controller.Planning.RecordingFile
