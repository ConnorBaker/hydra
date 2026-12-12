module

public import Hydra.Controller.Planning.RecordingFile
import Hydra.Scheduler.Locality
import Hydra.Scheduler.ForecastGuard
import Hydra.Usage.PhaseProfile
import Lean.Data.Json

/-! A protected operator manifest supplies estimated transfer bytes for
concrete first-grant calls. The operator bounds file access and identifies
the actual source and destination stores behind the observed machines.
Only the projected resource and charges go to the planner. -/

namespace Hydra.Controller.Planning.LocalityFile

open Hydra.Scheduler Hydra.Completion Lean

private structure Cost where
  machine : String
  kind : Hydra.Usage.PhaseProfile.Kind
  transferBytes : Nat
  deriving FromJson

private def read (raw : Json) (authority : LedgerLineage) (pool : String)
    (offers : Offers UInt64 UInt64 String) :
    Except String (ForecastGuard × Locality.Estimate) := do
  let validity ← ForecastGuard.parse raw
  let rows ← raw.getObjValAs? (Array Json) "offers"
  let calls ← rows.mapM (fromJson? (α := RecordingFile.Expected))
  unless (← raw.getObjValAs? String "domain") == authority.domain &&
      (← raw.getObjValAs? String "ledger") == authority.identity &&
      (← raw.getObjValAs? String "pool") == pool &&
      validity.snapshotId == some offers.snapshot.id && validity.validUntilMs.isSome &&
      RecordingFile.matchesCalls offers calls do throw "unmatched transfer estimates"
  let mut costs : Std.HashMap (String × String) Cost := {}
  for call in calls, row in rows do
    let key := (call.request, call.alternative)
    if costs.contains key then throw "duplicate transfer estimate"
    costs := costs.insert key (← fromJson? row)
  return (validity, fun choice => do
    let cost ← costs[(choice.requestId, choice.alternative.id)]?
    let kind : Hydra.Usage.PhaseProfile.Kind := match choice.kind with
      | .evaluation => .evaluation
      | .realization => .realization
    guard (cost.machine == choice.alternative.machine && cost.kind == kind)
    return cost.transferBytes)

/-- Attempt one cheaper placement of the incumbent work. Check lineage and
the half-open UTC validity interval around the comparison. The estimates
are advisory and never replace the charges presented to admission. -/
public def refine (clock : IO Nat) (file : System.FilePath) (lineage : Option LedgerLineage)
    (pool : String) (planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement UInt64 UInt64 String := fun offers incumbent => do
  if incumbent.selected.isEmpty then return .disabled
  let some authority := lineage | return .unavailable
  try
    authority.verify
    let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let .ok (validity, estimate) := read raw authority pool offers | return .unavailable
    let some forecast := Locality.forecast estimate incumbent | return .unavailable
    match prepared : PhaseAdvice.prepare offers.snapshot incumbent forecast with
    | .error _ => return .unavailable
    | .ok comparison =>
      let some projected := comparison.projection | return .unavailable
      let valid := validity.accepts offers.snapshot.id
      let before ← clock
      unless valid before do return .unavailable
      let reply ← planner projected
      authority.verify
      let after ← clock
      unless before ≤ after && valid after do return .unavailable
      return Locality.prefer estimate (.compared comparison ⟨forecast, prepared⟩ reply.toOption)
  catch _ => return .unavailable

end Hydra.Controller.Planning.LocalityFile
