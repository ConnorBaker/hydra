module

public import HydraPlanning.Planning.LocalityFile
import HydraPlanning.Locality
import HydraPlanning.ForecastGuard
import Lean.Data.Json

namespace Hydra.Controller.Planning.LocalityFile

open Hydra.Scheduler Hydra.Completion Lean

/-- Attempt one cheaper placement of the incumbent work. Check lineage and
the half-open UTC validity interval around the comparison. The estimates
are advisory and never replace the charges presented to admission. -/
public def refineWithInput (input : Option InputReader) (clock : IO Nat) (file : System.FilePath)
    (lineage : Option LedgerLineage) (pool : String) (planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement UInt64 UInt64 String := fun offers incumbent => do
  if incumbent.selected.isEmpty then return .disabled
  let some authority := lineage | return .unavailable
  try
    authority.verify
    let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let .ok (validity, estimate) := read input raw authority pool offers | return .unavailable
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

/-- Compare a manifest of explicit operator costs without evaluator observations. -/
public def refine := refineWithInput none

end Hydra.Controller.Planning.LocalityFile
