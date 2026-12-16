module

public import HydraPlanning.Planning.RecordingFile
import HydraForecast.Locality
import HydraForecast.ForecastGuard
import HydraMetering.PhaseProfile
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
  deriving FromJson

/-- Measurement interval on the operator's UTC clock and observed NAR bytes. -/
public structure InputCost where
  /-- Inclusive observation start in Unix milliseconds. -/
  startedMs : Nat
  /-- Inclusive observation end in Unix milliseconds. -/
  finishedMs : Nat
  /-- Missing logical bytes, including an explicit zero on a warm store. -/
  transferBytes : Nat

/-- Check an evaluator observation against the exact local grant descriptor. -/
public abbrev InputReader := String → Json → Except String InputCost

private def read (input : Option InputReader) (raw : Json) (authority : LedgerLineage) (pool : String)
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
  let some origin := validity.originMs | throw "missing locality origin"
  let mut ready := origin
  let mut costs : Std.HashMap (String × String) (Cost × Nat) := {}
  for call in calls, row in rows do
    let key := (call.request, call.alternative)
    if costs.contains key then throw "duplicate transfer estimate"
    let cost : Cost ← fromJson? row
    let fields ← row.getObj?
    let bytes ← match fields.get? "evaluationInput", fields.get? "transferBytes" with
      | none, some value => fromJson? (α := Nat) value
      | some value, none => do
        let some resolve := input | throw "no evaluator input reader"
        unless cost.kind == .evaluation do throw "expected evaluation input"
        let observed ← resolve call.descriptor value
        unless origin ≤ observed.startedMs && observed.startedMs ≤ observed.finishedMs do
          throw "evaluation input outside forecast window"
        ready := max ready observed.finishedMs
        pure observed.transferBytes
      | _, _ => throw "expected exactly one locality cost"
    costs := costs.insert key (cost, bytes)
  return ({ validity with originMs := some ready }, fun choice => do
    let (cost, bytes) ← costs[(choice.requestId, choice.alternative.id)]?
    let kind : Hydra.Usage.PhaseProfile.Kind := match choice.kind with
      | .evaluation => .evaluation
      | .realization => .realization
    guard (cost.machine == choice.alternative.machine && cost.kind == kind)
    return bytes)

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
