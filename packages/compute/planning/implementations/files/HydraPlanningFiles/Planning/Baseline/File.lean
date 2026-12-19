module

public import HydraPlanning.HeldLoad
public import HydraPlanning.Planning.Baseline.Json
import HydraPlanningFiles.RecordingForecast

/-! Load protected histories and worker samples before taking a common decision cut. -/

namespace Hydra.Controller.Planning.Baseline

open Hydra.Scheduler Hydra.Usage Lean

private structure Input where
  bindings : Array FilePolicy
  budgets : Array HeldLoad.Budget
  slotUsec : Nat
  slots : Nat
  deriving FromJson

private structure Manifest where
  baseline : Input
  history : String
  recordings : Array System.FilePath
  offers : Array RecordingForecast.Offer
  snapshotId : String
  validUntilMs : Nat
  deriving FromJson

/-- Load each pair and every configured history before taking the common
decision cut. The cut doubles as grid origin. No file supplies held values.
HeldLoad checks interval identity, age, horizon and measurement basis. -/
public def generate (clock : IO Nat) (raw : Json) : IO RecordingForecast.Report := do
  let fields ← IO.ofExcept raw.getObj?
  if ["grid", "originMs", "cutMs", "profiles", "database", "sqlite", "assumeFinished"].any
      fields.contains then throw (IO.userError "metered inputs require an acquisition-time grid")
  let some baseline := fields.get? "baseline"
    | throw (IO.userError "property not found: baseline")
  let options ← IO.ofExcept baseline.getObj?
  if ["originMs", "cutMs", "series", "held"].any options.contains ||
      (options.get? "clock").any (· != toJson PhaseProfile.Clock.elapsed) then
    throw (IO.userError "a measured baseline requires the elapsed clock and derived held values")
  for budget in ← IO.ofExcept (baseline.getObjValAs? (Array Json) "budgets") do
    if (← IO.ofExcept budget.getObj?).contains "held" then
      throw (IO.userError "metered budgets cannot supply held values")
  let manifest : Manifest ← IO.ofExcept (fromJson? raw)
  let input := manifest.baseline
  let history ← RecordingForecast.readHistory manifest.recordings
  let pairs : Array Pair ← input.bindings.mapM fun policy => do
    IO.ofExcept (Json.parse (← IO.FS.readFile policy.sample) >>= fromJson?)
  let cut ← clock
  let mut bindings := #[]
  let mut samples := #[]
  for policy in input.bindings, pair in pairs do
    let some binding := bindAt cut policy.toPolicy pair | throw (IO.userError "incompatible worker observation")
    bindings := bindings.push binding
    samples := samples.push (⟨pair.meter, pair.first, pair.last⟩ : HeldLoad.Sample)
  let plan := (⟨manifest.snapshotId, cut, cut, manifest.validUntilMs, bindings⟩ : HeldLoad.Plan)
  IO.ofExcept (HeldLoad.project
    ⟨manifest.history, plan, input.slotUsec, input.slots, input.budgets, manifest.offers⟩
    samples history cut)

end Hydra.Controller.Planning.Baseline
