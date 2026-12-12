module

public import Hydra.Scheduler.HeldLoad

/-! Populate the advisory grid from worker observations. The trusted
manifest specifies the meters and budgets independently of the sample
files. The queue takes its cut only after reading history and samples.
Providers must maintain consistent clocks and disjoint, complete scopes. -/

namespace Hydra.Controller.Planning.Baseline

open Hydra.Scheduler Hydra.Usage Lean

deriving instance FromJson for PhaseSampler.Reading, HeldLoad.Meter, HeldLoad.Budget

/-- A worker's observation, including the UTC time of its final reading.
The provider warrants the elapsed-to-UTC map at millisecond precision. -/
public structure Pair where
  /-- Actual population and clock epoch. -/
  meter : HeldLoad.Meter
  /-- Beginning of the measured interval. -/
  first : PhaseSampler.Reading
  /-- Final cumulative CPU and gauge readings. -/
  last : PhaseSampler.Reading
  /-- UTC milliseconds corresponding to the final elapsed reading. -/
  lastAtMs : Nat
  deriving FromJson

/-- Independent operator inputs for the worker. -/
public structure Policy where
  /-- Expected population and clock epoch. -/
  expected : HeldLoad.Meter
  /-- Maximum age of the first reading at the decision cut. -/
  maxAgeUsec : Nat
  /-- How far to carry forward the last observation. -/
  persistUsec : Nat
  /-- Protected file containing one worker's pair. -/
  sample : System.FilePath
  deriving FromJson

/-- Bind before joining across workers. Translate the queue cut to the
meter's elapsed clock without clamping a future observation to zero age. -/
public def bindAt (cutMs : Nat) (policy : Policy) (pair : Pair) : Option HeldLoad.Binding :=
  if pair.meter = policy.expected ∧ pair.lastAtMs ≤ cutMs then
    some ⟨policy.expected, pair.last.clockUsec + (cutMs - pair.lastAtMs) * 1000,
      policy.maxAgeUsec, policy.persistUsec⟩
  else none

/-- For an ordered pair and a grid starting at the cut, transmission
delay consumes both the observation age budget and the prediction horizon.
The slot end is measured in microseconds from the cut. Population coverage,
counter continuity and the truth of the provider timestamp remain external. -/
public theorem bindAt_window_iff (cutMs slotEnd : Nat) (policy : Policy) (pair : Pair)
    (ordered : pair.first.clockUsec < pair.last.clockUsec) :
    (∃ b, bindAt cutMs policy pair = some b ∧
      b.cutUsec ≤ pair.first.clockUsec + b.maxAgeUsec ∧
      b.cutUsec + slotEnd ≤ pair.last.clockUsec + b.persistUsec) ↔
      pair.meter = policy.expected ∧ pair.lastAtMs ≤ cutMs ∧
      pair.last.clockUsec - pair.first.clockUsec + (cutMs - pair.lastAtMs) * 1000 ≤ policy.maxAgeUsec ∧
      (cutMs - pair.lastAtMs) * 1000 + slotEnd ≤ policy.persistUsec := by
  unfold bindAt
  split
  · rename_i h
    simp [h.1, h.2]
    omega
  · rename_i h
    constructor
    · rintro ⟨_, impossible, _⟩
      cases impossible
    · exact fun good => (h ⟨good.1, good.2.1⟩).elim

private structure Input where
  bindings : Array Policy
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
  let baseline ← IO.ofExcept (raw.getObjVal? "baseline")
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
    let some binding := bindAt cut policy pair | throw (IO.userError "incompatible worker observation")
    bindings := bindings.push binding
    samples := samples.push (⟨pair.meter, pair.first, pair.last⟩ : HeldLoad.Sample)
  let plan := (⟨manifest.snapshotId, cut, cut, manifest.validUntilMs, bindings⟩ : HeldLoad.Plan)
  IO.ofExcept (HeldLoad.project
    ⟨manifest.history, plan, input.slotUsec, input.slots, input.budgets, manifest.offers⟩
    samples history cut)

end Hydra.Controller.Planning.Baseline
