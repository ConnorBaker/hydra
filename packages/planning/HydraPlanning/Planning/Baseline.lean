module

public import HydraForecast.HeldLoad.Basic

/-! Populate the advisory grid from worker observations. The trusted
manifest specifies the meters and budgets independently of the samples.
The queue takes its cut only after reading history and samples.
Providers must maintain consistent clocks and disjoint, complete scopes. -/

namespace Hydra.Controller.Planning.Baseline

open Hydra.Scheduler Hydra.Usage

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

/-- Independent operator inputs for the worker. -/
public structure Policy where
  /-- Expected population and clock epoch. -/
  expected : HeldLoad.Meter
  /-- Maximum age of the first reading at the decision cut. -/
  maxAgeUsec : Nat
  /-- How far to carry forward the last observation. -/
  persistUsec : Nat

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

end Hydra.Controller.Planning.Baseline
