module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Lattice.Nat

/-!
# Resource accounting

Cost observations are evidence about a physical execution. An evaluation or
realization decision may cite several executions. Each cumulative counter has
one accounting scope, clock, and epoch. For example, one CPU counter may
cover an evaluator and its descendants, while a separate counter covers a
delegated realization. A reader supplies those bindings before interpreting
the readings. Replaying evidence does not introduce another execution.

Sum CPU increments over disjoint charges. Compose simultaneously sampled
memory gauges pointwise on disjoint accounting scopes before taking a peak.
Measured history can inform placement forecasts. A forecast does not witness
that a proposed assignment fits the current limits.
-/

namespace Hydra.EvaluationCost

variable {Time : Type*}

/-- CPU microseconds between two readings from the same cumulative counter
epoch. Missing, reversed, or decreasing readings do not establish a charge. -/
public def cpuDelta [LinearOrder Time] (reading : Time → Option ℕ) (start stop : Time) :
    Option ℕ := do
  let initial ← reading start
  let final ← reading stop
  if start ≤ stop ∧ initial ≤ final then some (final - initial) else none

/-- Total CPU microseconds of distinct physical charges. A charge describes
part of an execution rather than a delivery of its telemetry. -/
public def cpuTotal {Charge : Type*} (used : Charge → ℕ) (charges : Finset Charge) : ℕ :=
  ∑ charge ∈ charges, used charge

/-- Peak bytes at the supplied sample times for one accounting gauge. -/
public def sampledPeak (times : Finset Time) (bytes : Time → ℕ) : ℕ :=
  times.sup bytes

/-- A sampled peak requires a nonempty time set and one reading at each time. -/
public def observeSampledPeak (times : Finset Time) (reading : Time → Option ℕ) :
    Option ℕ :=
  if times.Nonempty ∧ ∀ time ∈ times, (reading time).isSome then
    some (sampledPeak times (fun time => (reading time).getD 0))
  else none

end Hydra.EvaluationCost
