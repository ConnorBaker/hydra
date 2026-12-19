module

public import HydraMetering.PhaseSampler
public import HydraMetering.EvaluationCost
import all HydraMetering.PhaseSampler

/-!
Which totals do consecutive sampler observations justify? Fix one execution,
meter scope and clock. A chain retains every reading and the corresponding
point returned by the sampler. Its endpoints delimit the observed prefix.
Attribution and fidelity of the provider are external premises.
-/

namespace Hydra.Usage.PhaseAccounting

open PhaseSampler PhaseProfile

/-- The sampler advanced from the initial reading through the entire tail
to the final reading, producing precisely these points in order. -/
public inductive Chain : Reading → List Reading → List Point → Reading → Prop where
  /-- A single reading supplies no interval. -/
  | nil (first) : Chain first [] [] first
  /-- The second reading starts the rest of the chain. -/
  | cons {first next last tail point points} (step : interval first next = some point)
      (rest : Chain next tail points last) : Chain first (next :: tail) (point :: points) last

variable {first next last : Reading} {tail : List Reading} {points : List Point}

/-- Adjacent readings have present, nondecreasing cumulative CPU counters. -/
public def Advances (a b : Reading) : Prop :=
  ∃ start delta, a.cpuUsec = some start ∧ b.cpuUsec = some (start + delta)

private def charges (ps : List Point) : Option Nat :=
  (ps.mapM Point.cpuUsec).map List.sum

/-- Total of observed CPU charges. One unavailable charge invalidates the
total, and a recording with no intervals supplies no measurement. -/
public def cpuTotal : List Point → Option Nat
  | [] => none
  | p :: ps => charges (p :: ps)

end Hydra.Usage.PhaseAccounting
