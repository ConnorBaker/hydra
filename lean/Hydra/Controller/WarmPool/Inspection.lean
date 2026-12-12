module

public import Hydra.Controller.WarmPool.Pressure

/-! Read-only observations for a warm worker. The provider read and the
ledger snapshot supplied by the caller may describe different instants. -/

namespace Hydra.Controller.WarmPool.Inspection

open Hydra.Controller.Planning

/-- The gate and the requested replica refer to the same serving lifetime. -/
@[expose] public def matched (d : Demand) (v : View) : Bool :=
  d.admitted.isSome && d.admitted == v.serving && v.desired

/-- A failed provider observation leaves readiness and agreement unknown. -/
public def observe (read : UInt64 → IO View) (worker : Worker) (d : Demand) :
    IO (Option (View × Bool)) := do
  try
    let view ← read worker.claimant
    pure (some (view, matched d view))
  catch _ => pure none

/-- Report a usable interval's measured rate and whether it would qualify
with no prior watermark. The live scaler has its own startup cut and
watermark. Its decision cannot be recovered from the sample alone. -/
public def pressure (rule : Pressure.Rule) (worker : Worker) (source : Demand)
    (pair : Baseline.Pair) (cut : Nat) : Option (Nat × Bool) := do
  let (seen, signal) := Pressure.evaluate rule worker source pair cut 0
  guard (seen > 0)
  return (← Pressure.rate pair, signal.isSome)

end Hydra.Controller.WarmPool.Inspection
