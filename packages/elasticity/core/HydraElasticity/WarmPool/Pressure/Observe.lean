module

public import HydraElasticity.WarmPool.Pressure
import Std.Time

/-! Read pressure evidence from a supplied source and the demand ledger. -/

namespace Hydra.Controller.WarmPool

open Lean

private def utcMs : IO (Option Nat) := do
  let .ok stamp ← Std.Time.Timestamp.now.toBaseIO | return none
  let .ofNat ms := stamp.toMillisecondsSinceUnixEpoch.val | return none
  return some ms

/-- Read one optional reason to prewarm. Only readings newer than the
controller startup time are eligible. Keep the previous elapsed watermark
when the sample, source observation or clock is unavailable. -/
public def checkPressure (ledger : Ledger) (read : IO (Option Planning.Baseline.Pair))
    (rule : Pressure.Rule) (worker : Worker)
    (started : Option Nat) (seen : Nat) : IO (Nat × Option Nat) := do
  let noneAvailable : Nat × Option Nat := (seen, none)
  let some start := started | return noneAvailable
  let acquire : IO (Nat × Option Nat) := do
    let some pair ← read | return noneAvailable
    unless pair.lastAtMs > start do return noneAvailable
    let source ← ledger.observe rule.source
    let some cut ← utcMs | return noneAvailable
    return Pressure.evaluate rule worker source pair cut seen
  try acquire catch _ => pure noneAvailable

end Hydra.Controller.WarmPool
