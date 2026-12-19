module

public import HydraElasticity.WarmPool.Pressure
import Std.Time

/-! Read pressure evidence from a supplied source and the demand ledger. -/

namespace Hydra.Controller.WarmPool

open Lean

public def utcMs : IO (Option Nat) := OptionT.run do
  let stamp ← OptionT.mk (Except.toOption <$> Std.Time.Timestamp.now.toBaseIO)
  let .ofNat ms := stamp.toMillisecondsSinceUnixEpoch.val | failure
  return ms

/-- Read one optional reason to prewarm. Only readings newer than the
controller startup time are eligible. Keep the previous elapsed watermark
when the sample, source observation or clock is unavailable. -/
public def checkPressure (ledger : Ledger) (read : IO (Option Planning.Baseline.Pair))
    (rule : Pressure.Rule) (worker : Worker)
    (started : Option Nat) (seen : Nat) : IO (Nat × Option Nat) := do
  let noneAvailable : Nat × Option Nat := (seen, none)
  let acquire : OptionT IO (Nat × Option Nat) := do
    let start ← OptionT.mk (pure started)
    let pair ← OptionT.mk read
    guard (pair.lastAtMs > start)
    let source ← OptionT.lift (ledger.observe rule.source)
    let cut ← OptionT.mk utcMs
    return Pressure.evaluate rule worker source pair cut seen
  try (·.getD noneAvailable) <$> acquire.run catch _ => pure noneAvailable

end Hydra.Controller.WarmPool
