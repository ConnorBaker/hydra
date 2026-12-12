module

public import Hydra.Controller.WarmPool.Pressure

/-! A relay preserves the meter's original timestamps. Its retained file
is also the replay boundary for subsequent reads, even after expiry. -/

namespace Hydra.Controller.Planning.Baseline.Relay

open Hydra.Controller.WarmPool

/-- A usable CPU interval for the configured population. Zero is a reading. -/
@[expose] public def compatible (policy : Policy) (pair : Pair) : Bool :=
  pair.meter == policy.expected && Pressure.identified pair.meter &&
    pair.first.incarnation == pair.meter.incarnation && (Pressure.rate pair).isSome

/-- Check both endpoints against the publication cut. The previous report
need not be fresh. A newer wall-clock stamp cannot revive an elapsed reading. -/
@[expose] public def accepts (policy : Policy) (previous : Option Pair)
    (pair : Pair) (cutMs : Nat) : Bool :=
  match bindAt cutMs policy pair with
  | none => false
  | some binding =>
    compatible policy pair &&
      binding.cutUsec ≤ pair.first.clockUsec + binding.maxAgeUsec &&
      binding.cutUsec ≤ pair.last.clockUsec + binding.persistUsec &&
      previous.all fun old =>
        old.meter == pair.meter && old.last.clockUsec < pair.last.clockUsec &&
          old.lastAtMs ≤ pair.lastAtMs

end Hydra.Controller.Planning.Baseline.Relay
