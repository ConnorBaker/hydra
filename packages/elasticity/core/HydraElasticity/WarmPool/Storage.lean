module

public import HydraElasticity.WarmPool

/-! The scaler opens or inspects one configured fleet through a storage port. -/

namespace Hydra.Controller.WarmPool

/-- A claimant, its observed scaler epoch and demand at one ledger cut. -/
public abbrev Observation := UInt64 × Nat × Demand

/-- Connect one configured fleet to its reservation and launch-gate history.
Only opening a ledger acquires scaler ownership. A replacement must retain
the original mode, bindings, grant counts and held assignments. -/
public structure Storage where
  /-- Acquire an epoch; the returned commands check that epoch at effect time. -/
  openLedger : IO Ledger
  /-- Read the exact configured roster in order at one cut without mutation. -/
  inspect : IO (Array Observation)

end Hydra.Controller.WarmPool
