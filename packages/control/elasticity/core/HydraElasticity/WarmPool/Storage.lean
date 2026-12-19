module

public import HydraElasticity.WarmPool

/-! The scaler opens or inspects one configured fleet through a storage port. -/

namespace Hydra.Controller.WarmPool

/-- A claimant, its observed scaler epoch and demand at one ledger cut. -/
public abbrev Observation := UInt64 × Nat × Demand

/-- One acquisition. A failed turn can be retried only while this local
handle remains usable. This check does not establish current ownership. -/
public structure Scaler where
  /-- The epoch actually returned by enrollment. -/
  epoch : Nat
  /-- Gate commands and demand observations for that epoch. -/
  ledger : Ledger
  /-- Raise an error when a fresh enrollment is required. -/
  checkUsable : IO Unit := pure ()
  /-- Report one successful reconciliation for this claimant. Inspection,
  pressure sampling and ownership installation never report a turn. -/
  completed : UInt64 → IO Unit := fun _ => pure ()

/-- Connect one configured fleet to its reservation and launch-gate history.
Only opening a ledger acquires scaler ownership. A replacement must retain
the original mode, bindings, grant counts and held assignments. -/
public structure Storage where
  /-- Acquire an epoch; the returned commands check that epoch at effect time. -/
  openScaler : IO Scaler
  /-- Read the exact configured roster in order at one cut without mutation. -/
  inspect : IO (Array Observation)

end Hydra.Controller.WarmPool
