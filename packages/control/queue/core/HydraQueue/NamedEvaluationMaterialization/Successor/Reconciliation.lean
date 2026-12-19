module

/-! One registered token. An existing selection takes precedence over
liveness. The coordinator has no replacement grant or release callback. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

/-- Operations on one authenticated history. -/
public structure Actions (Transfer : Type) where
  /-- Confirm absence or recover an exact transfer. Uncertain reads must fail. -/
  discover : IO (Option Transfer)
  /-- Visit an original registration. -/
  ordinary : IO Bool
  /-- Look for a durable selection, including completed delivery. -/
  selected : Transfer → IO Bool
  /-- Eligibility for a fresh dispatch check. -/
  active : Transfer → Bool
  /-- Recheck dispatch and accept one continuation on the existing grant. -/
  accept : Transfer → IO Bool
  /-- Complete or recheck the exact committed child. -/
  repair : Transfer → IO Unit

/-- Only confirmed absence reaches ordinary processing. False means this
visit cannot confirm delivery. Failure propagates without fallback. -/
public def run (a : Actions α) : IO Bool := do
  let some d ← a.discover | return ← a.ordinary
  unless ← a.selected d do
    unless a.active d do return false
    unless ← a.accept d do return false
  a.repair d
  return true

end Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation
