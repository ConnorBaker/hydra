module

/-! One registered token. An existing selection takes precedence over
liveness. The coordinator has no replacement grant or release callback. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

/-- Operations on one authenticated history in an arbitrary effect monad. -/
public structure Ops (m : Type → Type) (Transfer : Type) where
  /-- Confirm absence or recover an exact transfer. Uncertain reads must fail. -/
  discover : m (Option Transfer)
  /-- Visit an original registration. -/
  ordinary : m Bool
  /-- Look for a durable selection, including completed delivery. -/
  selected : Transfer → m Bool
  /-- Eligibility for a fresh dispatch check. -/
  active : Transfer → Bool
  /-- Recheck dispatch and accept one continuation on the existing grant. -/
  accept : Transfer → m Bool
  /-- Complete or recheck the exact committed child. -/
  repair : Transfer → m Unit

/-- Translate every monadic callback in `Ops` along a natural transformation. -/
@[expose] public def Ops.map {m n : Type → Type} (f : ∀ {β}, m β → n β) (a : Ops m α) : Ops n α where
  discover := f a.discover
  ordinary := f a.ordinary
  selected := fun d => f (a.selected d)
  active := a.active
  accept := fun d => f (a.accept d)
  repair := fun d => f (a.repair d)

/-- Operations on one authenticated history. -/
public abbrev Actions (Transfer : Type) := Ops IO Transfer

/-- Only confirmed absence reaches ordinary processing. False means this
visit cannot confirm delivery. Failure propagates without fallback. -/
@[expose] public def runM {m : Type → Type} [Monad m] (a : Ops m α) : m Bool := do
  let some d ← a.discover | return ← a.ordinary
  unless ← a.selected d do
    unless a.active d do return false
    unless ← a.accept d do return false
  a.repair d
  return true

/-- Only confirmed absence reaches ordinary processing. False means this
visit cannot confirm delivery. Failure propagates without fallback. -/
@[expose] public def run (a : Actions α) : IO Bool :=
  runM a

end Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation
