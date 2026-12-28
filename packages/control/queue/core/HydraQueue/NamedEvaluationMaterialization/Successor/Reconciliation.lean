module

/-! One registered token. An existing selection takes precedence over
liveness. Only automatic polling requests settlement after delivery. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

/-- A superseded original is neither ordinary progress nor an ordinary refusal.
Only the standalone coordinator uses its authenticated observations locally. -/
public inductive Original (Witness : Type) where
  | observed (confirmed : Bool)
  | transferred (winner : Witness)

/-- Passive delivery may mirror that transfer's holds. Automatic settlement
must rediscover the transfer; the old observation is not release evidence. -/
public inductive FollowUp (Transfer : Type) : Bool → Type where
  | mirror (transfer : Transfer) : FollowUp Transfer false
  | settle : FollowUp Transfer true

/-- Operations on one authenticated history in an arbitrary effect monad. -/
public structure Ops (m : Type → Type) (Transfer : Type) (autoSettle : Bool) where
  /-- Confirm absence or recover an exact transfer. Uncertain reads must fail. -/
  discover : m (Option Transfer)
  /-- Look for a durable selection, including completed delivery. -/
  selected : Transfer → m Bool
  /-- Eligibility for a fresh dispatch check. -/
  active : Transfer → Bool
  /-- Recheck dispatch and accept one continuation on the existing grant. -/
  accept : Transfer → m Bool
  /-- Complete or recheck the exact committed child. -/
  repair : Transfer → m Unit
  /-- Interpret only the action authorized by this roster's policy. -/
  afterDelivery : FollowUp Transfer autoSettle → m Unit

variable {m : Type → Type} [Monad m] {automatic : Bool}

/-- Selection repair precedes any policy-specific action. -/
@[expose] public def Ops.complete (a : Ops m α automatic) (d : α) : m Unit := do
  a.repair d
  a.afterDelivery (match automatic with | false => .mirror d | true => .settle)

/-- Only confirmed absence reaches the supplied continuation. -/
@[expose] public def run (a : Ops m α automatic) (absent : m Bool) : m Bool := do
  let some d ← a.discover | return ← absent
  unless ← a.selected d do
    unless a.active d do return false
    unless ← a.accept d do return false
  a.complete d
  return true

/-- On a late transfer repeat the same pinned discovery once. Absence on
that second read cannot re-enter ordinary admission or local release. -/
@[expose] public def poll (a : Ops IO α automatic) (original : IO (Original β)) : IO Bool :=
  run a do
    match ← original with
    | .observed b => return b
    | .transferred _ => run a (throw (IO.userError "missing grouped successor transfer"))

end Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation
