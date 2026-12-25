module

/-! Shared assertion helpers for standalone Hydra Lean test fixtures. -/

public section

namespace Hydra.TestSupport

/-- Fail the test with `message` when `condition` is `false`. -/
def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do
    throw (IO.userError message)

/-- Fail the test with `message` when decidable proposition `condition` does not hold. -/
def requireProp (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do
    throw (IO.userError message)

/-- Alias for `require`. -/
abbrev check := require

/-- Alias for `require`. -/
abbrev expect := require

/-- Alias for `require` with `(message, condition)` argument order. -/
def checkMsg (message : String) (condition : Bool) : IO Unit :=
  require condition message

/-- Fail the test with a formatted mismatch when `actual != expected`. -/
def expectEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

/-- Fail the test with a formatted mismatch when `actual ≠ expected` (`DecidableEq`). -/
def expectDecEq {α : Type} [DecidableEq α] [Repr α] (label : String) (actual expected : α) :
    IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

/-- Fail the test when `result` is `Except.ok` instead of `Except.error`. -/
def rejectExcept {ε α : Type} (result : Except ε α)
    (message : String := "expected Except.error") : IO Unit := do
  match result with
  | .ok _ => throw (IO.userError message)
  | .error _ => pure ()

/-- Fail the test when `action` succeeds instead of throwing an `IO.Error`. -/
def reject {α : Type} (action : IO α) (message : String := "expected action to fail") : IO Unit := do
  match ← action.toBaseIO with
  | .ok _ => throw (IO.userError message)
  | .error _ => pure ()

/-- Alias for `reject`. -/
abbrev requireFailure := @reject

/-- Fail the test unless `action` throws an `IO.Error` satisfying `predicate`. -/
def rejectWith {α : Type} (action : IO α) (predicate : IO.Error → Bool) (message : String) :
    IO Unit := do
  match ← action.toBaseIO with
  | .ok _ => throw (IO.userError message)
  | .error cause =>
    unless predicate cause do
      throw (IO.userError s!"{message}: unexpected error: {cause}")

end Hydra.TestSupport
