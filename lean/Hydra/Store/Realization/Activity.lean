module

public import Lean.Data.Json

/-! Activity observations from a single realization request. -/

namespace Hydra.Store.Realization

open Lean

/-- The work reported by the provider. -/
public inductive ActivityKind where
  | build
  | substitute
  | copy
  deriving BEq, DecidableEq, Repr

public instance : ToJson ActivityKind := ⟨fun kind => toJson (match kind with
  | .build => "build"
  | .substitute => "substitute"
  | .copy => "copy")⟩

/-- A provider's explicit result for one activity. -/
public inductive ActivityOutcome where
  | succeeded
  | failed
  deriving BEq, DecidableEq, Repr

public instance : ToJson ActivityOutcome := ⟨fun status => toJson (match status with
  | .succeeded => "succeeded"
  | .failed => "failed")⟩

/-- One observed activity in start order. Repeated work on the same subject
has separate positions within the request. -/
public structure Activity where
  /-- Whether the provider started a build, substitution or copy. -/
  kind : ActivityKind
  /-- The exact derivation or object named by this observation. -/
  subject : String
  /-- The observer saw the end of this activity. Closure alone gives no outcome. -/
  closed : Bool
  /-- An optional public label for the provider. -/
  provider : Option String := none
  /-- Set only when the provider reports a result for this activity. -/
  status : Option ActivityOutcome := none
  /-- Duration reported by the provider in milliseconds, when available. -/
  elapsedMs : Option Nat := none
  /-- Milliseconds between receipt of matching start and stop records.
  This interval can include buffering and scheduling delays. -/
  observedElapsedMs : Option Nat := none
  deriving ToJson, DecidableEq, Repr

/-- One request's optional activity sink. A provider with no observation
can omit the callback without changing the request's outcome. -/
public abbrev Observer := Array Activity → BaseIO Unit

/-- A log tail reported for a derivation at lookup time. Its presence
identifies neither a particular build attempt nor its outcome. -/
public structure Log where
  /-- UTF-8 text, possibly empty. -/
  text : String
  /-- The reader omitted leading bytes. -/
  truncated : Bool
  deriving ToJson, Repr

end Hydra.Store.Realization
