module

/-! Activity observations from a single realization request. -/

namespace Hydra.Store.Realization

/-- The work reported by the provider. -/
public inductive ActivityKind where
  | build
  | substitute
  | copy
  deriving DecidableEq, Repr

public instance : BEq ActivityKind where
  beq
    | .build, .build | .substitute, .substitute | .copy, .copy => true
    | _, _ => false

/-- A provider's explicit result for one activity. -/
public inductive ActivityOutcome where
  | succeeded
  | failed
  deriving DecidableEq, Repr

public instance : BEq ActivityOutcome where
  beq
    | .succeeded, .succeeded | .failed, .failed => true
    | _, _ => false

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
  deriving DecidableEq, Repr

/-- One request's optional activity sink. A provider with no observation
can omit the callback without changing the request's outcome. -/
public abbrev Observer := Array Activity → BaseIO Unit

/-- A provisional trace for a single running request. A later observation
may withdraw it with `none`. Only the final observer supplies retained rows. -/
public abbrev Progress := Option (Array Activity) → BaseIO Unit

/-- A log tail reported for a derivation at lookup time. Its presence
identifies neither a particular build attempt nor its outcome. -/
public structure Log where
  /-- UTF-8 text, possibly empty. -/
  text : String
  /-- The reader omitted leading bytes. -/
  truncated : Bool
  deriving Repr

end Hydra.Store.Realization
