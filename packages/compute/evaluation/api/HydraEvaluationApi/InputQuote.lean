module

public import Lean.Data.Json

/-! An evaluator can report the estimated cost of staging a profile's
inputs before a scheduler decides whether to place the work. -/

namespace Hydra.Evaluator

open Lean

/-- An operator can attach this observation to a named evaluation offer.
Keep it private like the profile binding. It does not identify a physical store. -/
public structure InputQuote where
  /-- Provisioned logical journal checked around measurement. -/
  authority : String
  /-- Configured profile key. -/
  profile : String
  /-- Exact UTF-8 launch binding including the configured provider and artifact. -/
  profileBinding : String
  /-- UTC milliseconds before the first journal check. -/
  startedMs : Nat
  /-- UTC milliseconds after the second journal check. -/
  finishedMs : Nat
  /-- Sum of missing input NAR lengths. -/
  transferBytes : Nat
  deriving FromJson, ToJson

end Hydra.Evaluator
