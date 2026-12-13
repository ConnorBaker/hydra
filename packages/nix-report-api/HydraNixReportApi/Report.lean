module

public import Batteries.Data.Except

/-! Named reports shared by Iets and nix-eval-jobs. Each report gives one
answer for a segmented attribute path. Coverage of other names requires
independent evidence. -/

namespace Hydra.Evaluator.Iets

public structure Job where
  /-- The derivation path reported for this job. -/
  drvPath : String
  /-- Decoded output declarations with their paths when known. Equality
  observes array order and repeated names. The journal separately retains
  the original line. -/
  outputs : Array (String × Option String)
  deriving DecidableEq

public structure Diagnostic where
  /-- The error reported by the evaluator. -/
  message : String
  /-- Whether the error interrupts discovery. -/
  fatal : Bool
  deriving DecidableEq

public structure Report where
  /-- The attribute path as separate names, including literal dots within names. -/
  name : List String
  /-- A successful job discovery or an explicitly reported evaluation error. -/
  result : Except Diagnostic Job
  deriving DecidableEq

end Hydra.Evaluator.Iets
