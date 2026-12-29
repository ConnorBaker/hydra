module

public import HydraCompletionApi.Completion

/-! The immutable identity, evidence and outcome of realization registration. -/

namespace Hydra.Realization.Registration

open Hydra.Completion (Key)

/-- The logical identity of one selection from an accepted evaluator report. -/
public structure Origin (Attempt Name Selection : Type*) where
  /-- The identity of the producer attempt with its immutable input binding. -/
  attempt : Attempt
  /-- The accepted job name, preserving its segmentation when it has segments. -/
  name : Name
  /-- The request under the caller's chosen identity policy. -/
  selection : Selection
  deriving DecidableEq, Repr, Hashable

/-- An accepted selection together with the immutable evidence that justifies it. -/
public structure Intent (Attempt Name Selection Evidence : Type*) where
  /-- The logical identity protected by registration. -/
  origin : Origin Attempt Name Selection
  /-- The canonical ordinal of the accepted report for this name. -/
  ordinal : Nat
  /-- The exact attributed source and report or their immutable reference. -/
  evidence : Evidence
  deriving DecidableEq, Repr

/-- The semantic reply to an atomic registration. -/
public inductive Result where
  /-- The committed binding, including when recovering a prior reply. -/
  | registered (key : Key)
  /-- The origin already has a different ordinal or immutable evidence. -/
  | conflict
  /-- No new request identifier remains in the configured allocation range. -/
  | exhausted
  deriving DecidableEq, BEq, Repr

end Hydra.Realization.Registration
