module

public import Lean.Data.Json

/-! Callers can interpret the journal's producer policy without loading
the execution and telemetry adapters. -/

namespace Hydra.Evaluator.ManagedIets

open Lean

/-- The two command lines use the same journal format and execution boundary.
Select the producer from the profile, never from the executable basename. -/
public inductive Provider where
  | iets
  | nixEvalJobs
  deriving DecidableEq, BEq, FromJson, ToJson

private def profileVersion := "systemd-cgroup-v2"

/-- The producer opt-in is part of the exact profile's journal binding. -/
public def profileDescriptor : Json :=
  Json.mkObj [("managedExecution", toJson profileVersion)]

/-- Recognize the opt-in and reject unknown versions of the same field. -/
public def enabled (descriptor : Option Json) : Except String Bool := do
  let some descriptor := descriptor | return false
  let .ok requested := descriptor.getObjVal? "managedExecution" | return false
  unless requested == toJson profileVersion do throw "unsupported managed evaluator boundary"
  return true

end Hydra.Evaluator.ManagedIets
