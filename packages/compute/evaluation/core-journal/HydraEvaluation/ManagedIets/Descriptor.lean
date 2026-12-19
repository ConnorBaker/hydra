module

public import HydraNixApi.ExecutionPolicy

/-! Callers can interpret the journal's producer policy without loading
the execution and telemetry adapters. -/

namespace Hydra.Evaluator.ManagedIets

open Lean

/-- The two command lines use the same journal format and execution boundary.
Select the producer from the profile, never from the executable basename. -/
public inductive Provider where
  | iets
  | nixEvalJobs
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, FromJson, ToJson

/-- The producer opt-in is part of the exact profile's journal binding. -/
public def profileDescriptor : Json :=
  Json.mkObj [("managedExecution", toJson ExecutionPolicy.managedVersion)]

/-- Launch uses the same managed marker that settlement checks. -/
public abbrev enabled (descriptor : Option Json) : Except String Bool :=
  ExecutionPolicy.requiresJoin descriptor

end Hydra.Evaluator.ManagedIets
