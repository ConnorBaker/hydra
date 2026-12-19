module

public import Lean.Data.Json

namespace Hydra.Evaluator.ExecutionPolicy

open Lean

/-- This retained profile version requires a join for command outcomes. -/
public def managedVersion := "systemd-cgroup-v2"

/-- Recognize the opt-in and reject unknown versions of the same field. -/
public def requiresJoin (descriptor : Option Json) : Except String Bool := do
  let some descriptor := descriptor | return false
  let .ok obj := descriptor.getObj? | return false
  let some requested := obj.get? "managedExecution" | return false
  unless requested == toJson managedVersion do throw "unsupported managed evaluator boundary"
  return true

end Hydra.Evaluator.ExecutionPolicy
