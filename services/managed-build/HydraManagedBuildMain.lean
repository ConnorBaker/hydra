module

public import HydraManagedBuild.NixExecutionBoundary.Build
public meta import HydraManagedBuild.NixExecutionBoundary.Build
public meta import Lean.Data.Json.FromToJson.Basic
meta import Lean.Elab.Tactic

/-!
# Encoding the managed helper's single response

Loading Lean's compiler in the managed service delays every build. Specialize
the stock encoder at compile time for this fixed record shape. The pinned
printer escapes only ASCII characters. Other Unicode scalars pass through.
-/

open Lean Hydra.Agent.NixExecutionBoundary

namespace ManagedBuild

meta section
deriving instance ToJson for CommandExit
end

private def ascii : Array String := by
  run_tac
    let values := (List.range 128).toArray.map fun n => Json.escape (String.singleton (Char.ofNat n))
    (← Elab.Tactic.getMainGoal).assign (toExpr values)

private def template : String × String × String × String := by
  run_tac
    let sample : CommandExit := ⟨"UNIT", 0, "REPORT"⟩
    let [head, tail] := (toJson sample).compress.splitOn "0" | throwError "expected exitCode"
    let [beforeReport, tail] := tail.splitOn "REPORT" | throwError "expected report"
    let [beforeUnit, stop] := tail.splitOn "UNIT" | throwError "expected unit"
    (← Elab.Tactic.getMainGoal).assign (toExpr (head, beforeReport, beforeUnit, stop))

private def appendEscaped (acc s : String) : String :=
  s.foldl (init := acc) fun out c =>
    if h : c.toNat < ascii.size then out ++ ascii[c.toNat] else out.push c

private def encode (observed : CommandExit) : String :=
  let (head, beforeReport, beforeUnit, stop) := template
  let acc := head ++ toString observed.exitCode ++ beforeReport
  appendEscaped (appendEscaped acc observed.report ++ beforeUnit) observed.unit ++ stop

-- Check the specialization against the ordinary codec at elaboration.
#guard
  let text := String.ofList ((List.range 128).map Char.ofNat) ++ "λ𐅣"
  let observed : CommandExit := ⟨"unit\nλ", 4294967295, text⟩
  encode observed == (toJson observed).compress

end ManagedBuild

public def main (args : List String) : IO UInt32 := do
  let some command := buildHelper? args | throw (IO.userError "expected a managed build command")
  IO.print (ManagedBuild.encode (← command))
  return 0
