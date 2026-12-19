module

public import HydraQueue.DurableQueue.Capacity.Descriptor
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraAdmission.LiveAdmission.Placement
public import HydraAdmission.EvaluationEnrollment
import HydraQueue.DurableQueue.Capacity.Placements
import HydraQueue.DurableQueue.RealizationEnrollment
import Lean.Data.Json

namespace Hydra.Controller.DurableQueue

open Lean (Json)

local notation "Placement" => LiveAdmission.Placement UInt64 UInt64 String

/-- The tag cannot be a scalar output name. The order is fixed by policy. -/
private def tag := "^joint:"

public def jointSelection (outputs : List String) : String :=
  tag ++ (Lean.toJson outputs).compress

/-- Reserve only the canonical ordered selector form. Other opaque
selection strings keep their existing interpretation. -/
public def isJointSelection (value : String) : Bool := Id.run do
  unless value.startsWith tag do return false
  let .ok outputs := Json.parse (value.drop tag.length).toString >>= Lean.fromJson? (α := List String)
    | return false
  return !outputs.isEmpty && decide (outputs.Pairwise (· < ·)) &&
    value == jointSelection outputs

/-- Decode the original enrollment for admission and retained selection.
Expand the registered evaluation attempt before checking alternatives.
For a named realization, filter by the supplied selection and citation.
Invalid enrollments contribute no alternatives. -/
public def placements (mode : Capacity.Mode) (binding : ByteArray)
    (evaluation : Option Hydra.Evaluator.Journal.Attempt := none)
    (intent : Option RealizationHandoff.SelectedIntent := none) : IO (Array Placement) := do
  let decoded : Except String (Array Placement) := do
    let some text := String.fromUTF8? binding | throw "expected UTF-8 enrollment"
    let json ← Json.parse text
    if (← json.getObj?).contains "jointReport" ||
        intent.any (isJointSelection ·.origin.selection) then
      return #[]
    let json ← evaluation.elim (.ok json) (EvaluationEnrollment.expand json)
    let rows ← mode.decodePlacements json
    match mode, intent with
    | .named _, some selection =>
      return RealizationEnrollment.filter selection (← RealizationEnrollment.citation json) rows
    | _, _ => return rows
  match decoded with
  | .ok decoded => return decoded
  | .error reason =>
    let kind := if evaluation.isSome then "evaluation" else "realization"
    IO.eprintln s!"hydra-scheduler: ignored {kind} enrollment: {reason}"
    return #[]

end Hydra.Controller.DurableQueue
