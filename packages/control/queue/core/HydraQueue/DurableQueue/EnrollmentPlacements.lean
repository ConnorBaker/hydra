module

public import HydraQueue.DurableQueue.Capacity.Descriptor
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraAdmission.LiveAdmission.Placement
public import HydraAdmission.EvaluationEnrollment
import HydraQueue.DurableQueue.Capacity.Placements
import HydraQueue.DurableQueue.RealizationEnrollment
import Lean.Data.Json
import HydraNixApi.Outputs

namespace Hydra.Controller.DurableQueue

open Lean (Json)

/-- Parsed form of a realization selection string: either a canonical joint
selector over strictly ordered output names, or an opaque scalar selector. -/
public inductive OutputSelector where
  /-- An ordinary opaque scalar output selector. -/
  | scalar (name : String)
  /-- A canonical joint selector over strictly ordered output names. -/
  | joint (outputs : List String)
  deriving DecidableEq, Repr

/-- The tag cannot be a scalar output name. The order is fixed by policy. -/
private def tag := "^joint:"

public def jointSelection (outputs : List String) : String :=
  tag ++ (Lean.toJson outputs).compress

/-- Parse a selection string into its canonical `OutputSelector` form. -/
public def OutputSelector.parse (value : String) : OutputSelector := Id.run do
  unless value.startsWith tag do return .scalar value
  let .ok outputs := Json.parse (value.drop tag.length).toString >>= Lean.fromJson? (α := List String)
    | return .scalar value
  if Hydra.Evaluator.Outputs.ordered outputs && value == jointSelection outputs then
    return .joint outputs
  return .scalar value

/-- Reserve only the canonical ordered selector form. Other opaque
selection strings keep their existing interpretation. -/
public def isJointSelection (value : String) : Bool :=
  match OutputSelector.parse value with
  | .joint _ => true
  | .scalar _ => false

/-- Decode the original enrollment for admission and retained selection using
a configurable log sink for ignored enrollments. -/
public def placementsWithLog (log : String → IO Unit) (mode : Capacity.Mode) (binding : ByteArray)
    (evaluation : Option Hydra.Evaluator.Journal.Attempt := none)
    (intent : Option RealizationHandoff.SelectedIntent := none) :
    IO (Array (LiveAdmission.Placement UInt64 UInt64 String)) := do
  let decoded : Except String (Array EnrollmentOffer) := do
    let some text := String.fromUTF8? binding | throw "expected UTF-8 enrollment"
    let json ← Json.parse text
    if (← json.getObj?).contains "jointReport" ||
        intent.any (isJointSelection ·.origin.selection) then
      return #[]
    let json ← evaluation.elim (.ok json) (EvaluationEnrollment.expand json)
    let rows ← mode.decodePlacements json
    match mode, intent with
    | .resources .., some selection =>
      return RealizationEnrollment.filter selection (← RealizationEnrollment.citation json) rows
    | _, _ => return rows
  match decoded with
  | .ok decoded => return decoded
  | .error reason =>
    let kind := if evaluation.isSome then "evaluation" else "realization"
    log s!"hydra-scheduler: ignored {kind} enrollment: {reason}"
    return #[]

/-- Decode the original enrollment for admission and retained selection.
Expand the registered evaluation attempt before checking alternatives.
For a named realization, filter by the supplied selection and citation.
Invalid enrollments contribute no alternatives. -/
public def placements (mode : Capacity.Mode) (binding : ByteArray)
    (evaluation : Option Hydra.Evaluator.Journal.Attempt := none)
    (intent : Option RealizationHandoff.SelectedIntent := none) :
    IO (Array (LiveAdmission.Placement UInt64 UInt64 String)) :=
  placementsWithLog IO.eprintln mode binding evaluation intent

end Hydra.Controller.DurableQueue
