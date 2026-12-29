module

public import HydraQueue.NamedEvaluationMaterialization.Selection
public import HydraQueue.ReportMaterialization
public import HydraAdmission.RemoteEvaluationWork.Descriptor
public import HydraQueue.NamedPlacement.Codec
import HydraFoundation.Hex
import HydraFoundation.Distinct

public section

namespace Hydra.Controller.NamedEvaluationMaterialization

open Hydra.Evaluator RemoteEvaluationWork
open Lean (FromJson ToJson Json toJson)

deriving instance FromJson, ToJson for Rule

/-- The segmented name and output retained in a scheduled enrollment. -/
structure Selection where
  /-- Exact job path. -/
  name : List String
  /-- Selected output name. -/
  output : String
  deriving FromJson, BEq, ReflBEq, LawfulBEq, Hashable

/-- Read the original materialization selection intent. Preserve omission
separately from an explicitly empty selection. -/
def Selection.read (binding : Json) : Except String (Option (Array Selection)) := do
  let fields ← binding.getObj?
  (fields.get? "selections").mapM Lean.fromJson?

/-- Explicit headless placements may use the pinned policy. Scheduled
placements must retain the original selections in their own binding.
Supply distinct name and output pairs for this authority and profile. -/
def verifySelections (binding : ByteArray) (rules : Array Rule) : Except String Unit := do
  let some text := String.fromUTF8? binding | throw "the retained evaluator binding is not UTF-8"
  let value ← Json.parse text
  let some requested ← Selection.read value | do
    let fields ← value.getObj?
    if fields.contains "evaluationPlacement" || fields.contains "evaluationPlacements" then
      throw "scheduled evaluator enrollment omitted its selections"
    return
  unless requested.size == rules.size && requested.withMembership rules.size (fun hit =>
      rules.all (fun rule => hit ⟨rule.name, rule.output⟩)) do
    throw "report policy does not match the retained evaluation selections"

/-- Validate the exact placements and output of a retained rule. -/
def Render.validateRule (render : Render) (rule : Rule) : Except String Unit :=
  render.validate rule.storeDir rule.originStore rule.output rule.placements

/-- Encode the original citation and selected launch alternatives. -/
def renderEvidence (render : Render) (rules : Array Rule) (operation : UInt64) (assignment : Nat)
    (report : ReportMaterialization.AcceptedReport GrantCall ByteArray String) (selection : String) : Except String ByteArray := do
  let some rule := rules.find? (fun rule => rule.name == report.name && rule.output == selection)
    | throw "the selected output has no retained placement rule"
  let placements ← rule.placements.mapM
    (render.offer rule.storeDir rule.originStore rule.output report.job)
  let reference := Json.mkObj [
    ("authority", toJson report.source.provenance),
    ("invocation", toJson (toString report.attempt.invocation)),
    ("attempt", toJson (toString report.attempt.number)),
    ("binding", toJson (Hex.encode report.source.effectiveInputs)),
    ("operation", toJson (toString operation)),
    ("assignment", toJson (toString assignment)),
    ("ordinal", toJson (toString report.ordinal)),
    ("name", toJson report.name), ("output", toJson selection),
    ("derivation", toJson report.job.drvPath), ("outputs", toJson report.job.outputs),
    ("originStore", toJson rule.originStore)]
  return (Json.mkObj [("headlessReport", reference), ("placements", toJson placements)]).compress.toUTF8

end Hydra.Controller.NamedEvaluationMaterialization
