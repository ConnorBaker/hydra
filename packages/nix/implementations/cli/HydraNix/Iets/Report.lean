module

public import HydraNixReportApi.Report
public import Lean.Data.Json

/-! The named job and error records emitted by `iets eval-jobs`.
The attribute path identifies the reported job. Output paths can still be
unknown at discovery time. Discovery coverage belongs to the evaluation
that produced the records.
-/

namespace Hydra.Evaluator.Iets

open Lean

/-- Read the discovery observation carried by one JSON record. -/
public def decodeReport (value : Json) : Except String Report := do
  if (value.getObjValAs? String "kind").toOption == some "branchInventory" then
    throw "branch inventory requires an attributed mixed Iets profile"
  let name ← value.getObjValAs? (List String) "attrPath"
  if (value.getObjVal? "drvPath").isOk then
    if (value.getObjVal? "error").isOk || (value.getObjVal? "fatal").isOk then
      throw "report combines a derivation with diagnostic fields"
    let drvPath ← value.getObjValAs? String "drvPath"
    let outputs ← (← value.getObjVal? "outputs").getObj?
    let outputs ← outputs.toArray.mapM fun (name, path) => do
      pure (name, ← fromJson? path)
    return ⟨name, .ok ⟨drvPath, outputs⟩⟩
  else
    let message ← value.getObjValAs? String "error"
    let fatal ← value.getObjValAs? Bool "fatal"
    return ⟨name, .error ⟨message, fatal⟩⟩

public def parseLine (line : String) : Except String Report := do
  decodeReport (← Json.parse line)

end Hydra.Evaluator.Iets
