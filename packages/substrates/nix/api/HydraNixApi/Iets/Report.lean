module

public import HydraNixApi.Report
public import Lean.Data.Json

/-! The named job and error records emitted by `iets eval-jobs`.
The attribute path identifies the reported job. Output paths can still be
unknown at discovery time. Discovery coverage belongs to the evaluation
that produced the records.
-/

namespace Hydra.Evaluator.Iets

open Lean

private structure ReportHeader where
  attrPath : List String
  deriving FromJson

private structure JobRow where
  drvPath : String
  outputs : Json
  deriving FromJson

private structure DiagnosticRow where
  error : String
  fatal : Bool
  deriving FromJson

/-- Read the discovery observation carried by one JSON record. -/
public def decodeReport (value : Json) : Except String Report := do
  let obj ← value.getObj?
  if (obj.get? "kind").bind (fun j => j.getStr?.toOption) == some "branchInventory" then
    throw "branch inventory requires an attributed mixed Iets profile"
  let header : ReportHeader ← fromJson? value
  if obj.contains "drvPath" then
    if obj.contains "error" || obj.contains "fatal" then
      throw "report combines a derivation with diagnostic fields"
    let job : JobRow ← fromJson? value
    let outputs ← job.outputs.getObj?
    let outputs ← outputs.toArray.mapM fun (name, path) => do
      pure (name, ← fromJson? path)
    return ⟨header.attrPath, .ok ⟨job.drvPath, outputs⟩⟩
  else
    let diag : DiagnosticRow ← fromJson? value
    return ⟨header.attrPath, .error ⟨diag.error, diag.fatal⟩⟩

public def parseLine (line : String) : Except String Report := do
  decodeReport (← Json.parse line)

end Hydra.Evaluator.Iets
