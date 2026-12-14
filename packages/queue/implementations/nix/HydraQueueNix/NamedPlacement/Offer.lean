module

public import HydraQueue.NamedPlacement
public import HydraCompletionApi.ResourceReservation.Json
public import HydraNixReportApi.Report
import HydraNix.DerivationEvidence
import HydraWorker.LaunchDescriptor.Core
import HydraQueue.DurableQueue.Capacity.Descriptor

/-! A direct build and an evaluator selection use the same worker descriptors
and named resource demands. The enclosing registration retains their origin. -/

namespace Hydra.Controller.NamedEvaluationMaterialization

open Lean (FromJson ToJson)

public section

deriving instance FromJson, ToJson for Placement

end

end Hydra.Controller.NamedEvaluationMaterialization

namespace Hydra.Controller.NamedPlacement

open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Evaluator
open Lean (Json toJson)

private def validStore (value : String) : Bool :=
  !value.trimAscii.isEmpty && !value.startsWith "-" && !value.startsWith "ssh://" &&
    !value.startsWith "ssh-ng://"

/-- Encode the exact output restriction and charged worker offer retained for replay. -/
public def encodeOffer (limits : Array Limit) (storeDir originStore output : String) (job : Iets.Job)
    (placement : NamedPlacement) : Except String Json := do
  let selected ← DerivationEvidence.request storeDir job output
  let work ← Hydra.Agent.LaunchDescriptor.encode {
    profile := placement.profile
    derivationPath := job.drvPath
    outputName := output
    outputPath := selected.reportedPath
    storeDir := some storeDir
    originStore := some originStore
    targetStore := some placement.targetStore }
  let offer := Json.mkObj [("id", toJson placement.id), ("worker", toJson placement.worker),
    ("operation", toJson (toString placement.operation)), ("claimant", toJson (toString placement.claimant)),
    ("descriptor", toJson work), ("demand", toJson placement.demand)]
  discard <| (DurableQueue.Capacity.Mode.named limits).descriptor offer
  return offer

/-- Check the worker inventory before any derivation has been selected.
Validate the actual launch descriptor and resource binding format using a
placeholder derivation in the configured logical store. -/
public def validate (limits : Array Limit) (storeDir originStore output : String)
    (placements : Array NamedPlacement) : Except String Unit := do
  unless validStore originStore && !placements.isEmpty do
    throw "headless report selection requires an authority, profile, provisioned origin, and placements"
  let ids := placements.toList.map (·.id)
  let operations := placements.toList.map (·.operation)
  unless ids.eraseDups.length == ids.length && operations.eraseDups.length == operations.length do
    throw "headless report placements require distinct ids and operations"
  let job : Iets.Job := ⟨(System.FilePath.mk storeDir / "selection.drv").toString,
    #[(output, none)]⟩
  for placement in placements do
    unless !placement.id.trimAscii.isEmpty && !placement.worker.trimAscii.isEmpty &&
        validStore placement.targetStore do
      throw "headless report placements require a named worker and provisioned target"
    discard <| encodeOffer limits storeDir originStore output job placement

end Hydra.Controller.NamedPlacement
