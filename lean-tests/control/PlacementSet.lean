import HydraQueue.NamedEvaluationMaterialization.PlacementSet
import HydraQueue.NamedEvaluationMaterialization.Codec
import HydraQueueNix.NamedPlacement.Offer
import HydraTestSupport.Assertions

open Hydra.Controller Hydra.Completion
open Hydra.TestSupport (rejectExcept)
open NamedEvaluationMaterialization RealizationHandoff DurableQueue

private def limits : Array ResourceReservation.Limit := #[⟨"a", 1⟩, ⟨"b", 1⟩]

private def a : Placement := ⟨"one", "first", 81, 19, "ci", "local", #[⟨"a", 1⟩]⟩
private def b : Placement := ⟨"two", "second", 82, 20, "other", "remote", #[⟨"b", 1⟩]⟩

private def rule (rows : Array Placement) : Rule := {
  authority := "journal", profile := "consumer", name := ["a.b"], output := "out"
  originStore := "local", placements := rows }

private def rendered (rows : Array Placement) (path : Option String := none) : IO SelectedIntent := do
  let r := rule rows
  let report : ReportMaterialization.AcceptedReport RemoteEvaluationWork.GrantCall ByteArray String :=
    ⟨⟨7, 0⟩, ⟨⟨⟨7, 0⟩, 3, ⟨4, none, "evaluator"⟩⟩, "input".toUTF8, r.authority⟩,
      2, r.name, ⟨"/nix/store/early.drv", #[(r.output, path)]⟩⟩
  let bytes ← IO.ofExcept (renderEvidence (NamedPlacement.encodeOffer limits) #[r] 3 0 report r.output)
  return report.intent (fun _ _ => bytes) r.output

private def reject {α : Type} (result : Except String α) (what : String) : IO Unit :=
  rejectExcept result s!"accepted {what}"

private def check (rows : Array Placement) (item : SelectedIntent) : IO Unit := do
  let d ← IO.ofExcept (PlacementSet.discover (rule rows) limits item item)
  let key : Key := ⟨firstRealization, 0⟩
  let group ← IO.ofExcept (d.inputs key)
  let decoded ← placements (.named limits) item.evidence none (some item)
  let all := Array.ofFn group
  Hydra.TestSupport.check (all.size == rows.size && all.size == decoded.size) "lost offer"
  for input in all, offer in decoded do
    Hydra.TestSupport.check (input.intent = item && input.id == offer.id && input.worker == offer.worker &&
        input.call.key == key && input.call.operation == offer.operation &&
        input.call.request.claimant == offer.claimant && input.call.request.expected.isNone &&
        input.call.request.descriptor == offer.descriptor) "changed enrollment"
  reject (d.inputs ⟨7, 0⟩) "evaluation key"
  reject (d.inputs ⟨key.request, 1⟩) "later generation"

-- Limit membership precedes demand canonicalization. Repeated or blank
-- declarations are checked at provisioning, not when replaying offers.
#guard Id.run do
  let render := NamedPlacement.encodeOffer #[⟨"a", 1⟩, ⟨" ", 1⟩, ⟨"a", 2⟩]
  let attempt := fun d => render.validateRule (rule #[{a with demand := d}])
  let .ok () := attempt #[⟨"a", 0⟩] | return false
  let .error "resource demand requires nonblank names" := attempt #[⟨" ", 0⟩] | return false
  let .error "resource demand requires distinct names" := attempt #[⟨" ", 0⟩, ⟨" ", 1⟩] | return false
  let .error "placement charges an undeclared resource" := attempt #[⟨" ", 0⟩, ⟨" ", 1⟩, ⟨"x", 0⟩]
    | return false
  return true

def main : IO Unit := do
  check #[a] (← rendered #[a])
  let rows := #[a, b]
  let item ← rendered rows
  check rows item
  let known ← rendered rows (some "/nix/store/result")
  check rows known
  let read := PlacementSet.discover (rule rows) limits
  reject (read item known) "changed evidence at same coordinates"
  for (name, altered) in [
      ("empty", #[]), ("missing", #[a]), ("permutation", #[b, a]), ("duplicate", #[a, a]),
      ("worker", #[a, {b with worker := a.worker}]), ("operation", #[a, {b with operation := a.operation}]),
      ("claimant", #[a, {b with claimant := a.claimant}]), ("id", #[a, {b with id := a.id}])] do
    if name != "missing" && name != "permutation" then
      reject (PlacementSet.validate (rule altered)) name
    reject (PlacementSet.discover (rule altered) limits item item) name
  for (name, changed) in [
      ("demand", {b with demand := a.demand}), ("profile", {b with profile := a.profile}),
      ("target", {b with targetStore := a.targetStore}), ("claimant", {b with claimant := 91}),
      ("operation", {b with operation := 92}), ("worker", {b with worker := "other"}),
      ("id", {b with id := "changed"})] do
    let other ← rendered #[a, changed]
    reject (read other other) name
  let r := rule rows
  reject (PlacementSet.discover {r with storeDir := "/other"} limits item item) "store directory"
  reject (PlacementSet.discover {r with originStore := "other"} limits item item) "origin store"
  reject (PlacementSet.discover {r with name := ["a", "b"]} limits item item) "segmented name"
  reject (PlacementSet.discover {r with output := "dev"} limits item item) "output"
  let parse := fun (intent : SelectedIntent) => IO.ofExcept <|
    Lean.Json.parse ((String.fromUTF8? intent.evidence).getD "")
  let json ← parse item
  let other ← parse known
  let crossed := {item with evidence := (json.setObjVal! "headlessReport"
    (← IO.ofExcept (other.getObjVal? "headlessReport"))).compress.toUTF8}
  reject (read crossed crossed) "known path paired with unresolved launch"
  let changed := {item with ordinal := 3}
  reject (read changed changed) "uncited ordinal"
  reject (PlacementSet.discover (rule rows) #[⟨"a", 1⟩] item item) "unknown charge"
  reject (PlacementSet.discover (rule rows) #[⟨"a", 1⟩, ⟨"c", 1⟩] item item) "wrong names at equal size"
  IO.println "checked ordered placement alternatives"
