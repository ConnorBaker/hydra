module

public import HydraAdmission.LiveAdmission.Placement
public import HydraQueue.DurableQueue.Capacity.Descriptor

/-! Recover the same grant inputs for scheduling and for comparison with
the winning assignment in a retained registration. -/

namespace Hydra.Controller.DurableQueue.Capacity

open Lean (Json)

private def parsePlacement (mode : Mode) (json : Json) :
    Except String (LiveAdmission.Placement UInt64 UInt64 String) :=
  return ⟨← json.getObjValAs? String "id", ← json.getObjValAs? String "worker",
    ← json.getObjValAs? UInt64 "operation", ← json.getObjValAs? UInt64 "claimant", ← mode.descriptor json⟩

/-- Recover the original ordered worker offers, including named resource charges.
The caller handles any evaluator expansion or report citation checks. -/
public def Mode.decodePlacements (mode : Mode) (json : Json) :
    Except String (Array (LiveAdmission.Placement UInt64 UInt64 String)) := do
  let rows ← (← json.getObjValAs? (Array Json) "placements").mapM (parsePlacement mode)
  unless rows.all (fun row => !row.id.trimAscii.isEmpty && !row.worker.trimAscii.isEmpty) do
    throw "expected named worker alternatives"
  unless (rows.toList.map (·.id)).eraseDups.length == rows.size &&
      (rows.toList.map (·.operation)).eraseDups.length == rows.size do
    throw "alternative and operation identities must be distinct within one registration"
  return rows

end Hydra.Controller.DurableQueue.Capacity
