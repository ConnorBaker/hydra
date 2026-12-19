module

public import HydraAdmission.LiveAdmission.Placement
public import HydraQueue.DurableQueue.Capacity.Descriptor
import HydraFoundation.Config
import HydraFoundation.Distinct
import Lean.Data.Json.FromToJson.Basic

/-! Recover the same grant inputs for scheduling and for comparison with
the winning assignment in a retained registration. -/

namespace Hydra.Controller.DurableQueue.Capacity

open Lean (Json)

private def parsePlacement (mode : Mode) (json : Json) :
    Hydra.Config.Validate String (LiveAdmission.Placement UInt64 UInt64 String) :=
  match json.getObj? with
  | .error err => .fail err
  | .ok obj =>
    LiveAdmission.Placement.mk <$>
      Hydra.Config.field obj "id" <*>
      Hydra.Config.field obj "worker" <*>
      Hydra.Config.field obj "operation" <*>
      Hydra.Config.field obj "claimant" <*>
      Hydra.Config.Validate.ofExcept (mode.descriptor json)

/-- Recover the original ordered worker offers, including named resource charges.
The caller handles any evaluator expansion or report citation checks. -/
public def Mode.decodePlacements (mode : Mode) (json : Json) :
    Except String (Array (LiveAdmission.Placement UInt64 UInt64 String)) :=
  Hydra.Config.decodeObj json fun obj =>
    (Hydra.Config.fieldWith obj "placements" (Hydra.Config.decodeArray · (parsePlacement mode))).andThen
      fun rows =>
        Hydra.Config.Validate.guard
          (rows.all (fun row => !row.id.trimAscii.isEmpty && !row.worker.trimAscii.isEmpty))
          "expected named worker alternatives" *>
        Hydra.Config.Validate.guard
          (rows.allDistinctBy (·.id) && rows.allDistinctBy (·.operation))
          "alternative and operation identities must be distinct within one registration" *>
        pure rows

end Hydra.Controller.DurableQueue.Capacity
