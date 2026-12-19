module

public import HydraCompletionApi.ResourceReservation
public import Lean.Data.Json.Basic
import HydraCompletionApi.ResourceReservation.Json

/-! Queue registration and replay use the same descriptor encoding before
the scheduler binds a capacity mode to its ledger. -/

namespace Hydra.Controller.DurableQueue.Capacity

open Hydra.Completion.ResourceReservation (Binding Charge Limit)
open Lean (Json)

/-- The resource accounting contract for a dedicated queue ledger. -/
public inductive Mode where
  /-- Each assignment holds one unit of the named pool. -/
  | unit (slots : Nat)
  /-- Every assignment holds its declared vector until exact settlement. -/
  | named (limits : Array Limit)

/-- Recover the old unit descriptor or bind the exact named demand to it.
The named mode requires an explicit demand array for every placement. -/
public def Mode.descriptor (mode : Mode) (offer : Json) : Except String String := do
  let work ← offer.getObjValAs? String "descriptor"
  let encoded ← match mode with
    | .unit _ =>
      if (← offer.getObj?).contains "demand" then
        throw "named demand requires a named-capacity queue"
      else pure work
    | .named limits => do
      let demand ← offer.getObjValAs? (Array Charge) "demand"
      unless demand.all (fun charge => limits.any (·.name == charge.name)) do
        throw "placement charges an undeclared resource"
      Binding.encode ⟨work, demand⟩
  if encoded.utf8ByteSize > 16384 then throw "placement descriptor exceeds the supported size"
  return encoded

end Hydra.Controller.DurableQueue.Capacity
