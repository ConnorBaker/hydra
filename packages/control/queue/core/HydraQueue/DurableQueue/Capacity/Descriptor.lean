module

public import HydraCompletionApi.ResourceReservation
public import HydraFoundation.Distinct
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
  /-- Hold the declared vector until exact settlement. Keep raw limits for
  configuration checks and their first-match index for replay. -/
  | resources (limits : Array Limit) (byName : Thunk (Std.HashMap String Limit))
      (exact : ∀ k, byName.get[k]? = limits.find? (·.name == k))

/-- Share a lazy index across all offers. Replay checks membership, not validity
of the limits themselves: even duplicate or blank names must remain visible. -/
@[expose] public def Mode.named (limits : Array Limit) : Mode :=
  .resources limits (Thunk.mk fun _ => limits.firstByKey Limit.name)
    (Array.getElem?_firstByKey limits Limit.name)

/-- Recover the old unit descriptor or bind the exact named demand to it.
The named mode requires an explicit demand array for every placement. -/
public def Mode.descriptor (mode : Mode) (offer : Json) : Except String String := do
  let work ← offer.getObjValAs? String "descriptor"
  let encoded ← match mode with
    | .unit _ =>
      if (← offer.getObj?).contains "demand" then
        throw "named demand requires a named-capacity queue"
      else pure work
    | .resources _ limits _ => do
      let demand ← offer.getObjValAs? (Array Charge) "demand"
      unless demand.all (fun charge => limits.get.contains charge.name) do
        throw "placement charges an undeclared resource"
      Binding.encode ⟨work, demand⟩
  if encoded.utf8ByteSize > 16384 then throw "placement descriptor exceeds the supported size"
  return encoded

end Hydra.Controller.DurableQueue.Capacity
