module

public import HydraCompletionPromotion.Coordinator
public import HydraCompletionPromotion.Route
public import Lean.Data.Json.FromToJson.Basic
import HydraSqlApi.Batch
import Lean.Data.Json

/-! The route ledgers and PostgreSQL gate compare compact JSON bytes on
replay. Keep their persisted format in sync with the promotion command.
SQLite and PostgreSQL encode committed route observations in the same
format. Both adapters check pending requests and retained receipts against
the promotion model before returning them to callers. -/

namespace Hydra.Completion.Promotion

open Lean (FromJson ToJson)

public section

public instance : ToJson Position where
  toJson p := Lean.Json.mkObj [("lineage", Lean.toJson p.lineage), ("offset", Lean.toJson p.offset)]

public instance : FromJson Position where
  fromJson? json := do
    let lineage ← json.getObjValAs? String "lineage"
    let offset ← json.getObjValAs? Nat "offset"
    return ⟨lineage, offset⟩

deriving instance FromJson, ToJson for Route, Request, Fence, Role, Observation, Receipt

end

end Hydra.Completion.Promotion

namespace Hydra.Completion.PromotionRoute.SqlObservation

open Hydra.Completion.Promotion

open Lean (FromJson fromJson? Json)

private def invalid : IO.Error :=
  IO.userError "invalid SQL promotion route observation"

private def readText (encoded : String) : IO String := do
  let some bytes := Hydra.Sql.decodeBlob encoded | throw invalid
  let some value := String.fromUTF8? bytes | throw invalid
  return value

private def readJson [FromJson α] (encoded : String) : IO α := do
  let text ← readText encoded
  match Json.parse text >>= fromJson? with
  | .ok value => return value
  | .error _ => throw invalid

private def checkedReceipt (request : Request) (encoded : String) : IO Receipt := do
  let some receipt := receiptView? request (← readJson encoded) | throw invalid
  return receipt

/-- Read a SQL provisioning result. -/
public def provision (answer : String) : IO Provision :=
  match answer with
  | "created" => pure .created
  | "existing" => pure .existing
  | "conflict" => pure .conflict
  | _ => throw invalid

/-- Reconstruct the view from one committed SQL observation. -/
public def view (scope answer : String) : IO View := do
  match answer.splitOn ":" with
  | [""] => return .unknown
  | ["active", route, position] => return .active (← readJson route) (← readJson position)
  | ["pending", operation, request, route, position] =>
    let some observation := pendingView? (← readJson request) scope (← readText operation)
      (← readJson route) (← readJson position) | throw invalid
    return observation
  | _ => throw invalid

/-- Check reservation replay against the request whose receipt was sought. -/
public def begin (request : Request) (answer : String) : IO Begin := do
  match answer.splitOn ":" with
  | ["pending"] => return .pending
  | ["completed", receipt] => return .completed (← checkedReceipt request receipt)
  | ["refused"] => return .refused
  | ["conflict"] => return .conflict
  | _ => throw invalid

/-- Check the first retained publication receipt for an exact request. -/
public def install (request : Request) (answer : String) : IO Install := do
  match answer.splitOn ":" with
  | ["published", receipt] => return .published (← checkedReceipt request receipt)
  | ["refused"] => return .refused
  | ["conflict"] => return .conflict
  | _ => throw invalid

/-- Decoding succeeds through SQL hexadecimal, UTF-8 and the receipt JSON codec. -/
public def DecodesReceipt (encoded : String) (receipt : Receipt) : Prop :=
  ∃ bytes text, Hydra.Sql.decodeBlob encoded = some bytes ∧ String.fromUTF8? bytes = some text ∧
    (Json.parse text >>= fromJson?) = .ok receipt

end Hydra.Completion.PromotionRoute.SqlObservation
