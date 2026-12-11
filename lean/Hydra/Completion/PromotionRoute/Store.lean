module

public import Hydra.Completion.PromotionRoute.Spec
import Hydra.Completion.Sql
import Lean.Data.Json

/-! Callers of the promotion route authority depend on committed observations
and exact operation receipts. Different callers may open independent clients
of this authority. A failed connection supplies no routing observation. -/

namespace Hydra.Completion.PromotionRoute

open Hydra.Completion.Promotion
open Lean (FromJson fromJson? Json)

/-- Result of binding the immutable initial route of a scope. -/
public inductive Provision where
  | created
  | existing
  | conflict
  | invalid
  deriving DecidableEq, Repr

/-- The callable route authority. Deployments authorize provisioning and
promotion separately from routing observations. A failed or pending observation
cannot select a writer. The data writer must still fence once-issued routes. -/
public structure Store where
  /-- Bind the initial route and watermark for this scope once. -/
  provision : String → Route → Position → IO Provision
  /-- Read one committed view, including any exact pending request. -/
  observe : String → IO View
  /-- Reserve, publish, and recover the first exact receipt. -/
  routes : Routes

namespace SqlObservation

private def invalid : IO.Error :=
  IO.userError "invalid SQL promotion route observation"

private def readText (encoded : String) : IO String := do
  let some bytes := Sql.decodeBlob encoded | throw invalid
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

end SqlObservation

end Hydra.Completion.PromotionRoute
