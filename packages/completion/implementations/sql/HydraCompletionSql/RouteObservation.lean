module

public import HydraCompletionPromotion.Route
import HydraCompletionSql.PromotionJson
import HydraSql.Batch
import Lean.Data.Json
import all Init.System.ST

/-! SQLite and PostgreSQL encode committed route observations in the same
format. Both adapters check pending requests and retained receipts against
the promotion model before returning them to callers. -/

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

private theorem bind_pure_io {α β : Type} (a : α) (f : α → IO β) :
    (pure a >>= f) = f a := by rfl

private theorem read_receipt {encoded : String} {receipt : Receipt}
    (value : DecodesReceipt encoded receipt) : readJson encoded = pure receipt := by
  obtain ⟨bytes, text, blob, utf8, decoded⟩ := value
  simp [readJson, readText, blob, utf8, bind_pure_io, decoded]

/-- Both route adapters pass the transaction result to this decoder. The
provider supplies the completed tag and an exact decoding of the retained
receipt. The decoder still checks the full request and promotion evidence. -/
public theorem begin_completed {answer encoded : String}
    {p : VerifiedPromotion}
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : DecodesReceipt encoded p.receipt) :
    begin p.receipt.request answer = pure (.completed p.receipt) := by
  simp [begin, tag, checkedReceipt, read_receipt value, bind_pure_io,
    receiptView_verified]

/-- A successful transaction can change the IO state. The completed decoder
returns the retained receipt at precisely that transaction's output state. -/
public theorem completed_transaction {transaction : IO String}
    {s t : ST.Internal.Void IO.RealWorld} {answer encoded : String} {p : VerifiedPromotion}
    (observed : transaction s = .ok answer t)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : DecodesReceipt encoded p.receipt) :
    (transaction >>= begin p.receipt.request) s = .ok (.completed p.receipt) t := by
  change EST.bind transaction (begin p.receipt.request) s = _
  unfold EST.bind
  rw [observed]
  simp only [begin_completed tag value]
  rfl

/-- A completed tag and a valid receipt for another request do not suffice. -/
public theorem begin_wrong_request {answer encoded : String} {p : VerifiedPromotion}
    {request : Request} (different : p.receipt.request ≠ request)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : DecodesReceipt encoded p.receipt) (s : ST.Internal.Void IO.RealWorld) :
    ∃ error, begin request answer s = .error error s := by
  have refused : receiptView? request p.receipt = none := by
    cases h : receiptView? request p.receipt with
    | none => rfl
    | some _ => exact (different (receiptView_exact h).2.1).elim
  refine ⟨invalid, ?_⟩
  simp [begin, tag, checkedReceipt, read_receipt value, bind_pure_io, refused]
  rfl

end Hydra.Completion.PromotionRoute.SqlObservation
