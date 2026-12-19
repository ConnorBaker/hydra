module

public import HydraCompletionSql.RouteObservation
public import HydraCompletionPromotion.Route
public import HydraCompletionSql.PromotionJson
public import HydraSqlApi.Batch
public import Lean.Data.Json
import all HydraCompletionSql.RouteObservation
import HydraFoundationProof.WP

namespace Hydra.Completion.PromotionRoute.SqlObservation

open Hydra.Completion.Promotion
open Hydra.WP Std.WP

open Lean (FromJson fromJson? Json)

private theorem read_receipt {encoded : String} {receipt : Receipt}
    (value : DecodesReceipt encoded receipt) : readJson encoded = pure receipt := by
  obtain ⟨bytes, text, blob, utf8, decoded⟩ := value
  simp [readJson, readText, blob, utf8, decoded]

/-- Both route adapters pass the transaction result to this decoder. The
provider supplies the completed tag and an exact decoding of the retained
receipt. The decoder still checks the full request and promotion evidence. -/
public theorem begin_completed {answer encoded : String}
    {p : VerifiedPromotion}
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : DecodesReceipt encoded p.receipt) :
    begin p.receipt.request answer = pure (.completed p.receipt) := by
  simp [begin, tag, checkedReceipt, read_receipt value, receiptView_verified]

section
set_option experimental.vcgen true

/-- A successful transaction can change the IO state. The completed decoder
returns the retained receipt at precisely that transaction's output state. -/
public theorem completed_transaction {transaction : IO String}
    {s t : ST.Internal.Void IO.RealWorld} {answer encoded : String} {p : VerifiedPromotion}
    (observed : transaction s = .ok answer t)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : DecodesReceipt encoded p.receipt) :
    (transaction >>= begin p.receipt.request) s = .ok (.completed p.receipt) t := by
  rw [EIO.bind_of_ok _ observed, begin_completed tag value]
  apply Triple.ok_of
  vcgen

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
  simp only [begin, tag, checkedReceipt, read_receipt value, pure_bind, refused]
  apply Triple.error_of
  vcgen

end

end Hydra.Completion.PromotionRoute.SqlObservation
