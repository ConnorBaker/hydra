module

public import HydraCompletionSql.Codec
public import HydraCompletionSql.RouteObservation
public import HydraCompletionPromotion.Route
public import HydraCompletionSql.PromotionJson
public import HydraCompletionApi.Completion
public import HydraCompletionApi.GrantRecovery
public import HydraSqlApi.Batch
public import HydraSqlApi.Identifier
public import Lean.Data.Json
import all HydraCompletionSql.Codec
import all HydraCompletionSql.RouteObservation
public import HydraFoundationProof.WP

namespace Hydra.Completion.Sql

open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- A failed query propagates unchanged. Absence requires a successful
query returning the token for an unknown generation. -/
public theorem query_failed {α : Type} {action : IO α} {query : IO String}
    {parse : String → IO α} {s t : World} {err : IO.Error}
    (installed : action = (query >>= parse)) (failed : query s = .error err t) :
    action s = .error err t := by
  rw [installed, EIO.bind_of_error _ failed]

/-- Decode the observed status at the query's actual return boundary. -/
public theorem read_token {action : IO Observation} {query : IO String}
    {s t : World} {seen : Observation}
    (installed : action = (query >>= parseObservation))
    (returned : query s = .ok (observationToken seen) t) : action s = .ok seen t := by
  rw [installed, EIO.bind_of_ok _ returned]; apply Triple.ok_of
  unfold parseObservation observationToken
  cases seen with | terminal d => cases d <;> vcgen <;> grind [outcomeName] | _ => vcgen; grind

/-- Decode the comparison made by the successful transaction. -/
public theorem resolve_token {action : IO ResolveResult} {query : IO String}
    {s t : World} {receipt : ResolveResult}
    (installed : action = (query >>= parseResolveResult))
    (returned : query s = .ok (resolutionToken receipt) t) : action s = .ok receipt t := by
  rw [installed, EIO.bind_of_ok _ returned]; apply Triple.ok_of
  unfold parseResolveResult resolutionToken; cases receipt <;> vcgen <;> grind

end

end Hydra.Completion.Sql

namespace Hydra.Completion.PromotionRoute.SqlObservation

open Hydra.Completion.Promotion Hydra.WP Std.WP
open Lean (FromJson fromJson? Json)

private theorem read_receipt {encoded : String} {receipt : Receipt}
    (value : DecodesReceipt encoded receipt) : readJson encoded = pure receipt := by
  obtain ⟨_, _, blob, utf8, decoded⟩ := value; simp [readJson, readText, blob, utf8, decoded]

/-- Both route adapters pass the transaction result to this decoder. The
provider supplies the completed tag and an exact decoding of the retained
receipt. The decoder still checks the full request and promotion evidence. -/
public theorem begin_completed {answer encoded : String} {p : VerifiedPromotion}
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : DecodesReceipt encoded p.receipt) :
    begin p.receipt.request answer = pure (.completed p.receipt) := by
  simp [begin, tag, checkedReceipt, read_receipt value, receiptView_verified]

section
set_option experimental.vcgen true

/-- A successful transaction can change the IO state. The completed decoder
returns the retained receipt at precisely that transaction's output state. -/
public theorem completed_transaction {transaction : IO String}
    {s t : World} {answer encoded : String} {p : VerifiedPromotion}
    (observed : transaction s = .ok answer t)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : DecodesReceipt encoded p.receipt) :
    (transaction >>= begin p.receipt.request) s = .ok (.completed p.receipt) t := by
  rw [EIO.bind_of_ok _ observed, begin_completed tag value]; apply Triple.ok_of; vcgen

/-- A completed tag and a valid receipt for another request do not suffice. -/
public theorem begin_wrong_request {answer encoded : String} {p : VerifiedPromotion}
    {request : Request} (different : p.receipt.request ≠ request)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : DecodesReceipt encoded p.receipt) (s : World) :
    ∃ error, begin request answer s = .error error s := by
  have refused : receiptView? request p.receipt = none := by
    cases h : receiptView? request p.receipt with
    | none => rfl | some _ => exact (different (receiptView_exact h).2.1).elim
  refine ⟨invalid, ?_⟩
  simp only [begin, tag, checkedReceipt, read_receipt value, pure_bind, refused]
  apply Triple.error_of; vcgen

end

end Hydra.Completion.PromotionRoute.SqlObservation
