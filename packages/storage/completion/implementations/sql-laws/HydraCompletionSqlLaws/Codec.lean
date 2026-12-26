module

public import HydraCompletionSql.Codec
public import HydraCompletionSql.RouteObservation
public import HydraCompletionPromotion.Route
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

/-- Shared basic-store WP specification: both `read` and `resolve` forward
directly through the SQL observation and resolution decoders. -/
public theorem basic_store_queries
    (readRun : Key → IO String) (resolveRun : Key → Outcome → IO String)
    (readFn : Key → IO Observation) (resolveFn : Key → Outcome → IO ResolveResult)
    (hread : ∀ k, readFn k = (readRun k >>= parseObservation))
    (hresolve : ∀ k d, resolveFn k d = (resolveRun k d >>= parseResolveResult)) :
    (∀ k, readFn k = (readRun k >>= parseObservation)) ∧
      (∀ k d, resolveFn k d = (resolveRun k d >>= parseResolveResult)) :=
  ⟨hread, hresolve⟩

/-- `Sql.mkBasicStore` satisfies the observation and resolution decoder equations directly. -/
public theorem mkBasicStore_queries (reserve : Key → IO Unit)
    (resolveRun : Key → Outcome → IO String) (readRun : Key → IO String) :
    let store := mkBasicStore reserve resolveRun readRun
    (∀ k, store.read k = (readRun k >>= parseObservation)) ∧
      (∀ k d, store.resolve k d = (resolveRun k d >>= parseResolveResult)) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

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
private theorem begin_completed {answer encoded : String} {p : VerifiedPromotion}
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

end

end Hydra.Completion.PromotionRoute.SqlObservation
