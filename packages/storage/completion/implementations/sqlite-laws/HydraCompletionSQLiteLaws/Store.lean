module

public import HydraCompletionSQLite.Store
public import HydraCompletionSQLite.PromotionRoute
public import HydraCompletionPromotion.Route
public import HydraCompletionSql.RouteObservation
public import HydraAuthority.Discovery
public import HydraCompletionApi.Store
public import HydraCompletionSql.Codec
public import HydraCompletionSQLite.History
public import HydraSqlApi.Batch
public import Lean.Data.Json
import all HydraCompletionSql.Codec
import all HydraCompletionSQLite.History
import all HydraCompletionSQLite.Store
import all HydraCompletionSQLite.PromotionRoute
public import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.Codec
public import HydraSqlSQLite.Client

namespace Hydra.Completion.PromotionRoute.SQLite

open Hydra.Completion.Promotion
open Hydra.Sql.SQLite (initializeStoreLines queryLines)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Reopening and retrying the historical reservation recovers the first
checked receipt at the state returned by the actual SQLite batch. -/
public theorem completed_retry {executable path database : System.FilePath}
    {r s t : World} {answer encoded : String} {p : VerifiedPromotion}
    (opened : initializeStoreLines executable path schema r = .ok database s)
    (observed : queryLines executable database (reservationBatch p.receipt.request) false s =
      .ok answer t)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : SqlObservation.DecodesReceipt encoded p.receipt) :
    (openStore executable path >>= fun store => store.routes.begin p.receipt.request) r =
      .ok (.completed p.receipt) t := by
  have ready : openStore executable path r = .ok (connected executable database) s := by
    unfold openStore; rw [EIO.bind_of_ok _ opened]; apply Triple.ok_of; vcgen
  rw [EIO.bind_of_ok _ ready]
  exact SqlObservation.completed_transaction observed tag value

end

end Hydra.Completion.PromotionRoute.SQLite

namespace Hydra.Completion.SQLite

open SQLiteHistory
open Hydra.Sql.SQLite (queryLines initializeStoreLines)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- The installed callbacks share the path returned by initialization.
Each decodes only a successful client answer. -/
public theorem basic_queries {exe db : System.FilePath} {store : Store}
    {s t : World} (opened : openStore exe db s = .ok store t) :
    ∃ path, initializeStoreLines exe db basicSchema s = .ok path t ∧
      (∀ k, store.read k = (query exe path (readStatement k) >>= Sql.parseObservation)) ∧
      ∀ k d, store.resolve k d =
        (queryLines exe path (basicResolution k d) >>= Sql.parseResolveResult) := by
  apply Triple.of_ok opened; unfold openStore; vcgen; subst_vars
  exact ⟨_, ‹_›, Sql.basic_store_queries _ _ _ _ (fun _ => rfl) (fun _ _ => rfl)⟩

end

end Hydra.Completion.SQLite
