module

public import HydraCompletionSQLite.PromotionRoute
public import HydraCompletionPromotion.Route
public import HydraCompletionSql.PromotionJson
public import HydraCompletionSql.RouteObservation
public import HydraSqlSQLite.Client
public import HydraSqlApi.Batch
public import Lean.Data.Json
import all HydraCompletionSQLite.PromotionRoute
import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.RouteObservation
public import HydraSqlSQLiteLaws.Client

namespace Hydra.Completion.PromotionRoute.SQLite

open Lean (ToJson toJson)

open Hydra.Completion.Promotion

open Hydra.Sql.SQLite (initializeStoreLines queryLines)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Reopening and retrying the historical reservation recovers the first
checked receipt at the state returned by the actual SQLite batch. -/
public theorem completed_retry {executable path database : System.FilePath}
    {r s t : ST.Internal.Void IO.RealWorld} {answer encoded : String} {p : VerifiedPromotion}
    (opened : initializeStoreLines executable path schema r = .ok database s)
    (observed : queryLines executable database (reservationBatch p.receipt.request) false s =
      .ok answer t)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : SqlObservation.DecodesReceipt encoded p.receipt) :
    (openStore executable path >>= fun store => store.routes.begin p.receipt.request) r =
      .ok (.completed p.receipt) t := by
  have ready : openStore executable path r = .ok (connected executable database) s := by
    unfold openStore
    rw [EIO.bind_of_ok _ opened]
    apply Triple.ok_of
    vcgen
  rw [EIO.bind_of_ok _ ready]
  exact SqlObservation.completed_transaction observed tag value

end

end Hydra.Completion.PromotionRoute.SQLite
