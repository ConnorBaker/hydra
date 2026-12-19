module

public import HydraCompletionPostgres.PromotionRoute
public import HydraSqlPostgres.Transaction
public import HydraCompletionPromotion.Route
public import HydraCompletionSql.PromotionJson
public import HydraCompletionSql.RouteObservation
import all HydraCompletionPostgres.PromotionRoute
import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.RouteObservation

namespace Hydra.Completion.PromotionRoute.Postgres

open Hydra.Sql.Postgres (Transaction)

open Hydra.Completion.Promotion

open Lean (FromJson ToJson toJson)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Feed the observed reply from that named reservation transaction to
the decoder after opening the schema on the same logical database. -/
public theorem completed_retry {execute : Transaction} {identity : Identity}
    {r s t : ST.Internal.Void IO.RealWorld} {opened answer encoded : String} {p : VerifiedPromotion}
    (ready : namedTransaction execute identity schema false r = .ok opened s)
    (observed : namedTransaction execute identity (reservationQuery p.receipt.request) false s =
      .ok answer t)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : SqlObservation.DecodesReceipt encoded p.receipt) :
    (openNamed execute identity >>= fun store => store.routes.begin p.receipt.request) r =
      .ok (.completed p.receipt) t := by
  let sql := namedTransaction execute identity
  have store : openNamed execute identity r =
      .ok ⟨provision sql, readView sql, ⟨begin sql, install sql⟩⟩ s := by
    unfold openNamed openWith
    dsimp only [sql]
    unfold namedTransaction at ready ⊢
    rw [EIO.bind_of_ok _ ready]
    apply Triple.ok_of
    vcgen
  rw [EIO.bind_of_ok _ store]
  exact SqlObservation.completed_transaction observed tag value

end

end Hydra.Completion.PromotionRoute.Postgres
