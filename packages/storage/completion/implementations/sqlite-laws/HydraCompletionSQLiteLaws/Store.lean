module

public import HydraCompletionSQLite.Store
public import HydraCompletionSQLite.PromotionRoute
public import HydraCompletionPromotion.Route
public import HydraCompletionSql.PromotionJson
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
public import HydraCompletionSqlLaws.RouteObservation
public import HydraSqlSQLiteLaws.Client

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
  exact ⟨_, ‹_›, fun _ => rfl, fun _ _ => rfl⟩

/-- Every resolution on this store executes the ordinary guarded transaction
on the path obtained at open and passes its text to the shared decoder. -/
public theorem resolution_query {exe db : System.FilePath} {store : RecoverableStore}
    {s t : World} (opened : openRecoverableStore exe db s = .ok store t) :
    ∃ path, Hydra.Sql.SQLite.initializeStoreLines exe db (recoverableSchema "hydra_recoverable") s =
      .ok path t ∧ ∀ (k : Key) (who : UInt64) (a : Authorized.Assignment) (d : Outcome),
      store.resolve k who a d =
        (Hydra.Sql.SQLite.queryLines exe path (resolutionBatch k who a d) >>= Sql.parseAuthorizedResolveResult) := by
  apply Triple.of_ok opened; unfold openRecoverableStore; vcgen; subst_vars
  refine ⟨_, ‹_›, fun k who a d => ?_⟩
  change resolveRecoverable exe _ tablePrefix k who a d = _
  simp only [resolveRecoverable, resolveRecoverableUsing, resolveUsing, resolutionBatch, pure_bind]

private theorem parse_iff (text : String) (s t : World) (answer : Authorized.ResolveResult) :
    Sql.parseAuthorizedResolveResult text s = .ok answer t ↔
      text = resolutionToken answer ∧ s = t := by
  unfold Sql.parseAuthorizedResolveResult; apply Triple.iff_ok
  vcgen <;> cases answer <;> simp_all [resolutionToken]

/-- Each typed resolution on an opened store requires the exact input
exchange on the initialized file, including the marker after COMMIT. -/
public theorem resolve_returned_iff {exe db : System.FilePath} {store : RecoverableStore}
    {start opened : World}
    (init : openRecoverableStore exe db start = .ok store opened) :
    ∃ path, initializeStoreLines exe db (recoverableSchema "hydra_recoverable") start = .ok path opened ∧
      ∀ (k : Key) (who : UInt64) (a : Authorized.Assignment) (d : Outcome)
        (s t : World) (answer : Authorized.ResolveResult),
        store.resolve k who a d s = .ok answer t ↔
          ∃ output, Hydra.Sql.SQLite.linesInput exe path (resolutionBatch k who a d) s = .ok output t ∧
            Hydra.Sql.SQLite.markedReply output (resolutionToken answer) := by
  obtain ⟨path, openedPath, eq⟩ := resolution_query init
  refine ⟨path, openedPath, fun k who a d s t answer => ?_⟩
  rw [eq, ← Hydra.Sql.SQLite.queryLines_returned_iff _ _ _ _ (by cases answer <;> decide)]
  constructor
  · intro h; obtain ⟨_, _, hquery, hparse⟩ := EIO.bind_ok h
    obtain ⟨rfl, rfl⟩ := (parse_iff ..).mp hparse; exact hquery
  · intro h; rw [EIO.bind_of_ok _ h]; exact (parse_iff ..).mpr ⟨rfl, rfl⟩

/-- The opened ordinary store validates the descriptor before sending
the grant batch to the initialized file, then decodes its receipt. -/
public theorem grant_query {exe db : System.FilePath} {store : RecoverableStore}
    {s t : World} (opened : openRecoverableStore exe db s = .ok store t) :
    ∃ path, initializeStoreLines exe db (recoverableSchema "hydra_recoverable") s = .ok path t ∧
      ∀ (k : Key) (op : UInt64) (req : GrantRecovery.Request UInt64 String),
        store.grant k op req = (Sql.encodeDispatchDescriptor req.descriptor >>= fun descriptor =>
          queryLines exe path (grantBatch "hydra_recoverable" k op req descriptor) >>=
            Sql.parseGrantResult) := by
  apply Triple.of_ok opened; unfold openRecoverableStore; vcgen; subst_vars
  exact ⟨_, ‹_›, fun _ _ _ => rfl⟩

end

end Hydra.Completion.SQLite
