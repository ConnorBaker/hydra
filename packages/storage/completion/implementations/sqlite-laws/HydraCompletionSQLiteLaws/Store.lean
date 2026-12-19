module

public import HydraCompletionSQLite.Store
public import HydraAuthority.Discovery
public import HydraCompletionApi.Store
public import HydraCompletionSql.Codec
public import HydraCompletionSQLite.History
import all HydraCompletionSql.Codec
import all HydraCompletionSQLite.History
import all HydraCompletionSQLite.Store
import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.Codec
public import HydraSqlSQLiteLaws.Client

namespace Hydra.Completion.SQLite

open SQLiteHistory

open Hydra.Sql.SQLite (queryLines initializeStoreLines)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- The installed callbacks share the path returned by initialization.
Each decodes only a successful client answer. -/
public theorem basic_queries {exe db : System.FilePath} {store : Store}
    {s t : ST.Internal.Void IO.RealWorld} (opened : openStore exe db s = .ok store t) :
    ∃ path, initializeStoreLines exe db basicSchema s = .ok path t ∧
      (∀ k, store.read k = (query exe path (readStatement k) >>= Sql.parseObservation)) ∧
      ∀ k d, store.resolve k d =
        (queryLines exe path (basicResolution k d) >>= Sql.parseResolveResult) := by
  apply Triple.of_ok opened
  unfold openStore
  vcgen
  subst_vars
  exact ⟨_, ‹_›, fun _ => rfl, fun _ _ => rfl⟩

/-- Every resolution on this store executes the ordinary guarded transaction
on the path obtained at open and passes its text to the shared decoder. -/
public theorem resolution_query {exe db : System.FilePath} {store : RecoverableStore}
    {s t : ST.Internal.Void IO.RealWorld} (opened : openRecoverableStore exe db s = .ok store t) :
    ∃ path, Hydra.Sql.SQLite.initializeStoreLines exe db (recoverableSchema "hydra_recoverable") s =
      .ok path t ∧ ∀ (k : Key) (who : UInt64) (a : Authorized.Assignment) (d : Outcome),
      store.resolve k who a d =
        (Hydra.Sql.SQLite.queryLines exe path (resolutionBatch k who a d) >>= Sql.parseAuthorizedResolveResult) := by
  apply Triple.of_ok opened
  unfold openRecoverableStore
  vcgen
  subst_vars
  refine ⟨_, ‹_›, ?_⟩
  intro k who a d
  change resolveRecoverable exe _ tablePrefix k who a d = _
  simp only [resolveRecoverable, resolveRecoverableUsing, resolveUsing, resolutionBatch, pure_bind]

private theorem parse_iff (text : String) (s t : ST.Internal.Void IO.RealWorld)
    (answer : Authorized.ResolveResult) :
    Sql.parseAuthorizedResolveResult text s = .ok answer t ↔
      text = resolutionToken answer ∧ s = t := by
  unfold Sql.parseAuthorizedResolveResult
  apply Triple.iff_ok
  vcgen <;> cases answer <;> simp_all [resolutionToken]

/-- Each typed resolution on an opened store requires the exact input
exchange on the initialized file, including the marker after COMMIT. -/
public theorem resolve_returned_iff {exe db : System.FilePath} {store : RecoverableStore}
    {start opened : ST.Internal.Void IO.RealWorld}
    (init : openRecoverableStore exe db start = .ok store opened) :
    ∃ path, initializeStoreLines exe db (recoverableSchema "hydra_recoverable") start = .ok path opened ∧
      ∀ (k : Key) (who : UInt64) (a : Authorized.Assignment) (d : Outcome)
        (s t : ST.Internal.Void IO.RealWorld) (answer : Authorized.ResolveResult),
        store.resolve k who a d s = .ok answer t ↔
          ∃ output, Hydra.Sql.SQLite.linesInput exe path (resolutionBatch k who a d) s = .ok output t ∧
            Hydra.Sql.SQLite.markedReply output (resolutionToken answer) := by
  obtain ⟨path, openedPath, eq⟩ := resolution_query init
  refine ⟨path, openedPath, ?_⟩
  intro k who a d s t answer
  rw [eq, ← Hydra.Sql.SQLite.queryLines_returned_iff _ _ _ _ (by cases answer <;> decide)]
  constructor
  · intro h
    have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : World}
        (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
      apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    obtain ⟨output, u, hquery, hparse⟩ := step h
    rw [parse_iff] at hparse
    obtain ⟨rfl, rfl⟩ := hparse
    exact hquery
  · intro h
    rw [EIO.bind_of_ok _ h]
    exact (parse_iff _ _ _ _).mpr ⟨rfl, rfl⟩

/-- The opened ordinary store validates the descriptor before sending
the grant batch to the initialized file, then decodes its receipt. -/
public theorem grant_query {exe db : System.FilePath} {store : RecoverableStore}
    {s t : ST.Internal.Void IO.RealWorld} (opened : openRecoverableStore exe db s = .ok store t) :
    ∃ path, initializeStoreLines exe db (recoverableSchema "hydra_recoverable") s = .ok path t ∧
      ∀ (k : Key) (op : UInt64) (req : GrantRecovery.Request UInt64 String),
        store.grant k op req = (Sql.encodeDispatchDescriptor req.descriptor >>= fun descriptor =>
          queryLines exe path (grantBatch "hydra_recoverable" k op req descriptor) >>=
            Sql.parseGrantResult) := by
  apply Triple.of_ok opened
  unfold openRecoverableStore
  vcgen
  subst_vars
  exact ⟨_, ‹_›, fun _ _ _ => rfl⟩

end

end Hydra.Completion.SQLite
