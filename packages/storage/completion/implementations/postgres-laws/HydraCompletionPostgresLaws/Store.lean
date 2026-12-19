module

public import HydraCompletionPostgres.Store
public import HydraAuthority.Discovery
public import HydraCompletionApi.Store
public import HydraCompletionPostgres.Gate
public import HydraSqlPostgres.Transaction
public import HydraCompletionSql.Codec
import all HydraCompletionPostgres.Store
import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.Codec

namespace Hydra.Completion.Postgres

open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Both basic operations use the configured writer client. In particular
the basic read uses the same transaction mode as the resolution. -/
public theorem basic_queries {exe : System.FilePath} {store : Store}
    {s t : ST.Internal.Void IO.RealWorld} (opened : openStore exe s = .ok store t) :
    (∀ k, store.read k = (commandTransaction { cmd := exe.toString }
      (readStatement k) false >>= Sql.parseObservation)) ∧
    ∀ k d, store.resolve k d = (commandTransaction { cmd := exe.toString }
      (basicResolution k d) false >>= Sql.parseResolveResult) := by
  apply Triple.of_ok opened
  unfold openStore openStoreWith
  vcgen <;> (subst_vars; rfl)

/-- A returned command result comes from the transaction for the actual
route and its independent pin. PostgreSQL and the client must faithfully
execute the batch on one connection and report failures. -/
public theorem pinned_command_success {scope statement result : String}
    {locate : IO (Option (Promotion.Route × Gate.Connection))}
    {expected : Promotion.Route → Option Gate.WriterPin}
    {s t : ST.Internal.Void IO.RealWorld}
    (ok : pinnedCommand scope locate expected statement s = .ok result t) :
    ∃ route connection pin u, locate s = .ok (some (route, connection)) u ∧
      expected route = some pin ∧
      Gate.pinnedTransaction connection scope route pin statement u = .ok result t := by
  apply Triple.of_ok ok
  unfold pinnedCommand
  vcgen
  subst_vars
  exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›⟩

/-- Opening the schema does not cache a successful check. Each operation
uses the same route lookup and pinned command, including reads and retries. -/
public theorem pinned_queries {scope : String}
    {locate : IO (Option (Promotion.Route × Gate.Connection))}
    {expected : Promotion.Route → Option Gate.WriterPin} {store : Store}
    {s t : ST.Internal.Void IO.RealWorld}
    (opened : openPinnedRoutedStore scope locate expected s = .ok store t) :
    let execute := pinnedCommand scope locate expected
    (∀ k, store.reserve k = (discard <| execute (basicReservation k))) ∧
    (∀ k, store.read k = (execute (readStatement k) >>= Sql.parseObservation)) ∧
    ∀ k outcome, store.resolve k outcome =
      (execute (basicResolution k outcome) >>= Sql.parseResolveResult) := by
  apply Triple.of_ok opened
  unfold openPinnedRoutedStore openStoreWith
  vcgen <;> (subst_vars; rfl)

/-- A grant on the opened store runs the ordinary read-write
transaction and passes its output to the same decoder as SQLite. -/
public theorem grant_query {exe : System.FilePath} {store : RecoverableStore}
    {s t : ST.Internal.Void IO.RealWorld} (opened : openRecoverableStore exe s = .ok store t)
    (k : Key) (op : UInt64) (req : GrantRecovery.Request UInt64 String) :
    store.grant k op req = (Sql.encodeDispatchDescriptor req.descriptor >>= fun descriptor =>
      commandTransaction { cmd := exe.toString } (grantQuery k op req descriptor) false >>=
        Sql.parseGrantResult) := by
  apply Triple.of_ok opened
  unfold openRecoverableStore
  vcgen
  subst_vars
  rfl

end

end Hydra.Completion.Postgres
