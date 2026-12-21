module

public import HydraCompletionPostgres.Store
public import HydraAuthority.Discovery
public import HydraCompletionApi.Store
public import HydraCompletionPostgres.Gate
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraCompletionPostgres.ResourceReserved.HeldPage
public import HydraCompletionPostgres.ResourceReserved.Launch
public import HydraSqlPostgres.Transaction
public import HydraCompletionSql.Codec
import all HydraCompletionPostgres.Store
import all HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionPostgres.ResourceReserved.Decision
import all HydraCompletionPostgres.ResourceReserved.Launch
import all HydraCompletionPostgres.Launch
import all HydraCompletionPostgres.Evidence
import all HydraCompletionSql.Codec
import HydraSemantics.KeysetScan
public import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.Codec

namespace Hydra.Completion.Postgres

open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Both basic operations use the configured writer client. In particular
the basic read uses the same transaction mode as the resolution. -/
public theorem basic_queries {exe : System.FilePath} {store : Store} {s t : World}
    (opened : openStore exe s = .ok store t) :
    (∀ k, store.read k = (commandTransaction { cmd := exe.toString } (readStatement k) false >>= Sql.parseObservation)) ∧
    ∀ k d, store.resolve k d = (commandTransaction { cmd := exe.toString } (basicResolution k d) false >>= Sql.parseResolveResult) := by
  apply Triple.of_ok opened; unfold openStore openStoreWith; vcgen <;> (subst_vars; rfl)

/-- A returned command result comes from the transaction for the actual
route and its independent pin. PostgreSQL and the client must faithfully
execute the batch on one connection and report failures. -/
public theorem pinned_command_success {scope statement result : String}
    {locate : IO (Option (Promotion.Route × Gate.Connection))}
    {expected : Promotion.Route → Option Gate.WriterPin} {s t : World}
    (ok : pinnedCommand scope locate expected statement s = .ok result t) :
    ∃ route connection pin u, locate s = .ok (some (route, connection)) u ∧ expected route = some pin ∧
      Gate.pinnedTransaction connection scope route pin statement u = .ok result t := by
  apply Triple.of_ok ok; unfold pinnedCommand; vcgen; subst_vars; exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›⟩

/-- Opening the schema does not cache a successful check. Each operation
uses the same route lookup and pinned command, including reads and retries. -/
public theorem pinned_queries {scope : String} {locate : IO (Option (Promotion.Route × Gate.Connection))}
    {expected : Promotion.Route → Option Gate.WriterPin} {store : Store} {s t : World}
    (opened : openPinnedRoutedStore scope locate expected s = .ok store t) :
    let execute := pinnedCommand scope locate expected
    (∀ k, store.reserve k = (discard <| execute (basicReservation k))) ∧
    (∀ k, store.read k = (execute (readStatement k) >>= Sql.parseObservation)) ∧
    ∀ k outcome, store.resolve k outcome = (execute (basicResolution k outcome) >>= Sql.parseResolveResult) := by
  apply Triple.of_ok opened; unfold openPinnedRoutedStore openStoreWith; vcgen <;> (subst_vars; rfl)

/-- A grant on the opened store runs the ordinary read-write
transaction and passes its output to the same decoder as SQLite. -/
public theorem grant_query {exe : System.FilePath} {store : RecoverableStore} {s t : World}
    (opened : openRecoverableStore exe s = .ok store t) (k : Key) (op : UInt64) (req : GrantRecovery.Request UInt64 String) :
    store.grant k op req = (Sql.encodeDispatchDescriptor req.descriptor >>= fun descriptor =>
      commandTransaction { cmd := exe.toString } (grantQuery k op req descriptor) false >>= Sql.parseGrantResult) := by
  apply Triple.of_ok opened; unfold openRecoverableStore; vcgen; subst_vars; rfl

end

end Hydra.Completion.Postgres

namespace Hydra.Completion.ResourceReservedPostgres.Decision

open Lean (Json fromJson?)
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Successful point reads check assignment and comparison consistency. -/
public theorem read_consistent {tx : Postgres.Transaction} {pin : LedgerLineage}
    {pool : String} {limits : Array Limit} {call : Call} {mode : Mode} {result : View}
    {s t : World}
    (ok : read tx pin pool limits call mode s = .ok result t) :
    consistent call result := by
  apply Triple.of_ok ok; unfold read; vcgen; grind

end

/-- A granted receipt identifies either the exact current call with its
own physical hold, or a strictly older comparison. The older comparison's
hold is observable independently of the current winner's settlement. -/
public theorem granted {call : Call} {view : View} {a : Nat}
    (ok : consistent call view) (receipt : view.receipt = some (.recorded (.granted a))) :
    ∃ g, view.winner = some g ∧ view.entry.assignment = some g.row.assignment ∧
      ((g.row.call = call ∧ a = g.row.assignment ∧ view.charged = some g.held) ∨
       (g.row.call.operation ≠ call.operation ∧ a < g.row.assignment ∧ view.charged.isSome)) := by
  cases winner : view.winner with
  | none => simp [consistent, receipt, winner] at ok
  | some g =>
    simp only [consistent, receipt, winner, Option.map_some, Option.any_some, Bool.and_eq_true, beq_iff_eq] at ok
    refine ⟨g, rfl, ok.1.1, ?_⟩
    by_cases same : g.row.call.operation = call.operation <;> [left; right] <;> simp_all [and_assoc]

end Hydra.Completion.ResourceReservedPostgres.Decision

namespace Hydra.Completion.ResourceReservedPostgres.Launch

open Hydra.Agent.Recovery Hydra.Agent.RecoveryPostgres Hydra.WP Std.WP

/-- Grants, success decisions and the launch journal expose one history. -/
public theorem same_history (pool : Pool) :
    ∃ pin, pool.store.lineage = some pin ∧ pool.journal.lineage = some pin :=
  ⟨pool.adapter.lineage, rfl, rfl⟩

variable {pool : Pool} {key : Key} {d : GrantRecovery.Dispatch UInt64 UInt64 String}
    {s t : World}

/-- An exact reply in the pinned pool transaction. -/
public def Returned (pool : Pool) (sql reply : String) (s t : World) : Prop :=
  pool.adapter.execute sql false s = .ok reply t

/-- The exact call includes every component of the grant and both parts
of its execution identity. -/
public def ClaimReply (pool : Pool) (key : Key) (d : GrantRecovery.Dispatch UInt64 UInt64 String)
    (id : ExecutionIdentity) (s t : World) : Prop :=
  let descriptor := bytea (Sql.encodeBlob d.descriptor.toUTF8)
  let boundary := bytea (Sql.encodeBlob id.boundary.toUTF8)
  let occurrence := bytea (Sql.encodeBlob id.occurrence.toUTF8)
  Returned pool s!"
    SELECT {LaunchHistory.named.table}.claim_launch({key.request}, {key.generation}, {d.operation}, {d.claimant},
      '{d.assignment}', {descriptor}, {boundary}, {occurrence});" "acquired" s t

section
set_option experimental.vcgen true

/-- A fresh permission requires the acquisition reply to this exact
occurrence and dispatch in the pool's guarded transaction. -/
public theorem acquired {j : ManagedJournal UInt64 UInt64 String} {id : ExecutionIdentity}
    (exposed : pool.journal.managed = some j)
    (ok : j.claim key d id s = .ok .acquired t) :
    ClaimReply pool key d id s t := by
  simp only [Pool.journal, launchJournal, Option.some.injEq] at exposed; subst j; dsimp only at ok
  apply Triple.of_ReaderT_ok ok; unfold claimM Sql.encodeDispatchDescriptor encodePart
  (vcgen <;> simp_all [ClaimReply, Returned]); assumption

/-- The exact replay call received the retained success reply
for the supplied claimant, assignment and unmodified reference bytes. -/
public def ReplayReply (pool : Pool) (key : Key) (claimant : UInt64)
    (assignment : Authorized.Assignment) (value : ByteArray) (s t : World) : Prop :=
  let reference := s!"decode('{Sql.encodeBlob value}', 'hex')"
  Returned pool s!"
    SELECT {ResourceReservedPostgres.table}.resolve_recoverable_request({key.request}, {key.generation}, {claimant},
      '{assignment}', '{Sql.outcomeName (Evidenced.Decision.succeeded value).status}', {reference})" "already-committed" s t

/-- Only the exact replay reply can confirm an existing success. -/
public theorem replay {claimant : UInt64} {assignment : Authorized.Assignment} {value : ByteArray}
    (ok : pool.store.resolve key claimant assignment (.succeeded value) s = .ok .alreadyCommitted t) :
    ReplayReply pool key claimant assignment value s t := by
  simp only [Pool.store, Postgres.Evidence.resolve] at ok
  apply Triple.of_ok ok; unfold Sql.parseAuthorizedResolveResult; vcgen <;> simp_all [ReplayReply, Returned]

/-- A settlement targets only one held grant of this generation with the
specified assignment. It reports exactly one updated row. -/
public def SettlementReply (pool : Pool) (key : Key) (assignment : Authorized.Assignment)
    (s t : World) : Prop :=
  Returned pool (lock ++ s!"
    WITH settled AS (
      UPDATE {table}.slot_grants AS s SET held = false FROM {table}.recoverable_grants AS g
      WHERE (s.request_id, s.generation, s.operation) = (g.request_id, g.generation, g.operation)
        AND s.held AND (g.request_id, g.generation) = ({key.request}, {key.generation})
        AND g.assignment::text = '{assignment}' RETURNING 1)
    SELECT count(*) FROM settled") "1" s t

/-- A positive settlement result uses the exact guarded update. A repeat
that updates zero rows cannot count as another release. -/
public theorem released {assignment : Authorized.Assignment}
    (ok : pool.store.release key assignment s = .ok true t) :
    SettlementReply pool key assignment s t := by
  simp only [Pool.store, release] at ok; apply Triple.of_ok ok; (vcgen; simp_all [SettlementReply, Returned])

end

end Hydra.Completion.ResourceReservedPostgres.Launch

namespace Hydra.Completion.ResourceReservedPostgres.HeldPage

open Hydra.WP Std.WP

/-- A returned page retains the exact ordered calls and assignments and
the same window. Even an empty page requires a matching ledger and pool. -/
public theorem checked_ok {w : Window} {after : Option Position} {limit : Nat}
    {id : String} {binding : ByteArray} {observed rows : List Row} {next : Option Cursor}
    (ok : checked w after limit id binding observed = .ok (rows, next)) :
    id = w.history ∧ binding = w.binding ∧ rows = observed ∧ rows.length ≤ limit ∧
      (∀ r ∈ rows, w.contains after r ∧ r.exact w) ∧
      rows.IsChain (fun a b => a.position.before b.position = true) ∧
      next = rows.getLast?.map fun r => ⟨w, r.position⟩ := by
  unfold checked at ok; split at ok
  · rename_i pass; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at pass
    cases ok; exact ⟨pass.1.1.1.1, pass.1.1.1.2, rfl, pass.1.1.2, pass.1.2, pass.2, rfl⟩
  · cases ok

section
set_option experimental.vcgen true

/-- Every successful query uses a bounded page and the original range,
pool and history retained in any supplied cursor. -/
public theorem query_scope {tx : Postgres.Transaction} {w : Window} {cursor : Option Cursor}
    {limit : Nat} {s t : World} {reply : Observation}
    (ok : query tx w cursor limit s = .ok reply t) :
    0 < limit ∧ limit ≤ 1024 ∧ w.minimum ≤ w.maximum ∧
      ∀ c ∈ cursor, c.window = w ∧ w.minimum ≤ c.position.key.request ∧
        c.position.key.request ≤ w.maximum := by
  unfold query at ok; split at ok
  · rename_i valid; simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    exact ⟨valid.1.1.1.2, valid.1.1.2, valid.1.2, fun c mem => by obtain rfl : cursor = some c := mem; exact of_decide_eq_true valid.2⟩
  · exfalso; apply Triple.of_ok ok; vcgen

/-- Connect a live read to the single checked reader invocation. -/
public theorem read_ok {tx : Postgres.Transaction} {pin : LedgerLineage}
    {pool : String} {limits : Array ResourceReservation.Limit} {lo hi : UInt64} {mode : Mode}
    {after : Option Cursor} {n : Nat} {s t : World} {rows : List Row} {next : Option Cursor}
    (ok : read tx pin pool limits lo hi after n mode s = .ok (rows, next) t) :
    let w := window pin pool limits lo hi mode
    query tx w after n s = .ok ⟨w.history, w.binding, rows⟩ t ∧
      rows.length ≤ n ∧ (∀ r ∈ rows, w.contains (after.map Cursor.position) r ∧ r.exact w) ∧
      next = rows.getLast?.map fun r => ⟨w, r.position⟩ := by
  let w := window pin pool limits lo hi mode; unfold read at ok; split at ok
  · obtain ⟨obs, u, hq, hchk⟩ := EIO.bind_ok ok
    cases hc : checked w (after.map Cursor.position) n obs.history obs.binding obs.rows with
    | error _ => rw [hc] at hchk; exfalso; apply Triple.of_ok hchk; vcgen; simp_all
    | ok res =>
      rw [hc] at hchk; obtain ⟨rfl, rfl⟩ : res = (rows, next) ∧ u = t := by apply Triple.of_ok hchk; vcgen <;> simp_all
      rcases obs with ⟨id, bytes, actual⟩; obtain ⟨rfl, rfl, same, size, exact, _, cursor⟩ := checked_ok hc
      dsimp only at same; rw [← same] at hq; exact ⟨hq, size, exact, cursor⟩
  · exfalso; apply Triple.of_ok ok; vcgen

end

/-- The canonical order of all physical grant rows in one snapshot. -/
public def Ordered (rows : List Row) : Prop :=
  rows.Pairwise fun a b => a.position.before b.position ∧ ¬ b.position.before a.position

/-- Select charged comparisons in the inclusive request interval. The
membership test is independent of the current logical winner. -/
public def inventory (w : Window) (held : Row → Bool) (grants : List Row) : List Row :=
  grants.filter fun r => held r && w.contains none r

public theorem mem_inventory {w : Window} {held : Row → Bool} {grants : List Row} {r : Row} :
    r ∈ inventory w held grants ↔
      r ∈ grants ∧ held r ∧ w.minimum ≤ r.call.key.request ∧ r.call.key.request ≤ w.maximum := by
  simp [inventory, Window.contains]

/-- Pagination on a single ordered inventory neither skips nor duplicates a
grant. The provider must show its statement returns the indicated prefix.
A later statement may see a different inventory after release or admission. -/
public theorem continuation {w : Window} {held : Row → Bool} {grants : List Row}
    (ordered : Ordered grants) (n m : Nat) {r : Row}
    (last : ((inventory w held grants).take n).getLast? = some r) :
    let items := inventory w held grants
    items.take n ++ ((items.filter fun b => r.position.before b.position).take m) =
      items.take (n + m) :=
  Hydra.Semantics.KeysetScan.take_add_filter_lt (fun a b => a.position.before b.position)
    (inventory w held grants) n m (fun x => by simp [Position.before, Std.lt_irrefl])
    ((List.Pairwise.filter _ ordered).imp fun h => ⟨h.1, Bool.eq_false_iff.mpr h.2⟩) last

/-- The SQL correspondence obligation for this call. The snapshot supplies
the original successful comparisons and the physical holds in this history.
The SQL projection must preserve their association and ordered prefix. -/
public def Reflects (tx : Postgres.Transaction) (w : Window) (after : Option Cursor) (n : Nat)
    (s t : World) (held : Row → Bool) (grants : List Row) : Prop :=
  ∀ observed, query tx w after n s = .ok observed t →
    observed.rows = ((inventory w held grants).filter fun r =>
      after.all (fun c => c.position.before r.position)).take n

/-- Two successful reads over the same ordered inventory return its
combined prefix. Changing holds can invalidate a common snapshot.
Independent statement snapshots alone do not imply both prefix equations. -/
public theorem pages {tx : Postgres.Transaction} {pin : LedgerLineage} {pool : String}
    {limits : Array ResourceReservation.Limit} {lo hi : UInt64} {mode : Mode} {n m : Nat} {s t u v : World}
    {rows rest : List Row} {cursor : Cursor} {next : Option Cursor} {held : Row → Bool} {grants : List Row}
    (ordered : Ordered grants) (first : read tx pin pool limits lo hi none n mode s = .ok (rows, some cursor) t)
    (second : read tx pin pool limits lo hi (some cursor) m mode u = .ok (rest, next) v)
    (prefix₁ : Reflects tx (window pin pool limits lo hi mode) none n s t held grants)
    (prefix₂ : Reflects tx (window pin pool limits lo hi mode) (some cursor) m u v held grants) :
    rows ++ rest = (inventory (window pin pool limits lo hi mode) held grants).take (n + m) := by
  obtain ⟨observed, _, _, saved⟩ := read_ok first
  have left := prefix₁ _ observed; have right := prefix₂ _ (read_ok second).1
  simp only [Option.all_none, List.filter_true] at left; simp only [Option.all_some] at right
  obtain ⟨last, lastEq, rfl⟩ := Option.map_eq_some_iff.mp saved.symm
  rw [left] at lastEq ⊢; rw [right]; exact continuation ordered n m lastEq

end Hydra.Completion.ResourceReservedPostgres.HeldPage
