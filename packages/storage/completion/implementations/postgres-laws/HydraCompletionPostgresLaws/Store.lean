module

public import HydraCompletionPostgres.Store
public import HydraAuthority.Discovery
public import HydraCompletionApi.Store
public import HydraCompletionPostgres.Gate
public import HydraCompletionPostgres.ResourceReserved
public import HydraSqlPostgres.Transaction
public import HydraSqlPostgres.Codec
public import HydraCompletionSql.Codec
import all HydraCompletionPostgres.Store
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
public import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.Codec

namespace Hydra.Completion.Postgres

open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Both basic operations use the supplied writer runner. -/
public theorem basic_queries {execute : String → IO String} {store : Store} {s t : World}
    (opened : openStoreWith execute s = .ok store t) :
    (∀ k, store.read k = (execute (readStatement k) >>= Sql.parseObservation)) ∧
    ∀ k d, store.resolve k d = (execute (basicResolution k d) >>= Sql.parseResolveResult) := by
  apply Triple.of_ok opened; unfold openStoreWith; vcgen <;> subst_vars
  · exact (Sql.mkBasicStore_queries _ _ _).1 _
  · exact (Sql.mkBasicStore_queries _ _ _).2 _ _

end

end Hydra.Completion.Postgres

namespace Hydra.Completion.ResourceReservedPostgres.Decision

open Lean (Json fromJson?)
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Successful point reads check assignment and comparison consistency. -/
public theorem read_consistent {tx : Hydra.Sql.Postgres.Transaction} {pin : LedgerLineage}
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
