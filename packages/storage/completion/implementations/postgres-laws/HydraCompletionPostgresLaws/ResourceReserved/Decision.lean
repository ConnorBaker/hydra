module

public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionPostgres.Store
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionPostgres.ResourceReserved.Decision
import HydraFoundationProof.WP
public import HydraCompletionPostgresLaws.Store

namespace Hydra.Completion.ResourceReservedPostgres.Decision

open Lean (Json fromJson?)

open Hydra.Completion.ResourceReservation (Limit)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Successful point reads check assignment and comparison consistency. -/
public theorem read_consistent {tx : Postgres.Transaction} {pin : LedgerLineage}
    {pool : String} {limits : Array Limit} {call : Call} {mode : Mode} {result : View}
    {s t : ST.Internal.Void IO.RealWorld}
    (ok : read tx pin pool limits call mode s = .ok result t) :
    consistent call result := by
  apply Triple.of_ok ok
  unfold read
  vcgen; grind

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
    simp only [consistent, receipt, winner, Option.map_some, Option.any_some,
      Bool.and_eq_true, beq_iff_eq] at ok
    refine ⟨g, rfl, ok.1.1, ?_⟩
    by_cases same : g.row.call.operation = call.operation
    · left
      simpa [same, and_assoc] using ok.2
    · right
      exact ⟨same, by simpa [same] using ok.2⟩

end Hydra.Completion.ResourceReservedPostgres.Decision
