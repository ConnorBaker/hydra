module

public import HydraQueuePostgres.HeldRound
public import HydraQueue.DurableQueue.HeldRound
public import HydraCompletionPostgres.ResourceReserved.HeldPage
import HydraFoundationProof.WP
import all HydraQueuePostgres.HeldRound
public import HydraQueueLaws.DurableQueue.HeldRound

namespace Hydra.Controller.DurableQueue.HeldRound.Postgres

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres

open Hydra.Completion.ResourceReservation (Limit)

open Hydra.WP Std.WP

/-- A page has the provider's exact order, comparison inputs, assignments
and continuation, even if its final grant has since settled. -/
public theorem read_ok (tx : Hydra.Sql.Postgres.Transaction) (role : Role) (pin : LedgerLineage)
    (pool : String) (limits : Array Limit) (after : Option HeldPage.Cursor) (batch : Nat)
    {s t rows cursor} (ok : read tx role pin pool limits after batch s = .ok (rows, cursor) t) :
    ∃ originals, HeldPage.read tx pin pool limits role.first role.last after batch .ordinary s =
      .ok (originals, cursor) t ∧ rows = originals.toArray.map (grant role pin) := by
  apply Triple.of_ok ok
  unfold read
  set_option experimental.vcgen true in vcgen
  grind

end Hydra.Controller.DurableQueue.HeldRound.Postgres
