module

public import HydraQueue.DurableQueue.HeldRound
public import HydraCompletionPostgres.ResourceReserved.HeldPage
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue.HeldRound.Postgres

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Hydra.Completion.ResourceReservation (Limit)

/-- Project a checked ordinary named page for consideration. The provider
checks the charge vector before the scheduler receives this projection. -/
@[expose] public def grant (role : Role) (pin : LedgerLineage) (row : HeldPage.Row) : Grant role pin :=
  ⟨row.call, row.assignment⟩

/-- A bounded observation only. The caller supplies the fixed range and
retains the provider cursor. This does not implement a durable round. -/
public def read (tx : Hydra.Sql.Postgres.Transaction) (role : Role) (pin : LedgerLineage)
    (pool : String) (limits : Array Limit) (after : Option HeldPage.Cursor) (batch : Nat) :
    IO (Array (Grant role pin) × Option HeldPage.Cursor) := do
  let (rows, cursor) ← HeldPage.read tx pin pool limits role.first role.last after batch .ordinary
  return (rows.toArray.map (grant role pin), cursor)

/-- A page has the provider's exact order, comparison inputs, assignments
and continuation, even if its final grant has since settled. -/
public theorem read_ok (tx : Hydra.Sql.Postgres.Transaction) (role : Role) (pin : LedgerLineage)
    (pool : String) (limits : Array Limit) (after : Option HeldPage.Cursor) (batch : Nat)
    {s t rows cursor} (ok : read tx role pin pool limits after batch s = .ok (rows, cursor) t) :
    ∃ originals, HeldPage.read tx pin pool limits role.first role.last after batch .ordinary s =
      .ok (originals, cursor) t ∧ rows = originals.toArray.map (grant role pin) := by
  unfold read at ok
  obtain ⟨⟨originals, _⟩, _, h, he⟩ := EST.bind_ok.mp ok
  cases he
  exact ⟨originals, h, rfl⟩

end Hydra.Controller.DurableQueue.HeldRound.Postgres
