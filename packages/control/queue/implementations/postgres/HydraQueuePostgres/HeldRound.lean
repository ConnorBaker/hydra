module

public import HydraQueue.DurableQueue.HeldRound
public import HydraCompletionPostgres.ResourceReserved.HeldPage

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

end Hydra.Controller.DurableQueue.HeldRound.Postgres
