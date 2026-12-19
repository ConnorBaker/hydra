module

public import HydraQueue.DurableQueue.HeldRound
public import HydraCompletionSQLite.ResourceReserved
public import HydraQueueSQLite.DurableQueue.Cursor

namespace Hydra.Controller.DurableQueue.HeldRound.SQLite

open Hydra.Completion

/-- Preserve the entire comparison and its assignment, including a
superseded assignment that still holds capacity. -/
@[expose] public def grant (role : Role) (pin : LedgerLineage)
    (row : ResourceReservedSQLite.HeldGrant) : Grant role pin :=
  ⟨row.call, row.assignment⟩

/-- Use the existing SQLite fixed-bound round, including its saved marker. -/
public def read (sqlite ledger : System.FilePath) (role : Role) (pin : LedgerLineage)
    (batch : Nat) (after : Option String) : IO (Array (Grant role pin) × Option String) := do
  let (rows, marker) ← ResourceReservedSQLite.heldRound sqlite ledger role.last after batch
    role.first (some pin)
  return (rows.map (grant role pin), marker)

/-- No new cursor scope or persistence format. -/
public def openSource (sqlite ledger : System.FilePath) (role : Role) (pin : LedgerLineage)
    (batch : Nat) : IO (Source role pin) := do
  let observe ← match role with
    | .evaluation _ roster => SQLiteCursor.openEvaluationSweep sqlite ledger roster (some pin)
    | .realization _ _ claimants => SQLiteCursor.openRealizationSweep sqlite ledger claimants pin
  return ⟨observe, read sqlite ledger role pin batch⟩

end Hydra.Controller.DurableQueue.HeldRound.SQLite
