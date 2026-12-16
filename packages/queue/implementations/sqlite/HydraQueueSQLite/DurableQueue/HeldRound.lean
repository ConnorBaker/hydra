module

public import HydraQueue.DurableQueue.HeldRound
public import HydraCompletionSQLite.ResourceReserved
public import HydraQueueSQLite.DurableQueue.Cursor
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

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

/-- Opening binds the same ledger and role to the read and its cursor.
The returned observer is exactly the one opened for this roster. -/
public theorem openSource_ok (sqlite ledger : System.FilePath) (role : Role) (pin : LedgerLineage)
    (batch : Nat) {s t source}
    (ok : openSource sqlite ledger role pin batch s = .ok source t) :
    source.read = read sqlite ledger role pin batch ∧
    (match role with
     | .evaluation _ roster => SQLiteCursor.openEvaluationSweep sqlite ledger roster (some pin)
     | .realization _ _ claimants => SQLiteCursor.openRealizationSweep sqlite ledger claimants pin)
      s = .ok source.observe t := by
  unfold openSource at ok
  cases role <;> (
    obtain ⟨observe, _, h, he⟩ := EST.bind_ok.mp ok
    cases he
    exact ⟨rfl, h⟩)

/-- The successful read preserved order and marker at the exact IO cut. -/
public theorem read_ok (sqlite ledger : System.FilePath) (role : Role) (pin : LedgerLineage)
    (batch : Nat) (after : Option String) {s t rows marker}
    (ok : read sqlite ledger role pin batch after s = .ok (rows, marker) t) :
    ∃ originals, ResourceReservedSQLite.heldRound sqlite ledger role.last after batch role.first
      (some pin) s = .ok (originals, marker) t ∧ rows = originals.map (grant role pin) := by
  unfold read at ok
  obtain ⟨⟨originals, _⟩, _, h, he⟩ := EST.bind_ok.mp ok
  cases he
  exact ⟨originals, h, rfl⟩

end Hydra.Controller.DurableQueue.HeldRound.SQLite
