module

public import HydraQueueSQLite.DurableQueue.HeldRound
public import HydraQueue.DurableQueue.HeldRound
public import HydraCompletionSQLite.ResourceReserved
public import HydraQueueSQLite.DurableQueue.Cursor
public import HydraFoundationProof.WP
import all HydraQueueSQLite.DurableQueue.HeldRound
public import HydraQueueLaws.DurableQueue.HeldRound

namespace Hydra.Controller.DurableQueue.HeldRound.SQLite

open Hydra.Completion
open Hydra.WP Std.WP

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
    obtain ⟨observe, _, h, he⟩ := EIO.bind_ok ok
    dsimp only at he
    rw [EIO.pure_eq] at he
    cases he
    exact ⟨rfl, h⟩)

/-- The successful read preserved order and marker at the exact IO cut. -/
public theorem read_ok (sqlite ledger : System.FilePath) (role : Role) (pin : LedgerLineage)
    (batch : Nat) (after : Option String) {s t rows marker}
    (ok : read sqlite ledger role pin batch after s = .ok (rows, marker) t) :
    ∃ originals, ResourceReservedSQLite.heldRound sqlite ledger role.last after batch role.first
      (some pin) s = .ok (originals, marker) t ∧ rows = originals.map (grant role pin) := by
  unfold read at ok
  obtain ⟨⟨originals, _⟩, _, h, he⟩ := EIO.bind_ok ok
  dsimp only at he
  rw [EIO.pure_eq] at he
  cases he
  exact ⟨originals, h, rfl⟩

end Hydra.Controller.DurableQueue.HeldRound.SQLite
