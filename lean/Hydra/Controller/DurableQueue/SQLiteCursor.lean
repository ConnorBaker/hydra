module

public import Init.System.IO
import Hydra.Completion.SQLiteHistory
import Hydra.Completion.Sql
import Lean.Data.Json

/-! A retained scan position for remote placement advice. Its revision
guards cursor movement by concurrent planners and grants remain separate. -/

namespace Hydra.Controller.DurableQueue

/-- One consideration cursor observation. Advancing compares with the exact
observed revision, even when an intervening scan has returned to this anchor. -/
public structure WindowCursor where
  /-- Start the next scan strictly after this generation identifier. -/
  after : Option String
  /-- Advance from this observation. A newer revision leaves the cursor unchanged. -/
  advance : String → IO Bool

namespace SQLiteCursor

open Hydra.Completion

private def schema : String := "
CREATE TABLE IF NOT EXISTS hydra_queue_window_cursor (
  scope BLOB PRIMARY KEY NOT NULL,
  revision INTEGER NOT NULL CHECK (revision >= 0),
  anchor BLOB CHECK (anchor IS NULL OR length(anchor) > 0),
  binding INTEGER NOT NULL DEFAULT 1 CHECK (binding = 1)
    REFERENCES hydra_queue_registration_binding(singleton)
) STRICT;"

private def advance (sqlite ledger : System.FilePath) (scope : String) (revision : Nat)
    (anchor : String) : IO Bool := do
  let encoded := Sql.encodeBlob anchor.toUTF8
  match ← SQLiteHistory.query sqlite ledger s!"
    BEGIN IMMEDIATE;
    UPDATE hydra_queue_window_cursor SET revision = revision + 1, anchor = X'{encoded}'
      WHERE scope = {scope} AND revision = {revision};
    SELECT changes();
    COMMIT;" with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "unexpected selection cursor comparison result")

private def observe (sqlite ledger : System.FilePath) (scope : String) : IO WindowCursor := do
  let row ← SQLiteHistory.query sqlite ledger s!"
    SELECT revision || ':' || lower(hex(anchor)) FROM hydra_queue_window_cursor
      WHERE scope = {scope};"
  let invalid := IO.userError "unexpected SQLite selection cursor observation"
  let [revision, anchor] := row.splitOn ":" | throw invalid
  let some revision := revision.toNat? | throw invalid
  let after ← if anchor.isEmpty then pure none else do
    let some id := Sql.decodeBlob anchor >>= String.fromUTF8? | throw invalid
    pure (some id)
  return ⟨after, advance sqlite ledger scope revision⟩

/-- Open one cursor in the already-bound queue ledger. The set of included
evaluation scopes matters here, and reordering that set preserves the cursor.
The ledger fixes the registration roles and reservation pool. -/
public def openScope (sqlite ledger : System.FilePath) (evaluationScopes : Array String) :
    IO (IO WindowCursor) := do
  let scope := Lean.toJson ("lexical-v1", evaluationScopes.qsort (fun x y => decide (x < y)))
  let scope := s!"X'{Sql.encodeBlob scope.compress.toUTF8}'"
  discard <| SQLiteHistory.query sqlite ledger s!"
    BEGIN IMMEDIATE;
    {schema}
    INSERT INTO hydra_queue_window_cursor (scope, revision) VALUES ({scope}, 0)
      ON CONFLICT (scope) DO NOTHING;
    COMMIT;"
  return observe sqlite ledger scope

end SQLiteCursor
end Hydra.Controller.DurableQueue
