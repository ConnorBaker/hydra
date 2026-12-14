module

public import HydraCompletionApi.Reserved
import HydraCompletionSql.SQLiteHistory
import HydraCompletionSql.Codec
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
  /-- Visit requests in their supplied order when the source is an indexed page. -/
  orderedPage : Bool := false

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

private def advance (execute : String → IO String) (scope : String) (revision : Nat)
    (anchor : String) : IO Bool := do
  let encoded := Sql.encodeBlob anchor.toUTF8
  match ← execute s!"
    BEGIN IMMEDIATE;
    UPDATE hydra_queue_window_cursor SET revision = revision + 1, anchor = X'{encoded}'
      WHERE scope = {scope} AND revision = {revision};
    SELECT changes();
    COMMIT;" with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "unexpected selection cursor comparison result")

private def observe (execute : String → IO String) (scope : String) : IO WindowCursor := do
  let row ← execute s!"
    SELECT revision || ':' || lower(hex(anchor)) FROM hydra_queue_window_cursor
      WHERE scope = {scope};"
  let invalid := IO.userError "unexpected SQLite selection cursor observation"
  let [revision, anchor] := row.splitOn ":" | throw invalid
  let some revision := revision.toNat? | throw invalid
  let after ← if anchor.isEmpty then pure none else do
    let some id := Sql.decodeBlob anchor >>= String.fromUTF8? | throw invalid
    pure (some id)
  return { after, advance := advance execute scope revision }

private def openCursor (sqlite ledger : System.FilePath) (scope : Lean.Json)
    (lineage : Option LedgerLineage := none) : IO (IO WindowCursor) := do
  let execute := match lineage with
    | some pin => SQLiteHistory.queryPinned pin sqlite ledger
    | none => fun sql => SQLiteHistory.query sqlite ledger sql
  let scope := s!"X'{Sql.encodeBlob scope.compress.toUTF8}'"
  discard <| execute s!"
    BEGIN IMMEDIATE;
    {schema}
    INSERT INTO hydra_queue_window_cursor (scope, revision) VALUES ({scope}, 0)
      ON CONFLICT (scope) DO NOTHING;
    COMMIT;"
  return observe execute scope

/-- Open one cursor in the already-bound queue ledger. The set of included
evaluation scopes matters here, and reordering that set preserves the cursor.
The ledger fixes the registration roles and reservation pool. -/
public def openScope (sqlite ledger : System.FilePath) (evaluationScopes : Array String) :
    IO (IO WindowCursor) :=
  openCursor sqlite ledger (Lean.toJson ("lexical-v1", evaluationScopes.qsort (· < ·)))

/-- Open the independent keyset-enrollment scan for a canonically ordered
set of evaluation scopes and the realization registry. -/
public def openRegistrationPages (sqlite ledger : System.FilePath) (evaluationScopes : Array String) :
    IO (IO WindowCursor) :=
  openCursor sqlite ledger (Lean.toJson ("registrations-v1", evaluationScopes.qsort (· < ·)))

/-- Open a held-evaluation scan cursor distinct from planning cursors. The
scope consists of a roster's stable route names and principals. Version
two starts fresh because the old marker had no round boundary. -/
public def openEvaluationSweep (sqlite ledger : System.FilePath) (roster : Array (String × String))
    (lineage : Option LedgerLineage := none) :
    IO (IO WindowCursor) :=
  openCursor sqlite ledger (Lean.toJson ("held-evaluation-v2", roster.qsort (fun left right => left.1 < right.1)))
    lineage

/-- Open a held-realization scan for a stable set of worker principals.
Version two leaves the old, unbounded cursor untouched. -/
public def openRealizationSweep (sqlite ledger : System.FilePath) (claimants : Array UInt64)
    (lineage : LedgerLineage) : IO (IO WindowCursor) :=
  openCursor sqlite ledger (Lean.toJson ("held-realization-v2", claimants.qsort (· < ·))) (some lineage)

/-- Open the report scan under this ledger's fixed selection policy. The
bounded scan starts afresh on upgrade. Per-grant report positions survive. -/
public def openReportSweep (sqlite ledger : System.FilePath) : IO (IO WindowCursor) :=
  openCursor sqlite ledger (Lean.toJson "headless-selected-reports-v2")

end SQLiteCursor
end Hydra.Controller.DurableQueue
