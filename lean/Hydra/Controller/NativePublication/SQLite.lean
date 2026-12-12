module

public import Hydra.Controller.NativePublication
import all Hydra.Controller.NativePublication
import Hydra.Completion.Sql
import Hydra.Completion.SQLiteHistory

/-! Persist the publication reference beside the original SQLite native
result. Read and commit each check the terminal grant and exact receipt. -/

namespace Hydra.Controller.NativePublication.SQLite

open Hydra.Completion

private def schema := "
CREATE TABLE IF NOT EXISTS hydra_native_publications (
  request_id TEXT NOT NULL,
  generation TEXT NOT NULL,
  native_result BLOB NOT NULL CHECK (length(native_result) BETWEEN 1 AND 16384),
  retention_reference BLOB NOT NULL CHECK (length(retention_reference) BETWEEN 1 AND 16384),
  PRIMARY KEY (request_id, generation),
  FOREIGN KEY (request_id, generation)
    REFERENCES hydra_reserved_evidenced_requests (request_id, generation)
) STRICT;"

private def tablePrefix := "hydra_reserved_evidenced"

private def terminal (result : Completed) : IO String := do
  let dispatch := result.handle.dispatch
  let descriptor ← Sql.encodeDispatchDescriptor dispatch.descriptor
  return s!"
    SELECT r.request_id, r.generation, r.success_reference
    FROM {tablePrefix}_requests AS r {SQLiteHistory.winningGrantJoin tablePrefix}
    WHERE {SQLiteHistory.keyCondition result.handle.key "r."}
      AND r.state = 'succeeded' AND r.success_reference = X'{Sql.encodeBlob result.receipt.encode}'
      AND g.operation = '{dispatch.operation}' AND g.claimant = '{dispatch.claimant}'
      AND g.assignment = '{dispatch.assignment}' AND g.descriptor = X'{descriptor}'"

private def read (execute : String → IO String) (result : Completed) : IO (Option ByteArray) := do
  let success ← terminal result
  let answer ← execute s!"
    SELECT CASE WHEN p.request_id IS NULL THEN 'unpublished'
      WHEN p.native_result = r.success_reference THEN lower(hex(p.retention_reference))
      ELSE 'conflict' END
    FROM ({success}) AS r LEFT JOIN hydra_native_publications AS p USING (request_id, generation);"
  if answer.isEmpty then throw (IO.userError "missing matching terminal native grant")
  if answer == "unpublished" then return none
  let some reference := Sql.decodeBlob answer
    | throw (IO.userError "the retained publication belongs to a different native result")
  return some reference

private def commit (execute : String → IO String) (result : Completed) (reference : ByteArray) :
    IO Bool := do
  let success ← terminal result
  let reference := Sql.encodeBlob reference
  let answer ← execute s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_native_publications
    SELECT request_id, generation, success_reference, X'{reference}' FROM ({success}) WHERE true
    ON CONFLICT DO NOTHING;
    SELECT EXISTS (
      SELECT 1 FROM ({success}) AS r JOIN hydra_native_publications AS p USING (request_id, generation)
      WHERE p.native_result = r.success_reference AND p.retention_reference = X'{reference}'
    );
    COMMIT;"
  return answer == "1"

/-- Open this secondary history on the same protected database as the
evidenced native reservation store. Establish the destination binding
before granting this publication adapter to concurrent operators. -/
public def openJournal (sqlite database : System.FilePath) : IO Journal := do
  let database ← SQLiteHistory.absoluteDatabasePath database
  let lineage ← SQLiteHistory.pin sqlite database tablePrefix
  let execute := SQLiteHistory.queryPinned lineage sqlite database
  discard <| execute schema
  return Journal.openAdapter lineage (read execute) (commit execute)

end Hydra.Controller.NativePublication.SQLite
