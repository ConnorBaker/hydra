module

public import HydraCompletionApi.ManagedRetention
import HydraCompletionSQLite.Evidence.History
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec

/-!
The reference lifetime and guarded completion share one SQLite history.
Physical reclamation runs after the authoritative fence commits.
-/

namespace Hydra.Completion.SQLiteManagedRetention

open ManagedRetention SQLiteHistory

private def tablePrefix := "hydra_retained"

-- A normal admission refusal must leave the request pending. Use the same
-- condition in the transaction and in the database's defensive trigger.
private def confirmedReference (row reference : String) : String := s!"EXISTS (
    SELECT 1 FROM {tablePrefix}_references AS p
    WHERE (p.request_id, p.generation, p.operation) =
      ({row}.request_id, {row}.generation, {row}.winning_operation)
      AND p.reference = {reference} AND p.closed = 0 AND p.confirmed = 1
  )"

private def schema : String := SQLiteEvidence.History.schemaAt tablePrefix ++ s!"
  BEGIN IMMEDIATE;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_references (
    reference BLOB PRIMARY KEY CHECK (length(reference) <= 16384),
    request_id TEXT NOT NULL,
    generation TEXT NOT NULL,
    operation TEXT NOT NULL,
    closed INTEGER NOT NULL DEFAULT 0 CHECK (closed IN (0, 1)),
    confirmed INTEGER NOT NULL DEFAULT 0 CHECK (confirmed IN (0, 1)),
    UNIQUE (request_id, generation, operation),
    FOREIGN KEY (request_id, generation, operation)
      REFERENCES {tablePrefix}_grants (request_id, generation, operation)
  ) STRICT;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_holds (
    reference BLOB NOT NULL REFERENCES {tablePrefix}_references,
    consumer TEXT NOT NULL,
    operation TEXT NOT NULL,
    active INTEGER NOT NULL CHECK (active IN (0, 1)),
    PRIMARY KEY (reference, consumer, operation)
  ) STRICT;
  CREATE TRIGGER IF NOT EXISTS {tablePrefix}_require_open_reference
  BEFORE UPDATE OF state, success_reference ON {tablePrefix}_requests
  WHEN OLD.state = 'pending' AND NEW.state = 'succeeded' AND NOT {confirmedReference "NEW" "NEW.success_reference"}
  BEGIN SELECT RAISE(IGNORE); END;
  COMMIT;"

private def referenceLiteral (reference : ByteArray) : IO String := do
  if reference.size > 16384 then throw (IO.userError "SQLite retention reference exceeds 16384 bytes")
  return s!"X'{Sql.encodeBlob reference}'"

private def stage (sqlite database : System.FilePath) (key : Key)
    (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) (reference : ByteArray) :
    IO Staging := do
  let literal ← referenceLiteral reference
  let descriptor ← Sql.encodeDispatchDescriptor dispatch.descriptor
  let matchingGrant := s!"{keyCondition key "g."} AND g.operation = '{dispatch.operation}'
      AND g.claimant = '{dispatch.claimant}' AND g.assignment = '{dispatch.assignment}'
      AND g.descriptor = X'{descriptor}'"
  let answer ← query sqlite database s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tablePrefix}_references (reference, request_id, generation, operation)
    SELECT {literal}, g.request_id, g.generation, g.operation
      FROM {tablePrefix}_grants AS g WHERE {matchingGrant}
      ON CONFLICT DO NOTHING;
    SELECT COALESCE((
      SELECT CASE WHEN p.closed = 0 THEN 'staged' ELSE 'closed' END
      FROM {tablePrefix}_references AS p
      JOIN {tablePrefix}_grants AS g USING (request_id, generation, operation)
      WHERE p.reference = {literal} AND {matchingGrant}
    ), 'conflict');
    COMMIT;"
  match answer with
  | "staged" => return .staged
  | "closed" => return .closed
  | "conflict" => return .conflict
  | _ => throw (IO.userError "invalid SQLite retention staging reply")

private def confirm (sqlite database : System.FilePath) (reference : ByteArray) : IO Bool := do
  let literal ← referenceLiteral reference
  let answer ← query sqlite database s!"
    BEGIN IMMEDIATE;
    UPDATE {tablePrefix}_references SET confirmed = 1 WHERE reference = {literal} AND closed = 0;
    SELECT changes();
    COMMIT;"
  match answer with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "invalid SQLite retention confirmation reply")

private def acquire (sqlite database : System.FilePath) (reference : ByteArray) (id : HoldId) :
    IO Holding := do
  let literal ← referenceLiteral reference
  let answer ← query sqlite database s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tablePrefix}_holds (reference, consumer, operation, active)
    SELECT p.reference, '{id.consumer}', '{id.operation}', 1
      FROM {tablePrefix}_references AS p
      JOIN {tablePrefix}_requests AS r USING (request_id, generation)
      WHERE p.reference = {literal} AND p.closed = 0
        AND r.state = 'succeeded' AND r.winning_operation = p.operation
        AND r.success_reference = p.reference
      ON CONFLICT (reference, consumer, operation) DO NOTHING;
    SELECT COALESCE((
      SELECT CASE WHEN active = 1 THEN 'held' ELSE 'ended' END FROM {tablePrefix}_holds
      WHERE reference = {literal} AND consumer = '{id.consumer}' AND operation = '{id.operation}'
    ), 'unavailable');
    COMMIT;"
  match answer with
  | "held" => return .held
  | "ended" => return .ended
  | "unavailable" => return .unavailable
  | _ => throw (IO.userError "invalid SQLite retention hold reply")

private def endUse (sqlite database : System.FilePath) (reference : ByteArray) (id : HoldId) :
    IO Bool := do
  let literal ← referenceLiteral reference
  let answer ← query sqlite database s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tablePrefix}_holds (reference, consumer, operation, active)
    SELECT reference, '{id.consumer}', '{id.operation}', 0
      FROM {tablePrefix}_references WHERE reference = {literal}
      ON CONFLICT (reference, consumer, operation) DO UPDATE SET active = 0;
    SELECT EXISTS (SELECT 1 FROM {tablePrefix}_references WHERE reference = {literal});
    COMMIT;"
  match answer with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "invalid SQLite retention end-use reply")

private def decodeId (raw : String) : IO UInt64 := do
  let some value := raw.toNat? | throw (IO.userError "invalid SQLite retention owner")
  unless value < UInt64.size do throw (IO.userError "invalid SQLite retention owner")
  return value.toUInt64

private def retire (sqlite database : System.FilePath) (reference : ByteArray) :
    IO (Retirement UInt64) := do
  let literal ← referenceLiteral reference
  let answer ← query sqlite database s!"
    BEGIN IMMEDIATE;
    UPDATE {tablePrefix}_references AS p SET closed = 1
    WHERE p.reference = {literal} AND p.closed = 0 AND NOT EXISTS (
      SELECT 1 FROM {tablePrefix}_requests AS r
      WHERE (r.request_id, r.generation, r.winning_operation) =
        (p.request_id, p.generation, p.operation)
        AND r.state = 'pending'
    );
    SELECT COALESCE((
      SELECT CASE WHEN p.closed = 0 THEN 'pending'
        WHEN EXISTS (SELECT 1 FROM {tablePrefix}_holds h WHERE h.reference = p.reference AND h.active = 1)
          THEN 'held'
        ELSE p.request_id || ':' || p.generation || ':' || p.operation END
      FROM {tablePrefix}_references AS p WHERE p.reference = {literal}
    ), 'unknown');
    COMMIT;"
  match answer.splitOn ":" with
  | ["unknown"] => return .unknown
  | ["pending"] => return .completionPending
  | ["held"] => return .consumersActive
  | [request, generation, operation] =>
    return .ready ⟨⟨← decodeId request, ← decodeId generation⟩, ← decodeId operation⟩
  | _ => throw (IO.userError "invalid SQLite retention retirement reply")

/-- Opt in to a distinct completion history with guarded success and durable
consumer holds. All commands for this scope share this history. Preserve it
and its reference bindings across failure. The application gives stage
authority to the prepared-publication bridge for this scope. -/
public def openStore (sqlite database : System.FilePath) :
    IO (Authority UInt64 UInt64 String ByteArray) := do
  let database ← initializeStore sqlite database schema
  return {
    completion := {
      reserve := reserveRecoverable sqlite database tablePrefix
      grant := grantRecoverable sqlite database tablePrefix
      dispatch := dispatchRecoverable sqlite database tablePrefix
      resolve := fun key claimant assignment decision =>
        resolveUsing (fun sql => query sqlite database sql) tablePrefix key claimant assignment
          (.inr decision) (confirmedReference "r")
      read := SQLiteEvidence.History.readAt sqlite database tablePrefix
    }
    stage := stage sqlite database
    confirm := confirm sqlite database
    acquire := acquire sqlite database
    endUse := endUse sqlite database
    retire := retire sqlite database
  }

end Hydra.Completion.SQLiteManagedRetention
