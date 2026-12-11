module

public import Hydra.Completion.Store
import Hydra.Completion.Sql

/-! Shared request history operations for SQLite completion adapters. The
adapters supply their fixed table namespace. -/

namespace Hydra.Completion.SQLiteHistory

public def query (executable database : System.FilePath) (sql : String)
    (create := false) : IO String := do
  let options := #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
    "-cmd", ".timeout 5000"]
  let options := if create then options else options.push "-ifexists"
  Sql.run executable (options ++ #["--", database.toString,
    "PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;\n" ++ sql])
    (rejectStderr := true)

public def keyCondition (key : Key) (qualifier := "") : String :=
  s!"{qualifier}request_id = '{key.request}' AND {qualifier}generation = '{key.generation}'"

public def absoluteDatabasePath (database : System.FilePath) : IO System.FilePath := do
  if database.isAbsolute then return database
  return (← IO.currentDir) / database

public def initializeStore (executable database : System.FilePath) (schema : String) :
    IO System.FilePath := do
  let database ← absoluteDatabasePath database
  let journalMode ← query executable database ("PRAGMA journal_mode = DELETE;\n" ++ schema)
    (create := true)
  unless journalMode == "delete" do
    throw (IO.userError "SQLite completion store requires DELETE journal mode")
  return database

public def readFrom (executable database : System.FilePath) (table : String) (key : Key) :
    IO Observation := do
  let line ← query executable database s!"
    SELECT COALESCE((SELECT state FROM {table} WHERE {keyCondition key}), 'unknown');"
  Sql.parseObservation line

public def recoverableSchema (tablePrefix : String) (grantColumns := "") : String := s!"
BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS {tablePrefix}_requests (
  request_id TEXT NOT NULL,
  generation TEXT NOT NULL,
  state TEXT NOT NULL CHECK (state IN ('unknown', 'pending', 'succeeded', 'failed', 'cancelled')),
  winning_operation TEXT,
  CHECK (state IN ('unknown', 'pending') OR winning_operation IS NOT NULL),
  CHECK (state <> 'unknown' OR winning_operation IS NULL),
  PRIMARY KEY (request_id, generation)
) STRICT;
CREATE TABLE IF NOT EXISTS {tablePrefix}_grants (
  request_id TEXT NOT NULL,
  generation TEXT NOT NULL,
  operation TEXT NOT NULL,
  claimant TEXT NOT NULL,
  expected TEXT,
  descriptor BLOB NOT NULL CHECK (length(descriptor) <= 16384),
  assignment TEXT,
  {grantColumns}PRIMARY KEY (request_id, generation, operation),
  UNIQUE (request_id, generation, assignment),
  FOREIGN KEY (request_id, generation) REFERENCES {tablePrefix}_requests (request_id, generation)
) STRICT;
CREATE TRIGGER IF NOT EXISTS {tablePrefix}_advance
AFTER INSERT ON {tablePrefix}_grants WHEN NEW.assignment IS NOT NULL
BEGIN
  UPDATE {tablePrefix}_requests SET winning_operation = NEW.operation
  WHERE request_id = NEW.request_id AND generation = NEW.generation;
END;
COMMIT;
"

public def winningGrantJoin (tablePrefix : String) : String := s!"
    LEFT JOIN {tablePrefix}_grants AS g
      ON (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)"

public def reserveRecoverable (executable database : System.FilePath)
    (tablePrefix : String) (key : Key) : IO Unit := do
  discard <| query executable database s!"
    INSERT INTO {tablePrefix}_requests (request_id, generation, state)
    VALUES ('{key.request}', '{key.generation}', 'pending')
    ON CONFLICT (request_id, generation) DO UPDATE SET state = 'pending'
      WHERE {tablePrefix}_requests.state = 'unknown';"

public def dispatchRecoverable (executable database : System.FilePath)
    (tablePrefix : String) (key : Key) (filter := "") :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) := do
  let command := s!"
    SELECT COALESCE((
      SELECT g.operation || ':' || g.claimant || ':' || g.assignment || ':' || lower(hex(g.descriptor))
      FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
      WHERE {keyCondition key "r."} AND r.state = 'pending'{filter}
    ), 'none');"
  Sql.parseDispatch (← query executable database command)

public def resolveRecoverable (executable database : System.FilePath)
    (tablePrefix : String) (key : Key)
    (claimant : UInt64) (assignment : Authorized.Assignment) (outcome : Outcome) :
    IO Authorized.ResolveResult := do
  let outcome := Sql.outcomeName outcome
  let command := s!"
    BEGIN IMMEDIATE;
    UPDATE {tablePrefix}_requests AS r SET state = '{outcome}'
    WHERE {keyCondition key "r."} AND r.state = 'pending' AND EXISTS (
      SELECT 1 FROM {tablePrefix}_grants AS g
      WHERE (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)
        AND g.claimant = '{claimant}' AND g.assignment = '{assignment}'
    );
    SELECT CASE WHEN changes() = 1 THEN 'committed' ELSE COALESCE((
      SELECT CASE WHEN r.state = 'unknown' THEN 'unknown'
        WHEN g.claimant IS NOT '{claimant}' OR g.assignment IS NOT '{assignment}' THEN 'stale'
        WHEN r.state = '{outcome}' THEN 'already-committed'
        ELSE 'conflict' END
      FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
      WHERE {keyCondition key "r."}
    ), 'unknown') END;
    COMMIT;"
  Sql.parseAuthorizedResolveResult (← query executable database command)

end Hydra.Completion.SQLiteHistory
