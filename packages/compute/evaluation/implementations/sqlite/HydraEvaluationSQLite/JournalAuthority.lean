module

public import HydraEvaluationApi.JournalAuthority
import HydraSqlApi.Reply
import HydraSqlSQLite.Client

/-! SQLite evaluator journal provisioning. An authority identifies one
protected history across process restarts and address changes. The
operator must preserve that history and exclude forks and stale writers.
An identifier copied with a backup cannot distinguish the two copies. -/

namespace Hydra.Evaluator.JournalAuthority.SQLite

private def schema : String := r#"
CREATE TABLE IF NOT EXISTS hydra_eval_attempts (
  invocation TEXT NOT NULL, number TEXT NOT NULL, source BLOB NOT NULL,
  next_ordinal INTEGER NOT NULL DEFAULT 0 CHECK (next_ordinal >= 0), outcome BLOB,
  PRIMARY KEY (invocation, number)) STRICT;
CREATE TABLE IF NOT EXISTS hydra_eval_prelaunch (
  invocation TEXT NOT NULL, number TEXT NOT NULL, PRIMARY KEY (invocation, number),
  FOREIGN KEY (invocation, number) REFERENCES hydra_eval_attempts (invocation, number)) STRICT;
CREATE TABLE IF NOT EXISTS hydra_eval_reports (
  invocation TEXT NOT NULL, number TEXT NOT NULL, ordinal INTEGER NOT NULL CHECK (ordinal >= 0), report BLOB NOT NULL,
  PRIMARY KEY (invocation, number, ordinal),
  FOREIGN KEY (invocation, number) REFERENCES hydra_eval_attempts (invocation, number)) STRICT;
CREATE INDEX IF NOT EXISTS hydra_eval_reports_page
  ON hydra_eval_reports (invocation, number, ordinal);"#

private def query (executable database : System.FilePath) (sql : String)
    (create := false) (readOnly := false) : IO String :=
  Hydra.Sql.SQLite.queryStrictPooled executable database sql
    "SQLite evaluation journal command failed" create readOnly 5000 (foreignKeys := true)

private def requireAbsolute (database : System.FilePath) (message : String) : IO Unit := do
  unless database.isAbsolute do throw (IO.userError message)

private def requireDeleteMode (executable database : System.FilePath) (sql message : String)
    (create := false) (readOnly := false) : IO Unit :=
  Hydra.Sql.SQLite.requireDeleteModePooled executable database sql
    "SQLite evaluation journal command failed" message create readOnly (foreignKeys := true)

private def identityTable := "hydra_eval_authority"

-- A constraint violation stops the batch before any journal operation.
-- A missing identity table on a protected open must also abort the batch.
private def requireCondition (condition : String) : String := s!"
  CREATE TEMP TABLE require_evaluator_authority (verified INTEGER NOT NULL CONSTRAINT journal_authority_mismatch CHECK (verified = 1));
  INSERT INTO require_evaluator_authority VALUES ({condition});"

private def matchesIntegerOrdinals : String :=
  "(NOT EXISTS (SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = 'hydra_eval_attempts')
      OR EXISTS (SELECT 1 FROM pragma_table_info('hydra_eval_attempts') WHERE name = 'next_ordinal' AND upper(type) = 'INTEGER'))
    AND (NOT EXISTS (SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = 'hydra_eval_reports')
      OR EXISTS (SELECT 1 FROM pragma_table_info('hydra_eval_reports') WHERE name = 'ordinal' AND upper(type) = 'INTEGER'))"

private def matchesHistory (expected : JournalAuthority.Id) : String :=
  s!"(SELECT count(*) FROM {identityTable}) = 1
      AND EXISTS (SELECT 1 FROM {identityTable} WHERE singleton = 1 AND authority = {Hydra.Sql.sqlTextLiteral expected.val})
      AND (SELECT count(*) FROM sqlite_schema WHERE type = 'table'
        AND name IN ('hydra_eval_attempts', 'hydra_eval_reports', 'hydra_eval_prelaunch')) = 3
      AND {matchesIntegerOrdinals}"

private def guardHistory : Option JournalAuthority.Id → String
  | none => requireCondition s!"NOT EXISTS (SELECT 1 FROM sqlite_schema WHERE name = '{identityTable}') AND {matchesIntegerOrdinals}"
  | some expected => requireCondition (matchesHistory expected)

/-- An optional local observation may be unavailable. Distinguish a positive
identity or journal mode mismatch from an I/O failure before consulting
another adapter. Evaluate the scalar expression only in the checked history. -/
public def observe? (executable database : System.FilePath) (expected : JournalAuthority.Id)
    (expression : String) : IO (Option String) := do
  requireAbsolute database "expected an absolute evaluator journal path"
  let expectedLit ← IO.ofExcept (Hydra.Sql.sqlTextLiteral? expected.val)
  let guardSql := s!"(SELECT count(*) FROM {identityTable}) = 1
      AND EXISTS (SELECT 1 FROM {identityTable} WHERE singleton = 1 AND authority = {expectedLit})
      AND (SELECT count(*) FROM sqlite_schema WHERE type = 'table'
        AND name IN ('hydra_eval_attempts', 'hydra_eval_reports', 'hydra_eval_prelaunch')) = 3
      AND {matchesIntegerOrdinals}"
  let sql := s!"BEGIN; SELECT CASE WHEN {guardSql} AND (SELECT journal_mode FROM pragma_journal_mode) = 'delete'
    THEN CASE WHEN ({expression}) IS NULL THEN 'ok:' ELSE 'ok:' || ({expression}) END ELSE 'mismatch' END; COMMIT;"
  let .ok answer ← (query executable database sql (readOnly := true)).toBaseIO | return none
  unless answer.startsWith "ok:" do throw (IO.userError "unexpected evaluator journal identity or mode")
  return some (answer.drop 3).toString

/-- Create a new journal identity exclusively. Never adopt or relabel an
existing file. A failed provisioning may leave an unusable file, which
requires operator inspection. Keep the returned identity with the routes. -/
public def provision (executable database : System.FilePath) : IO JournalAuthority.Id := do
  requireAbsolute database "provisioning requires an absolute journal path"
  let id ← fresh
  discard <| IO.FS.Handle.mk database .writeNew
  let sql := s!"PRAGMA journal_mode = DELETE; BEGIN IMMEDIATE;
    {requireCondition "NOT EXISTS (SELECT 1 FROM sqlite_schema)"}
    {schema}
    CREATE TABLE {identityTable} (singleton INTEGER PRIMARY KEY CHECK (singleton = 1), authority TEXT NOT NULL) STRICT;
    INSERT INTO {identityTable} VALUES (1, {Hydra.Sql.sqlTextLiteral id.val}); COMMIT;"
  requireDeleteMode executable database sql "SQLite evaluator journal provisioning requires DELETE mode"
  return id

/-- Preserve ordinary journal creation only for unqualified deployments.
A protected restart checks the existing database without creating any
missing tables or repairing an incomplete enrollment. A normal service
connection lets SQLite roll back an interrupted transaction. A read-only
repair must wait for the service to recover the journal. -/
public def openDatabase (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (readOnly := false) : IO Unit := do
  if authority.isSome then requireAbsolute database "prelaunch requires an absolute journal path"
  let check := guardHistory authority
  let sql := match authority with
    | none => s!"PRAGMA journal_mode = DELETE; BEGIN IMMEDIATE; {check} {schema} COMMIT;"
    | some _ => s!"BEGIN; {check} PRAGMA journal_mode; COMMIT;"
  requireDeleteMode executable database sql "SQLite evaluation journal requires DELETE journal mode"
    (create := authority.isNone) (readOnly := readOnly)

/-- Check the selected history in the transaction that reads or changes it.
All accesses after initialization require an existing file. -/
public def transaction (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (sql : String) (write := false) (readOnly := false) : IO String := do
  let start := if write then "BEGIN IMMEDIATE;" else "BEGIN;"
  query executable database s!"{start} {guardHistory authority} {sql} COMMIT;" (readOnly := readOnly)

end Hydra.Evaluator.JournalAuthority.SQLite
