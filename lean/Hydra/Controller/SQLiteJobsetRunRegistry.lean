module

public import Hydra.Controller.JobsetRunRegistry
import Hydra.Controller.JobsetRunRegistrySql
import Hydra.Controller.RegistrationSql

/-! The SQLite adapter uses a single transaction to compare the immutable
submission, allocate an invocation, and publish the source binding. -/

namespace Hydra.Controller.SQLiteJobsetRunRegistry

open JobsetRunRegistry
open JobsetRunRegistrySql
open RegistrationSql (encodeHex)

private def schema : String := r#"
PRAGMA journal_mode = DELETE;
BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS hydra_jobset_runs (
  invocation INTEGER PRIMARY KEY CHECK (invocation > 0),
  scope BLOB NOT NULL,
  trigger BLOB NOT NULL,
  submission BLOB NOT NULL,
  binding BLOB NOT NULL,
  UNIQUE (scope, trigger)
) STRICT;
CREATE INDEX IF NOT EXISTS hydra_jobset_runs_scope_order ON hydra_jobset_runs(scope, invocation);
COMMIT;
"#

private def query (executable database : System.FilePath) (sql : String)
    (create := false) : IO String := do
  let options := #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
    "-cmd", ".timeout 5000"]
  let options := if create then options else options.push "-ifexists"
  let args := options ++ #["--", database.toString]
  let input := "PRAGMA synchronous = EXTRA;\n" ++ sql ++ "\n"
  let result ← IO.Process.output { cmd := executable.toString, args } (some input)
  unless result.exitCode == 0 && result.stderr.trimAscii.isEmpty do
    throw (IO.userError s!"SQLite jobset run registry failed (status {result.exitCode})\n{result.stderr}")
  return result.stdout.trimAscii.toString

private def blob (value : ByteArray) : String := s!"X'{encodeHex value}'"

private def runColumns : String := "invocation || ':' || lower(hex(submission)) || ':' || lower(hex(binding))"

private def entryColumns : String := "lower(hex(trigger)) || ':' || " ++ runColumns

private def ensure (executable database : System.FilePath) (scope trigger submission binding : ByteArray) :
    IO (Registration ByteArray ByteArray) := do
  let sql := s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_jobset_runs (scope, trigger, submission, binding)
    SELECT {blob scope}, {blob trigger}, {blob submission}, {blob binding}
    WHERE (SELECT COALESCE(MAX(invocation), 0) FROM hydra_jobset_runs) < 9223372036854775807
    ON CONFLICT (scope, trigger) DO NOTHING;
    SELECT COALESCE((
      SELECT CASE WHEN submission = {blob submission}
        THEN (CASE WHEN changes() = 1 THEN 'accepted:' ELSE 'replayed:' END) || {runColumns}
        ELSE 'conflict' END
      FROM hydra_jobset_runs WHERE scope = {blob scope} AND trigger = {blob trigger}
    ), 'exhausted');
    COMMIT;"
  parseRegistration (← query executable database sql)

private def lookup (executable database : System.FilePath) (scope trigger : ByteArray) :
    IO (Option (Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {runColumns} FROM hydra_jobset_runs
    WHERE scope = {blob scope} AND trigger = {blob trigger};"
  parseLookup (← query executable database sql)

private def latest (executable database : System.FilePath) (scope : ByteArray) :
    IO (Option (ByteArray × Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {entryColumns}
    FROM hydra_jobset_runs WHERE scope = {blob scope} ORDER BY invocation DESC LIMIT 1;"
  parseLatest (← query executable database sql)

private def inventory (executable database : System.FilePath) (scope : ByteArray) :
    IO (Array (ByteArray × Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {entryColumns}
    FROM hydra_jobset_runs WHERE scope = {blob scope} ORDER BY invocation;"
  parseInventory (← query executable database sql)

private def page (executable database : System.FilePath) (scope : ByteArray) (after : UInt64)
    (limit : Nat) : IO (Array (ByteArray × Run ByteArray ByteArray)) := do
  if limit == 0 || after ≥ 9223372036854775807 then return #[]
  let sql := s!"SELECT {entryColumns} FROM hydra_jobset_runs
    WHERE scope = {blob scope} AND invocation > {after}
    ORDER BY invocation LIMIT {min limit maxPageSize};"
  parseInventory (← query executable database sql)

/-- Open a registry retained on a local filesystem with SQLite rollback
journaling and EXTRA synchronization. One database allocates a distinct
invocation namespace across its scopes. Other registrations that use the
same evaluator journal must coordinate invocation allocation. Scope, trigger,
request, and source binding are compared as exact bytes. The caller supplies
stable encodings and retains the original database across process restarts. -/
public def openRegistry (executable database : System.FilePath) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  let database ← if database.isAbsolute then pure database else pure ((← IO.currentDir) / database)
  unless (← query executable database schema (create := true)) == "delete" do
    throw (IO.userError "SQLite jobset run registry requires DELETE journal mode")
  return {
    ensure := ensure executable database
    lookup := lookup executable database
    latest := latest executable database
    inventory := inventory executable database
    page := page executable database
  }

end Hydra.Controller.SQLiteJobsetRunRegistry
