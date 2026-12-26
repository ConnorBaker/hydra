module

public import HydraRegistryApi.JobsetRunRegistry
public import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryStorage.JobsetRunRegistry
import HydraSqlApi.Batch
import HydraSqlApi.Identifier
import HydraSqlApi.Reply
import HydraSqlSQLite.Client

/-! The SQLite adapter uses a single transaction to compare the immutable
submission, allocate an invocation, and publish the source binding. -/

namespace Hydra.Controller.SQLiteJobsetRunRegistry

open JobsetRunRegistry JobsetRunRegistrySql

private abbrev ByteRegistry := Registry ByteArray ByteArray ByteArray ByteArray

/-- A retained correlation identity for one configured SQLite registry. -/
public structure Attachment where
  private mk ::
  database : System.FilePath
  authority : ByteArray
  identity : ByteArray

private def schema : String := r#"
PRAGMA journal_mode = DELETE; BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS hydra_jobset_runs (
  invocation INTEGER PRIMARY KEY CHECK (invocation > 0),
  scope BLOB NOT NULL, trigger BLOB NOT NULL, submission BLOB NOT NULL, binding BLOB NOT NULL, UNIQUE (scope, trigger)) STRICT;
CREATE INDEX IF NOT EXISTS hydra_jobset_runs_scope_order ON hydra_jobset_runs(scope, invocation);
CREATE TABLE IF NOT EXISTS hydra_jobset_allocation (
  singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
  first_id INTEGER NOT NULL CHECK (first_id > 0), last_id INTEGER NOT NULL CHECK (last_id >= first_id),
  binding BLOB NOT NULL, issuing INTEGER NOT NULL DEFAULT 0 CHECK (issuing IN (0, 1))) STRICT;
COMMIT;"#

private def query (executable database : System.FilePath) (sql : String)
    (create := false) (readOnly := false) : IO String :=
  Hydra.Sql.SQLite.queryStrictPooled executable database sql
    "SQLite jobset run registry failed" create readOnly 5000 (foreignKeys := true)

private def blob (value : ByteArray) : String := Hydra.Sql.SQLite.sqlBlob value

private def attachmentSchema := "CREATE TABLE IF NOT EXISTS hydra_jobset_registry_attachment (
  singleton INTEGER PRIMARY KEY CHECK (singleton = 1), authority BLOB NOT NULL, identity BLOB NOT NULL CHECK (length(identity) = 32)) STRICT;"

private inductive Access where | ordinary | attached (expected : Attachment) | reserved (assignment : Assignment) | reader

private def matchesAllocation (assignment : Assignment) : String :=
  s!"EXISTS (SELECT 1 FROM hydra_jobset_allocation WHERE singleton = 1
    AND first_id = {assignment.allocation.first} AND last_id = {assignment.allocation.last}
    AND binding = {blob assignment.binding} AND issuing = 0)"

private def unreserved := "NOT EXISTS (SELECT 1 FROM hydra_jobset_allocation)"

private def transaction (executable database : System.FilePath) (access : Access) (write : Bool) (sql : String) : IO String := do
  let condition ← match access with
    | .reader =>
      if write then throw (IO.userError "the jobset registration reader cannot allocate invocations")
      return ← query executable database sql
    | .ordinary => pure unreserved
    | .attached expected => pure s!"{unreserved} AND EXISTS (SELECT 1 FROM hydra_jobset_registry_attachment
        WHERE singleton = 1 AND authority = {blob expected.authority} AND identity = {blob expected.identity})"
    | .reserved assignment => pure (matchesAllocation assignment)
  let guard := Hydra.Sql.SQLite.tempCheck "hydra_trigger_attachment_check" condition
  query executable database ("PRAGMA temp_store = MEMORY;" ++ (if write then "BEGIN IMMEDIATE;" else "BEGIN;") ++ guard ++ sql ++ "COMMIT;")

private def runColumns : String := "invocation || ':' || lower(hex(submission)) || ':' || lower(hex(binding))"

private def dialect : RegistrySqlDialect where
  engine := "SQLite"
  table := "hydra_jobset_runs"
  triggerCol := "trigger"
  blob := blob
  equalBytes := fun col val => s!"{col} = {blob val}"
  runColumns := runColumns
  entryColumns := "lower(hex(trigger)) || ':' || " ++ runColumns
  scopeHexExpr := "lower(hex(scope))"
  unionScopeSelect := fun _ => "lower(hex(scope)) AS scope_hex"

private def ensure (executable database : System.FilePath) (access : Access)
    (scope trigger submission binding : ByteArray) : IO (Registration ByteArray ByteArray) := do
  let (first, last, enter, leave) := match access with
    | .reserved a => (a.allocation.first, a.allocation.last,
        "UPDATE hydra_jobset_allocation SET issuing = 1;", "UPDATE hydra_jobset_allocation SET issuing = 0;")
    | _ => (1, JobsetRunRegistrySql.maxSignedInvocation.toNat, "", "")
  let sql := s!"{enter}
    INSERT INTO hydra_jobset_runs (invocation, scope, trigger, submission, binding)
    SELECT previous + 1, {blob scope}, {blob trigger}, {blob submission}, {blob binding}
    FROM (SELECT COALESCE(MAX(invocation), {first - 1}) AS previous FROM hydra_jobset_runs)
    WHERE previous < {last} ON CONFLICT (scope, trigger) DO NOTHING;
    SELECT COALESCE((SELECT CASE WHEN submission = {blob submission}
        THEN (CASE WHEN changes() = 1 THEN 'accepted:' ELSE 'replayed:' END) || {runColumns} ELSE 'conflict' END
      FROM hydra_jobset_runs WHERE scope = {blob scope} AND trigger = {blob trigger}), 'exhausted'); {leave}"
  parseRegistration (← transaction executable database access true sql)

/-- Read a trigger from an ordinary registry through a read-only SQLite connection. -/
public def lookupReadOnly (executable database : System.FilePath) (scope trigger : ByteArray) :
    IO (Option (Run ByteArray ByteArray)) :=
  dialect.lookupUsing (query executable database · (readOnly := true)) scope trigger s!" AND {unreserved}"

/-- Observe a trigger in an already provisioned history without initializing the database. -/
public def lookupExisting (executable database : System.FilePath) (scope trigger : ByteArray) :
    IO (Option (Run ByteArray ByteArray)) :=
  dialect.lookupUsing (transaction executable database .reader false) scope trigger

/-- The last invocation in the scope without loading its binding or submission. -/
public def latestInvocation (executable database : System.FilePath) (scope : ByteArray) : IO (Option UInt64) :=
  dialect.latestInvocationUsing (query executable database ·) scope

/-- Recover a binding using the caller's SQLite snapshot checks. -/
public def byInvocationUsing (execute : String → IO String) (invocation : UInt64) :
    IO (Option (ByteArray × Run ByteArray ByteArray)) :=
  dialect.byInvocationUsing execute invocation

/-- Look up the retained scope and binding of one invocation by its durable key. -/
public def byInvocation (executable database : System.FilePath) (invocation : UInt64) :
    IO (Option (ByteArray × Run ByteArray ByteArray)) :=
  byInvocationUsing (query executable database ·) invocation

private def opened (executable database : System.FilePath) (access : Access) : ByteRegistry :=
  dialect.mkRegistry (transaction executable database access false) (ensure executable database access)

private def initializeDatabase (executable database : System.FilePath) : IO System.FilePath := do
  let database ← Hydra.Sql.SQLite.absoluteDatabasePath database
  Hydra.Sql.SQLite.requireDeleteModePooled executable database schema
    "SQLite jobset run registry failed" "SQLite jobset run registry requires DELETE journal mode"
    (create := true) (foreignKeys := true)
  return database

/-- Open a registry retained on a local filesystem with DELETE journaling and EXTRA sync. -/
public def openRegistry (executable database : System.FilePath) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  let database ← initializeDatabase executable database
  unless (← query executable database s!"SELECT {unreserved};") == "1" do
    throw (IO.userError "this registry requires its retained invocation range assignment")
  return opened executable database .ordinary

/-- Bootstrap or read a queue's registrations without allocation permission. -/
public def openReader (executable database : System.FilePath) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  return opened executable (← initializeDatabase executable database) .reader

/-- Bind an empty registry to one checked interval. -/
public def openAssigned (executable database : System.FilePath) (assignment : Assignment) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  let database ← initializeDatabase executable database
  let status ← query executable database s!"BEGIN IMMEDIATE;
    INSERT INTO hydra_jobset_allocation (singleton, first_id, last_id, binding)
    SELECT 1, {assignment.allocation.first}, {assignment.allocation.last}, {blob assignment.binding}
    WHERE NOT EXISTS (SELECT 1 FROM hydra_jobset_runs)
      AND NOT EXISTS (SELECT 1 FROM sqlite_schema WHERE name = 'hydra_jobset_registry_attachment')
    ON CONFLICT DO NOTHING;
    CREATE TRIGGER IF NOT EXISTS hydra_jobset_allocated_insert AFTER INSERT ON hydra_jobset_runs
    WHEN EXISTS (SELECT 1 FROM hydra_jobset_allocation WHERE issuing = 0 OR NEW.invocation NOT BETWEEN first_id AND last_id)
    BEGIN SELECT RAISE(ABORT, 'invocation outside the active registry allocation'); END;
    SELECT {matchesAllocation assignment}; COMMIT;"
  unless status == "1" do
    throw (IO.userError "expected an empty standalone registry or its exact retained invocation range assignment")
  return opened executable database (.reserved assignment)

/-- Recover a previously provisioned assignment without bootstrapping a missing history. -/
public def recoverAssigned (executable database : System.FilePath) (assignment : Assignment) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  unless (← query executable database s!"PRAGMA journal_mode; SELECT {matchesAllocation assignment};") == "delete\n1" do
    throw (IO.userError "missing or changed SQLite trigger registration assignment")
  return opened executable database (.reserved assignment)

/-- An ordinary range has no independent admission policy. -/
public def openWithRange (executable database : System.FilePath) (allocation : Allocation) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openAssigned executable database ⟨allocation, none⟩

/-- Provision or recover a stable listener binding without allocating a run. -/
public def openAttachedRegistry (executable database : System.FilePath) (authority : ByteArray) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray × Attachment) := do
  let database ← IO.FS.realPath (← initializeDatabase executable database)
  let candidate ← IO.getRandomBytes 32
  let answer ← transaction executable database .ordinary true s!"{attachmentSchema}
    INSERT INTO hydra_jobset_registry_attachment VALUES (1, {blob authority}, {blob candidate}) ON CONFLICT DO NOTHING;
    SELECT CASE WHEN authority = {blob authority} THEN lower(hex(identity)) ELSE 'different' END
      FROM hydra_jobset_registry_attachment WHERE singleton = 1;"
  let identity ← Hydra.Sql.decodeBlobIO "the SQLite trigger registry has a different retained authority" answer
  unless identity.size == 32 do throw (IO.userError "invalid SQLite trigger registry attachment")
  let attachment : Attachment := ⟨database, authority, identity⟩
  return (opened executable database (.attached attachment), attachment)

end Hydra.Controller.SQLiteJobsetRunRegistry
