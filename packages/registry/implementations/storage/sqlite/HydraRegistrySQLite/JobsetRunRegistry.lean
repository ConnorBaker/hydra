module

public import HydraRegistryApi.JobsetRunRegistry
public import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryStorage.JobsetRunRegistry
import HydraSql.Batch
import HydraSql.Identifier

/-! The SQLite adapter uses a single transaction to compare the immutable
submission, allocate an invocation, and publish the source binding. -/

namespace Hydra.Controller.SQLiteJobsetRunRegistry

open JobsetRunRegistry
open JobsetRunRegistrySql

private abbrev ByteRegistry := Registry ByteArray ByteArray ByteArray ByteArray

/-- A retained correlation identity for one configured SQLite registry. The
protected path and the exclusion of concurrent writable copies belong to the
deployment. The identity does not allocate invocation keys. -/
public structure Attachment where
  private mk ::
  /-- The canonical path used by the colocated listener and caller. -/
  database : System.FilePath
  /-- The operator's logical authority name, retained with the identity. -/
  authority : ByteArray
  /-- The original correlation token from this registry. -/
  identity : ByteArray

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
CREATE TABLE IF NOT EXISTS hydra_jobset_allocation (
  singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
  first_id INTEGER NOT NULL CHECK (first_id > 0),
  last_id INTEGER NOT NULL CHECK (last_id >= first_id),
  binding BLOB NOT NULL,
  issuing INTEGER NOT NULL DEFAULT 0 CHECK (issuing IN (0, 1))
) STRICT;
COMMIT;
"#

private def query (executable database : System.FilePath) (sql : String)
    (create := false) (readOnly := false) : IO String := do
  let options := #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
    "-cmd", ".timeout 5000"]
  let options := if create then options else options.push "-ifexists"
  let options := if readOnly then options.push "-readonly" else options
  let args := options ++ #["--", database.toString]
  let input := "PRAGMA synchronous = EXTRA;\n" ++ sql ++ "\n"
  let result ← IO.Process.output { cmd := executable.toString, args } (some input)
  unless result.exitCode == 0 && result.stderr.trimAscii.isEmpty do
    throw (IO.userError s!"SQLite jobset run registry failed (status {result.exitCode})\n{result.stderr}")
  return result.stdout.trimAscii.toString

private def blob (value : ByteArray) : String := s!"X'{Hydra.Sql.encodeBlob value}'"

private def attachmentSchema := r#"
CREATE TABLE IF NOT EXISTS hydra_jobset_registry_attachment (
  singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
  authority BLOB NOT NULL,
  identity BLOB NOT NULL CHECK (length(identity) = 32)
) STRICT;"#

private inductive Access where
  | ordinary
  | attached (expected : Attachment)
  | reserved (assignment : Assignment)
  | reader

private def matchesAllocation (assignment : Assignment) : String :=
  s!"EXISTS (SELECT 1 FROM hydra_jobset_allocation WHERE singleton = 1
    AND first_id = {assignment.allocation.first} AND last_id = {assignment.allocation.last}
    AND binding = {blob assignment.binding} AND issuing = 0)"

private def unreserved := "NOT EXISTS (SELECT 1 FROM hydra_jobset_allocation)"

private def transaction (executable database : System.FilePath) (access : Access)
    (write : Bool) (sql : String) : IO String := do
  let condition ← match access with
    | .reader =>
      if write then throw (IO.userError "the jobset registration reader cannot allocate invocations")
      return ← query executable database sql
    | .ordinary => pure unreserved
    | .attached expected => pure s!"{unreserved} AND EXISTS (
        SELECT 1 FROM hydra_jobset_registry_attachment WHERE singleton = 1
          AND authority = {blob expected.authority} AND identity = {blob expected.identity})"
    | .reserved assignment => pure (matchesAllocation assignment)
  let begin := if write then "BEGIN IMMEDIATE;" else "BEGIN;"
  let guard := s!"
    CREATE TEMP TABLE hydra_trigger_attachment_check (exact INTEGER NOT NULL CHECK (exact = 1));
    INSERT INTO hydra_trigger_attachment_check SELECT {condition};"
  query executable database ("PRAGMA temp_store = MEMORY;" ++ begin ++ guard ++ sql ++ "COMMIT;")

private def runColumns : String := "invocation || ':' || lower(hex(submission)) || ':' || lower(hex(binding))"

private def entryColumns : String := "lower(hex(trigger)) || ':' || " ++ runColumns

private def ensure (executable database : System.FilePath) (access : Access)
    (scope trigger submission binding : ByteArray) :
    IO (Registration ByteArray ByteArray) := do
  let (first, last, enter, leave) := match access with
    | .reserved assignment => (assignment.allocation.first, assignment.allocation.last,
        "UPDATE hydra_jobset_allocation SET issuing = 1;",
        "UPDATE hydra_jobset_allocation SET issuing = 0;")
    | _ => (1, 9223372036854775807, "", "")
  let sql := s!"
    {enter}
    INSERT INTO hydra_jobset_runs (invocation, scope, trigger, submission, binding)
    SELECT previous + 1, {blob scope}, {blob trigger}, {blob submission}, {blob binding}
    FROM (SELECT COALESCE(MAX(invocation), {first - 1}) AS previous FROM hydra_jobset_runs)
    WHERE previous < {last}
    ON CONFLICT (scope, trigger) DO NOTHING;
    SELECT COALESCE((
      SELECT CASE WHEN submission = {blob submission}
        THEN (CASE WHEN changes() = 1 THEN 'accepted:' ELSE 'replayed:' END) || {runColumns}
        ELSE 'conflict' END
      FROM hydra_jobset_runs WHERE scope = {blob scope} AND trigger = {blob trigger}
    ), 'exhausted');
    {leave}"
  parseRegistration (← transaction executable database access true sql)

private def lookupSql (scope trigger : ByteArray) (ordinary : Bool := false) : String :=
  let guard := if ordinary then s!" AND {unreserved}" else ""
  s!"SELECT {runColumns} FROM hydra_jobset_runs WHERE scope = {blob scope} AND trigger = {blob trigger}{guard};"

/-- Read a trigger from an ordinary registry through a read-only SQLite
connection without initializing the database. A retained range assignment
withholds the result, even when the trigger exists. -/
public def lookupReadOnly (executable database : System.FilePath) (scope trigger : ByteArray) :
    IO (Option (Run ByteArray ByteArray)) :=
  do parseLookup (← query executable database (lookupSql scope trigger (ordinary := true)) (readOnly := true))

private def lookup (executable database : System.FilePath) (access : Access) (scope trigger : ByteArray) :
    IO (Option (Run ByteArray ByteArray)) := do
  parseLookup (← transaction executable database access false (lookupSql scope trigger))

/-- Observe a trigger in an already provisioned history without initializing
the database or schema. A missing trigger returns none. An unavailable
history or a failed query raises an I/O error. -/
public def lookupExisting (executable database : System.FilePath) (scope trigger : ByteArray) :
    IO (Option (Run ByteArray ByteArray)) :=
  lookup executable database .reader scope trigger

private def latest (executable database : System.FilePath) (access : Access) (scope : ByteArray) :
    IO (Option (ByteArray × Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {entryColumns}
    FROM hydra_jobset_runs WHERE scope = {blob scope} ORDER BY invocation DESC LIMIT 1;"
  parseLatest (← transaction executable database access false sql)

private def inventory (executable database : System.FilePath) (access : Access) (scope : ByteArray) :
    IO (Array (ByteArray × Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {entryColumns}
    FROM hydra_jobset_runs WHERE scope = {blob scope} ORDER BY invocation;"
  parseInventory (← transaction executable database access false sql)

private def page (executable database : System.FilePath) (access : Access) (scope : ByteArray) (after : UInt64)
    (limit : Nat) : IO (Array (ByteArray × Run ByteArray ByteArray)) := do
  if limit == 0 || after ≥ 9223372036854775807 then return #[]
  let sql := s!"SELECT {entryColumns} FROM hydra_jobset_runs
    WHERE scope = {blob scope} AND invocation > {after}
    ORDER BY invocation LIMIT {min limit maxPageSize};"
  parseInventory (← transaction executable database access false sql)

/-- The last invocation in the scope without loading its binding or submission. -/
public def latestInvocation (executable database : System.FilePath) (scope : ByteArray) :
    IO (Option UInt64) := do
  let row ← query executable database s!"SELECT invocation FROM hydra_jobset_runs
    WHERE scope = {blob scope} ORDER BY invocation DESC LIMIT 1;"
  if row.isEmpty then return none
  some <$> Hydra.Sql.decodeUInt64 row

/-- Recover a binding using the caller's SQLite snapshot checks. -/
public def byInvocationUsing (execute : String → IO String) (invocation : UInt64) :
    IO (Option (ByteArray × Run ByteArray ByteArray)) := do
  let sql := s!"SELECT lower(hex(scope)) || ':' || {runColumns}
    FROM hydra_jobset_runs WHERE invocation = {invocation};"
  parseLatest (← execute sql)

/-- Look up the retained scope and binding of one invocation by its durable
key. This lets proposal recovery identify the original enrollment even when
its occurrence lies outside the fresh planning page. -/
public def byInvocation (executable database : System.FilePath) (invocation : UInt64) :
    IO (Option (ByteArray × Run ByteArray ByteArray)) :=
  byInvocationUsing (fun sql => query executable database sql) invocation

private def opened (executable database : System.FilePath) (access : Access) : ByteRegistry := {
  ensure := ensure executable database access
  lookup := lookup executable database access
  latest := latest executable database access
  inventory := inventory executable database access
  pageCeiling := some ⟨maxPageSize, by decide⟩
  page := page executable database access
}

private def initializeDatabase (executable database : System.FilePath) : IO System.FilePath := do
  let database ← if database.isAbsolute then pure database else pure ((← IO.currentDir) / database)
  unless (← query executable database schema (create := true)) == "delete" do
    throw (IO.userError "SQLite jobset run registry requires DELETE journal mode")
  return database

/-- Open a registry retained on a local filesystem with SQLite rollback
journaling and EXTRA synchronization. One database allocates a distinct
invocation namespace across its scopes. Other registrations that use the
same evaluator journal must coordinate invocation allocation. Scope, trigger,
request, and source binding are compared as exact bytes. The caller supplies
stable encodings and retains the original database across process restarts. -/
public def openRegistry (executable database : System.FilePath) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  let database ← initializeDatabase executable database
  unless (← query executable database s!"SELECT {unreserved};") == "1" do
    throw (IO.userError "this registry requires its retained invocation range assignment")
  return opened executable database .ordinary

/-- Bootstrap or read a queue's registrations without giving the scheduler
permission to allocate keys, including when a separate registry owns a range. -/
public def openReader (executable database : System.FilePath) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  return opened executable (← initializeDatabase executable database) .reader

/-- Bind an empty registry to one checked interval. A restart must present
the same complete assignment. A transaction-local change to the issuing
flag lets the trigger exclude old writers that omit the range check, even
if their implicit row ID would happen to fall inside the interval.
The deployment must preserve a single history per owner and distribute
the same assignment to all owners sharing a journal. -/
public def openAssigned (executable database : System.FilePath) (assignment : Assignment) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  let database ← initializeDatabase executable database
  let status ← query executable database s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_jobset_allocation (singleton, first_id, last_id, binding)
    SELECT 1, {assignment.allocation.first}, {assignment.allocation.last}, {blob assignment.binding}
    WHERE NOT EXISTS (SELECT 1 FROM hydra_jobset_runs)
      AND NOT EXISTS (SELECT 1 FROM sqlite_schema WHERE name = 'hydra_jobset_registry_attachment')
    ON CONFLICT DO NOTHING;
    CREATE TRIGGER IF NOT EXISTS hydra_jobset_allocated_insert AFTER INSERT ON hydra_jobset_runs
    WHEN EXISTS (SELECT 1 FROM hydra_jobset_allocation
      WHERE issuing = 0 OR NEW.invocation NOT BETWEEN first_id AND last_id)
    BEGIN SELECT RAISE(ABORT, 'invocation outside the active registry allocation'); END;
    SELECT {matchesAllocation assignment};
    COMMIT;"
  unless status == "1" do
    throw (IO.userError "expected an empty standalone registry or its exact retained invocation range assignment")
  return opened executable database (.reserved assignment)

/-- A serving listener may only recover the previously provisioned
assignment. Never bootstrap a missing history on restart. -/
public def recoverAssigned (executable database : System.FilePath) (assignment : Assignment) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  unless (← query executable database s!"PRAGMA journal_mode; SELECT {matchesAllocation assignment};") == "delete\n1" do
    throw (IO.userError "missing or changed SQLite trigger registration assignment")
  return opened executable database (.reserved assignment)

/-- An ordinary range has no independent admission policy. -/
public def openWithRange (executable database : System.FilePath) (allocation : Allocation) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openAssigned executable database ⟨allocation, none⟩

/-- Provision or recover a stable listener binding without allocating a run.
Require that same attachment in the transaction that serves each request.
Reopening a different file at the old pathname supplies no confirmed effect. -/
public def openAttachedRegistry (executable database : System.FilePath) (authority : ByteArray) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray × Attachment) := do
  let database ← IO.FS.realPath (← initializeDatabase executable database)
  let candidate ← IO.getRandomBytes 32
  let answer ← transaction executable database .ordinary true s!"
    {attachmentSchema}
    INSERT INTO hydra_jobset_registry_attachment VALUES (1, {blob authority}, {blob candidate})
    ON CONFLICT DO NOTHING;
    SELECT CASE WHEN authority = {blob authority} THEN lower(hex(identity)) ELSE 'different' END
      FROM hydra_jobset_registry_attachment WHERE singleton = 1;"
  let some identity := Hydra.Sql.decodeBlob answer
    | throw (IO.userError "the SQLite trigger registry has a different retained authority")
  unless identity.size == 32 do throw (IO.userError "invalid SQLite trigger registry attachment")
  let attachment : Attachment := ⟨database, authority, identity⟩
  return (opened executable database (.attached attachment), attachment)

end Hydra.Controller.SQLiteJobsetRunRegistry
