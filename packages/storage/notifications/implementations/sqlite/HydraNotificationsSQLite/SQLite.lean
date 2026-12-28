module

public import HydraNotifications.Notifications
public import HydraNotificationsJson.Occurrence
public import HydraNotificationsJson.Journal
public import HydraNotificationsJson.Recovery
public import Lean.Data.Json
public import HydraSqlApi.Batch
public import HydraSqlApi.Reply
public import HydraSqlSQLite.Lineage
import HydraSql.Batch

/-! SQLite notification journals. The primary key selects one immutable
binding in a logical scope. A non-null receipt records the first acceptance
by the caller. Receipt validation belongs to the caller. -/

namespace Hydra.Controller.Notifications.SQLite

open Hydra.Sql (casClassifySql runInput)
open Hydra.Sql.SQLite (absoluteDatabasePath batchArgs)
open Lean (ToJson FromJson)

/-- A handle to a particular notification history. Keep its identity outside
the database for replacement. Copies and rollbacks still require fencing. -/
public structure History where
  private mk ::
  identity : String
  private run : String → IO String

private def domain := "hydra_notifications"

private def retained := "(SELECT journal_mode FROM pragma_journal_mode) = 'delete' AND
  (SELECT count(*) FROM pragma_table_list WHERE schema = 'main' AND type = 'table'
    AND strict = 1 AND name COLLATE NOCASE IN ('hydra_notifications', 'hydra_notifications_lineage')) = 2"

/-- Reopen a retained history without creating a file, schema or identity.
Each command checks the mode, both tables and identity under its own lock.
The deployment must still preserve the schema and its contents. -/
public def resume (executable database : System.FilePath) (identity : String) : IO History := do
  let database ← absoluteDatabasePath database
  let run := fun sql =>
    Hydra.Sql.SQLite.Lineage.guarded domain identity executable database sql 5000 retained
  discard <| run "SELECT scope, id, destination, payload, receipt FROM hydra_notifications LIMIT 0;"
  return ⟨identity, run⟩

/-- Initialize local storage and obtain its identity. Use `resume` when an
existing history is required. Require DELETE mode without changing it.
Durability assumes a filesystem honoring the SQLite rollback journal and
EXTRA synchronization. -/
public def provision (executable database : System.FilePath) : IO History := do
  let database ← absoluteDatabasePath database
  -- Feed complete statements on separate lines. The shell may continue
  -- after a failed CHECK within a single SQL argument even with -bail.
  -- On stdin the first failure closes the connection before COMMIT.
  let identity ← runInput executable (batchArgs database (create := true)) "
    PRAGMA synchronous = EXTRA; PRAGMA temp_store = MEMORY; BEGIN IMMEDIATE;
    CREATE TEMP TABLE provision (
      mode TEXT NOT NULL CHECK (mode = 'delete'),
      prior INTEGER NOT NULL CHECK (prior IN (0, 2)),
      views INTEGER NOT NULL CHECK (views = 0));
    INSERT INTO provision SELECT (SELECT journal_mode FROM pragma_journal_mode),
      count(*), count(*) FILTER (WHERE type = 'view') FROM sqlite_schema
      WHERE type IN ('table', 'view') AND name COLLATE NOCASE IN ('hydra_notifications', 'hydra_notifications_lineage');
    CREATE TABLE IF NOT EXISTS hydra_notifications (
      scope BLOB NOT NULL, id BLOB NOT NULL, destination BLOB NOT NULL,
      payload BLOB NOT NULL, receipt BLOB, PRIMARY KEY (scope, id)) STRICT;
    CREATE TABLE IF NOT EXISTS hydra_notifications_lineage (
      singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
      identity BLOB NOT NULL CHECK (length(identity) = 32)) STRICT;
    INSERT INTO hydra_notifications_lineage SELECT 1, randomblob(32) FROM provision WHERE prior = 0;
    SELECT lower(hex(identity)) FROM hydra_notifications_lineage WHERE singleton = 1;
    COMMIT;" (rejectStderr := true)
  resume executable database identity

private def blob (hex : String) := s!"X'{hex}'"

private def slot (scope id : String) := s!"scope = {scope} AND id = {id}"

private def bindingSql (dest payload : String) :=
  s!"destination = {dest} AND payload = {payload}"

private def sqlStmt (batch : Bool) (scope id dest payload : String)
    (receipt : Option String) : String :=
  let key := slot scope id
  let binding := bindingSql dest payload
  let (cmd, exact) := match receipt with
    | none =>
      (s!"INSERT INTO hydra_notifications (scope, id, destination, payload) VALUES ({scope}, {id}, {dest}, {payload}) ON CONFLICT (scope, id) DO NOTHING",
       binding)
    | some evidence =>
      (s!"UPDATE hydra_notifications SET receipt = {evidence} WHERE {key} AND {binding} AND receipt IS NULL",
       s!"{binding} AND receipt = {evidence}")
  let cas := casClassifySql "changes() = 1" "hydra_notifications" key exact
  if batch then s!"{cmd};\n  {cas};" else s!"BEGIN IMMEDIATE; {cmd};\n  {cas};\n  COMMIT;"

private def mutation (batch : Bool) (scope : String) (row : JournalJson.RawRow)
    (receipt : Option String) : String :=
  sqlStmt batch scope (blob row.id) (blob row.binding.destination)
    (blob row.binding.payload) (receipt.map blob)

private def selectEntry (scope id : String) :=
  s!"SELECT COALESCE((SELECT lower(hex(destination)) || ':' || lower(hex(payload)) || ':' || CASE WHEN receipt IS NULL THEN '-' ELSE lower(hex(receipt)) END FROM hydra_notifications WHERE {slot (blob scope) (blob id)}), 'absent');"

private def selectPending (scope : String) :=
  let pending := s!"scope = {blob scope} AND receipt IS NULL"
  s!"BEGIN; SELECT count(*) FROM hydra_notifications WHERE {pending}; SELECT lower(hex(id)), lower(hex(destination)), lower(hex(payload)) FROM hydra_notifications WHERE {pending} ORDER BY id; COMMIT;"

private def backend (history : History) (scope : String) : JournalJson.RawSql.Backend :=
  let scope := JournalJson.encodeScope scope
  let scopeBlob := blob scope
  {
    separator := "|"
    invalid := IO.userError "invalid SQLite notification journal observation"
    lossy := IO.userError "lossy SQLite notification encoding"
    write row receipt := history.run (mutation false scopeBlob row receipt)
    batch entries := do
      let stmts := entries.map fun (row, receipt) => mutation true scopeBlob row receipt
      let body := "BEGIN IMMEDIATE;\n" ++ String.intercalate "\n" stmts.toList ++ "\nCOMMIT;"
      return (← history.run body).splitOn "\n"
    lookup id := history.run (selectEntry scope id)
    pending := history.run (selectPending scope)
  }

variable {Id Destination Payload Receipt : Type}
  [DecidableEq Id] [ToJson Id] [FromJson Id]
  [DecidableEq Destination] [ToJson Destination] [FromJson Destination]
  [DecidableEq Payload] [ToJson Payload] [FromJson Payload]

/-- Keep the scope, field types and canonical JSON codecs fixed for the life
of each journal. Use distinct scopes for independent journals. Shared inbox
IDs must include the publisher namespace. Pending rows follow binary order
of encoded IDs in one read transaction. -/
public def History.store [DecidableEq Receipt] [ToJson Receipt] [FromJson Receipt]
    (history : History) (scope : String) : Store Id Destination Payload Receipt :=
  JournalJson.storeOf (backend history scope)

open scoped Hydra.Controller.Notifications.OccurrenceJson

/-- A publisher using the exact deposited occurrence as an inbox receipt.
Admission establishes no subsequent processing by the recipient. -/
public def History.publisher (history : History) (scope : String) :
    Store Id Destination Payload (Occurrence Id Destination Payload) :=
  history.store scope

section Recovery

open JournalJson Hydra.Semantics

/-- The guarded runner and the expected pin are retained at every use.
The path is the one resolved at resume time. -/
public def Pinned (history : History) (executable database : System.FilePath)
    (pin : String) : Prop :=
  history.identity = pin ∧ ∀ sql, history.run sql =
    Hydra.Sql.SQLite.Lineage.guarded domain pin executable database sql 5000 retained

/-- A write may affect one row under the primary key or none. The query
inspects the post-write row only when SQLite reports no change. -/
public def effect (raw : Raw) (row : RawRow) (receipt : Option String) : String × Raw :=
  let old := raw row.id
  let changes : Bool := match receipt with
    | none => decide (old = none)
    | some _ => decide (old = some ⟨row.binding, none⟩)
  if changes then
    ("recorded", TwoStageLedger.Keyed.updateEntry raw row.id (some ⟨row.binding, receipt⟩))
  else
    let answer := match old with
      | none => "unknown"
      | some e =>
        if e.binding = row.binding ∧ (receipt = none ∨ e.receipt = receipt)
        then "replayed" else "conflict"
    (answer, raw)

/-- Execute a scoped write in a full table. This is an atomic transaction
under the SQLite write lock. The caller supplies the actual commit order. -/
public def commit (table : String → Raw) (scope : String) (row : RawRow)
    (receipt : Option String) : String → Raw :=
  let key := encodeScope scope
  fun k => if k = key then (effect (table key) row receipt).2 else table k

end Recovery

end Hydra.Controller.Notifications.SQLite
