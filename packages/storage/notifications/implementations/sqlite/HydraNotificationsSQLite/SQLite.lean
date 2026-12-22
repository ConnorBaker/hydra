module

public import HydraNotifications.Notifications
public import HydraNotificationsJson.Occurrence
public import HydraNotificationsJson.Journal
public import HydraNotificationsJson.Recovery
public import Lean.Data.Json
public import HydraSqlApi.Batch
public import HydraSqlSQLite.Lineage
import HydraSql.Batch

/-! SQLite notification journals. The primary key selects one immutable
binding in a logical scope. A non-null receipt records the first acceptance
by the caller. Receipt validation belongs to the caller. -/

namespace Hydra.Controller.Notifications.SQLite

open Hydra.Sql (encodeBlob runInput)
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

private def slot (scope id : String) := s!"scope = {blob scope} AND id = {blob id}"

private def transaction (command key exact : String) := s!"BEGIN IMMEDIATE; {command};
  SELECT CASE WHEN changes() = 1 THEN 'recorded' ELSE COALESCE((
    SELECT CASE WHEN {exact} THEN 'replayed' ELSE 'conflict' END
    FROM hydra_notifications WHERE {key}), 'unknown') END;
  COMMIT;"

private def mutation (scope : String) (row : Occurrence String String String)
    (receipt : Option String) : String :=
  let key := slot scope row.id
  let binding := s!"destination = {blob row.binding.destination} AND payload = {blob row.binding.payload}"
  match receipt with
  | none => transaction s!"INSERT INTO hydra_notifications (scope, id, destination, payload) VALUES ({blob scope}, {blob row.id}, {blob row.binding.destination}, {blob row.binding.payload}) ON CONFLICT (scope, id) DO NOTHING" key binding
  | some evidence => transaction s!"UPDATE hydra_notifications SET receipt = {blob evidence} WHERE {key} AND {binding} AND receipt IS NULL" key s!"{binding} AND receipt = {blob evidence}"

private def selectEntry (scope id : String) :=
  s!"SELECT COALESCE((SELECT lower(hex(destination)) || ':' || lower(hex(payload)) || ':' || CASE WHEN receipt IS NULL THEN '-' ELSE lower(hex(receipt)) END FROM hydra_notifications WHERE scope = {blob scope} AND id = {blob id}), 'absent');"

private def selectPending (scope : String) :=
  let pending := s!"scope = {blob scope} AND receipt IS NULL"
  s!"BEGIN; SELECT count(*) FROM hydra_notifications WHERE {pending}; SELECT lower(hex(id)), lower(hex(destination)), lower(hex(payload)) FROM hydra_notifications WHERE {pending} ORDER BY id; COMMIT;"

private def invalid := IO.userError "invalid SQLite notification journal observation"

private def literal {α : Type} [DecidableEq α] [ToJson α] [FromJson α] (value : α) : IO String := do
  let field := JournalJson.encode value
  unless (← JournalJson.decode invalid field) = value do
    throw (IO.userError "lossy SQLite notification encoding")
  return blob field

private def write (history : History) (command key exact : String) : IO WriteResult := do
  match ← history.run (transaction command key exact) with
  | "recorded" => return .recorded | "replayed" => return .replayed
  | "conflict" => return .conflict | "unknown" => return .unknown
  | _ => throw invalid

variable {Id Destination Payload Receipt : Type}
  [DecidableEq Id] [ToJson Id] [FromJson Id]
  [DecidableEq Destination] [ToJson Destination] [FromJson Destination]
  [DecidableEq Payload] [ToJson Payload] [FromJson Payload]

private def decodeWriteResult (reply : String) : IO WriteResult := do
  match reply with
  | "recorded" => return .recorded | "replayed" => return .replayed
  | "conflict" => return .conflict | "unknown" => return .unknown
  | _ => throw invalid

/-- Keep the scope, field types and canonical JSON codecs fixed for the life
of each journal. Use distinct scopes for independent journals. Shared inbox
IDs must include the publisher namespace. Pending rows follow binary order
of encoded IDs in one read transaction. -/
public def History.store [DecidableEq Receipt] [ToJson Receipt] [FromJson Receipt]
    (history : History) (scope : String) : Store Id Destination Payload Receipt :=
  let scope := blob (encodeBlob scope.toUTF8)
  {
    record := fun row => do
      let id ← literal row.id
      let dest ← literal row.binding.destination
      let payload ← literal row.binding.payload
      write history
        s!"INSERT INTO hydra_notifications (scope, id, destination, payload) VALUES ({scope}, {id}, {dest}, {payload}) ON CONFLICT (scope, id) DO NOTHING"
        s!"scope = {scope} AND id = {id}" s!"destination = {dest} AND payload = {payload}"
    acknowledge := fun row receipt => do
      let key := s!"scope = {scope} AND id = {← literal row.id}"
      let matchesBinding := s!"destination = {← literal row.binding.destination} AND payload = {← literal row.binding.payload}"
      let evidence ← literal receipt
      write history
        s!"UPDATE hydra_notifications SET receipt = {evidence} WHERE {key} AND {matchesBinding} AND receipt IS NULL"
        key s!"{matchesBinding} AND receipt = {evidence}"
    recordBatch? := some fun rows => do
      if rows.isEmpty then return #[]
      let mut stmts : Array String := #[]
      for row in rows do
        let id ← literal row.id
        let dest ← literal row.binding.destination
        let payload ← literal row.binding.payload
        stmts := stmts.push s!"INSERT INTO hydra_notifications (scope, id, destination, payload) VALUES ({scope}, {id}, {dest}, {payload}) ON CONFLICT (scope, id) DO NOTHING;
          SELECT CASE WHEN changes() = 1 THEN 'recorded' ELSE COALESCE((
            SELECT CASE WHEN destination = {dest} AND payload = {payload} THEN 'replayed' ELSE 'conflict' END
            FROM hydra_notifications WHERE scope = {scope} AND id = {id}), 'unknown') END;"
      let body := "BEGIN IMMEDIATE;\n" ++ String.intercalate "\n" stmts.toList ++ "\nCOMMIT;"
      let lines := (← history.run body).splitOn "\n"
      unless lines.length == rows.size do throw invalid
      lines.toArray.mapM decodeWriteResult
    acknowledgeBatch? := some fun rows => do
      if rows.isEmpty then return #[]
      let mut stmts : Array String := #[]
      for (row, receipt) in rows do
        let key := s!"scope = {scope} AND id = {← literal row.id}"
        let matchesBinding := s!"destination = {← literal row.binding.destination} AND payload = {← literal row.binding.payload}"
        let evidence ← literal receipt
        stmts := stmts.push s!"UPDATE hydra_notifications SET receipt = {evidence} WHERE {key} AND {matchesBinding} AND receipt IS NULL;
          SELECT CASE WHEN changes() = 1 THEN 'recorded' ELSE COALESCE((
            SELECT CASE WHEN {matchesBinding} AND receipt = {evidence} THEN 'replayed' ELSE 'conflict' END
            FROM hydra_notifications WHERE {key}), 'unknown') END;"
      let body := "BEGIN IMMEDIATE;\n" ++ String.intercalate "\n" stmts.toList ++ "\nCOMMIT;"
      let lines := (← history.run body).splitOn "\n"
      unless lines.length == rows.size do throw invalid
      lines.toArray.mapM decodeWriteResult
    lookup := fun id => do
      let answer ← history.run s!"SELECT COALESCE((SELECT lower(hex(destination)) || ':' || lower(hex(payload)) || ':' || CASE WHEN receipt IS NULL THEN '-' ELSE lower(hex(receipt)) END FROM hydra_notifications WHERE scope = {scope} AND id = {← literal id}), 'absent');"
      JournalJson.lookup invalid answer
    pending := do
      let pending := s!"scope = {scope} AND receipt IS NULL"
      let answer ← history.run s!"BEGIN; SELECT count(*) FROM hydra_notifications WHERE {pending}; SELECT lower(hex(id)), lower(hex(destination)), lower(hex(payload)) FROM hydra_notifications WHERE {pending} ORDER BY id; COMMIT;"
      JournalJson.pending invalid "|" answer
  }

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

/-- Output spelling of a successful transaction. -/
public def tag : WriteResult → String
  | .recorded => "recorded" | .replayed => "replayed" | .conflict => "conflict" | .unknown => "unknown"

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

local notation "Ledger" => State I D P R
local notation "Row" => Occurrence I D P

/-- Representation at the selected scope and fixed round-tripping codecs. -/
public structure Snapshot (raw : Raw) (state : Ledger) : Prop where
  rep : Represents raw state
  key : Canonical I
  dest : Canonical D
  payload : Canonical P
  evidence : Canonical R

end Recovery

end Hydra.Controller.Notifications.SQLite
