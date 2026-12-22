module

public import HydraNotifications.Notifications
public import HydraNotificationsJson.Occurrence
public import HydraNotificationsJson.Journal
public import HydraNotificationsJson.Recovery
public import HydraSqlPostgres.Service
public import Lean.Data.Json
public import HydraSqlApi.Batch

/-! Notification journals on a fixed PostgreSQL writer. The adapter owns
the schema and all mutations. The caller validates receipts. -/

namespace Hydra.Controller.Notifications.Postgres

open Hydra.Sql (encodeBlob decodeBlob)
open Hydra.Sql.Postgres (Service)
open Lean (ToJson FromJson)

/-- A handle pinned to one retained notification history. -/
public structure History where
  private mk ::
  identity : String
  private run : String → IO String

private def writer := "DO $writer$ BEGIN
    IF pg_is_in_recovery() OR current_setting('fsync') <> 'on' OR current_setting('full_page_writes') <> 'on' THEN
      RAISE EXCEPTION 'expected durable notification writer';
    END IF;
  END; $writer$;"

/-- An independently provisioned registry publisher. All orchestration
commands on this configured path must run through its pinned transaction.
Deployment must exclude unguarded peers, rollback and same-identity copies. -/
public structure Publisher where
  private mk ::
  identity : String
  transaction : Hydra.Sql.Postgres.Transaction

private def checkPublisherId (identity : String) : IO Unit := do
  unless identity.length == 64 && (decodeBlob identity).isSome do
    throw (IO.userError "invalid PostgreSQL notification publisher identity")

/-- Provision once under independent operator control. Retain the returned
identity outside the database. After a lost provisioning reply, verify the
database and roster before recovering the identity from the singleton. -/
public def Publisher.provision (service : Service) (binding : ByteArray) : IO String := do
  let identity ← service.transaction s!"{writer}
    CREATE SCHEMA hydra_notification_source;
    CREATE TABLE hydra_notification_source.publisher (
      singleton boolean PRIMARY KEY CHECK (singleton),
      identity bytea NOT NULL CHECK (length(identity) = 32), binding bytea NOT NULL);
    INSERT INTO hydra_notification_source.publisher VALUES
      (true, uuid_send(gen_random_uuid()) || uuid_send(gen_random_uuid()), decode('{encodeBlob binding}', 'hex'))
      RETURNING encode(identity, 'hex')" false
  checkPublisherId identity
  return identity

private def checkSingleton (tag lockSql table cond relCheck err : String) : String :=
  s!"{writer} SET LOCAL row_security = off; {lockSql}
    DO ${tag}$ BEGIN
      PERFORM FROM {table} WHERE singleton AND {cond} FOR SHARE;
      IF NOT FOUND OR {relCheck} THEN RAISE EXCEPTION '{err}'; END IF;
    END ${tag}$;"

/-- Check the exact identity and ordered roster before executing any
statement, including bootstrap. Row locking needs a writable transaction
even when the command itself only reads. -/
public def Publisher.resume (service : Service) (identity : String) (binding : ByteArray) :
    IO Publisher := do
  checkPublisherId identity
  let check := checkSingleton "publisher" "" "hydra_notification_source.publisher"
    s!"identity = decode('{identity}', 'hex') AND binding = decode('{encodeBlob binding}', 'hex')"
    "NOT EXISTS (SELECT FROM pg_class WHERE oid = 'hydra_notification_source.publisher'::regclass AND relkind = 'r' AND relpersistence = 'p')"
    "notification publisher or roster differs"
  let transaction := fun (statement : String) (_ : Bool) => service.transaction (check ++ statement) false
  discard <| transaction "SELECT 1" true
  return ⟨identity, transaction⟩

private def guarded (identity command : String) : String :=
  checkSingleton "check" "LOCK TABLE hydra_notifications.entries IN ACCESS SHARE MODE;"
    "hydra_notifications.lineage" s!"identity = decode('{identity}', 'hex')"
    "(SELECT count(*) FROM pg_class WHERE oid IN ('hydra_notifications.lineage'::regclass, 'hydra_notifications.entries'::regclass) AND relkind = 'r' AND relpersistence = 'p') <> 2"
    "expected retained notification history" ++ "\n" ++ command

/-- Pin every operation, including inventory reads, to the configured
history. The deployment must protect the schema and data, fence old writers
and exclude rollback or divergent copies carrying the same identity. -/
public def resume (service : Service) (identity : String) : IO History := do
  unless identity.length == 64 && (decodeBlob identity).isSome do
    throw (IO.userError "invalid PostgreSQL notification history identity")
  let run := fun command => service.transaction (guarded identity command) false
  discard <| run "SELECT scope, id, destination, payload, receipt FROM hydra_notifications.entries LIMIT 0"
  return ⟨identity, run⟩

/-- Create a fresh schema once. Retain the returned identity externally and
use `resume` on replacement. Synchronous commit assumes reliable storage.
After a client failure a submitted commit may already have taken effect.
If provisioning lost its reply, first independently confirm the new database
and schema, then recover the identity with
`SELECT encode(identity, 'hex') FROM hydra_notifications.lineage`. -/
public def provision (service : Service) : IO History := do
  let identity ← service.transaction s!"{writer}
    CREATE SCHEMA hydra_notifications;
    CREATE TABLE hydra_notifications.lineage (
      singleton boolean PRIMARY KEY CHECK (singleton),
      identity bytea NOT NULL CHECK (length(identity) = 32));
    CREATE TABLE hydra_notifications.entries (
      scope bytea NOT NULL, id bytea NOT NULL, destination bytea NOT NULL,
      payload bytea NOT NULL, receipt bytea, PRIMARY KEY (scope, id));
    INSERT INTO hydra_notifications.lineage VALUES
      (true, uuid_send(gen_random_uuid()) || uuid_send(gen_random_uuid()))
      RETURNING encode(identity, 'hex')" false
  resume service identity

private def blob (hex : String) : String := s!"decode('{hex}', 'hex')"

private def invalid := IO.userError "invalid PostgreSQL notification journal observation"

private def literal {α : Type} [DecidableEq α] [ToJson α] [FromJson α] (value : α) : IO String := do
  let field := JournalJson.encode value
  unless (← JournalJson.decode invalid field) = value do
    throw (IO.userError "lossy PostgreSQL notification encoding")
  return blob field

-- Take the key lock before acquiring the READ COMMITTED snapshot. The
-- hash only schedules writers. Exact byte comparisons decide the result.
-- This also serializes acknowledgements racing the very first insert.
private def mutation (scope id command exact : String) : String :=
  s!"
    SELECT pg_advisory_xact_lock(hashtextextended(
      encode({scope}, 'hex') || ':' || encode({id}, 'hex'), 0));
    WITH written AS ({command} RETURNING 1)
    SELECT CASE WHEN EXISTS (SELECT FROM written) THEN 'recorded' ELSE COALESCE((
      SELECT CASE WHEN {exact} THEN 'replayed' ELSE 'conflict' END
      FROM hydra_notifications.entries WHERE scope = {scope} AND id = {id}
    ), 'unknown') END"

private def write (history : History) (statement : String) : IO WriteResult := do
  match ← history.run statement with
  | "recorded" => return .recorded | "replayed" => return .replayed
  | "conflict" => return .conflict | "unknown" => return .unknown
  | _ => throw invalid

private def key (scope id : String) : String := s!"scope = {scope} AND id = {id}"

private def binding (dest payload : String) : String :=
  s!"destination = {dest} AND payload = {payload}"

private def insertSQL (scope id dest payload : String) : String :=
  mutation scope id s!"INSERT INTO hydra_notifications.entries (scope, id, destination, payload)
    VALUES ({scope}, {id}, {dest}, {payload}) ON CONFLICT (scope, id) DO NOTHING" (binding dest payload)

private def acknowledgeSQL (scope id dest payload evidence : String) : String :=
  let matchesBinding := binding dest payload
  mutation scope id s!"UPDATE hydra_notifications.entries SET receipt = {evidence}
    WHERE {key scope id} AND {matchesBinding} AND receipt IS NULL" s!"{matchesBinding} AND receipt = {evidence}"

private def lookupSQL (scope id : String) : String :=
  s!"SELECT COALESCE((SELECT encode(destination, 'hex') || ':' || encode(payload, 'hex') || ':' ||
      CASE WHEN receipt IS NULL THEN '-' ELSE encode(receipt, 'hex') END
    FROM hydra_notifications.entries WHERE {key scope id}), 'absent');"

private def pendingSQL (scope : String) : String :=
  s!"WITH pending AS (SELECT id, destination, payload FROM hydra_notifications.entries
      WHERE scope = {scope} AND receipt IS NULL)
    SELECT line FROM (
      SELECT NULL::bytea AS id, count(*)::text AS line FROM pending
      UNION ALL
      SELECT id, encode(id, 'hex') || ':' || encode(destination, 'hex') || ':' || encode(payload, 'hex') FROM pending
    ) inventory ORDER BY id NULLS FIRST"

variable {Id Destination Payload Receipt : Type}
  [DecidableEq Id] [ToJson Id] [FromJson Id]
  [DecidableEq Destination] [ToJson Destination] [FromJson Destination]
  [DecidableEq Payload] [ToJson Payload] [FromJson Payload]

private def decodeWriteResult (reply : String) : IO WriteResult := do
  match reply with
  | "recorded" => return .recorded | "replayed" => return .replayed
  | "conflict" => return .conflict | "unknown" => return .unknown
  | _ => throw invalid

private def sortedAdvisoryLockSQL (scope : String) (ids : Array String) : String :=
  let arr := String.intercalate ", " ids.toList
  s!"SELECT count(*) FROM (
      SELECT pg_advisory_xact_lock(h) FROM (
        SELECT DISTINCT hashtextextended(encode({scope}, 'hex') || ':' || encode(id, 'hex'), 0) AS h
        FROM UNNEST(ARRAY[{arr}]::bytea[]) AS t(id)
        ORDER BY h
      ) sorted
    ) locked;"

/-- Keep the scope, field types and canonical JSON codecs fixed for the life
of each journal. Use distinct scopes for independent journals. Shared inbox
IDs must include the publisher namespace. Pending rows follow binary order
of encoded IDs in one statement. Encoded scope and ID together must
fit a PostgreSQL B-tree index entry. -/
public def History.store [DecidableEq Receipt] [ToJson Receipt] [FromJson Receipt]
    (history : History) (scope : String) : Store Id Destination Payload Receipt :=
  let scope := blob (encodeBlob scope.toUTF8)
  {
    record := fun row => do
      let id ← literal row.id
      let dest ← literal row.binding.destination
      let payload ← literal row.binding.payload
      write history (insertSQL scope id dest payload)
    acknowledge := fun row receipt => do
      let id ← literal row.id
      let dest ← literal row.binding.destination
      let payload ← literal row.binding.payload
      let evidence ← literal receipt
      write history (acknowledgeSQL scope id dest payload evidence)
    recordBatch? := some fun rows => do
      if rows.isEmpty then return #[]
      let mut ids : Array String := #[]
      let mut stmts : Array String := #[]
      for row in rows do
        let id ← literal row.id
        let dest ← literal row.binding.destination
        let payload ← literal row.binding.payload
        ids := ids.push id
        stmts := stmts.push s!"WITH written AS (INSERT INTO hydra_notifications.entries (scope, id, destination, payload)
          VALUES ({scope}, {id}, {dest}, {payload}) ON CONFLICT (scope, id) DO NOTHING RETURNING 1)
          SELECT CASE WHEN EXISTS (SELECT FROM written) THEN 'recorded' ELSE COALESCE((
            SELECT CASE WHEN {binding dest payload} THEN 'replayed' ELSE 'conflict' END
            FROM hydra_notifications.entries WHERE {key scope id}
          ), 'unknown') END;"
      let lockSql := sortedAdvisoryLockSQL scope ids
      let body := lockSql ++ "\n" ++ String.intercalate "\n" stmts.toList
      let lines := (← history.run body).splitOn "\n"
      -- Drop the single lock-count line emitted by sortedAdvisoryLockSQL.
      let resultLines := lines.drop 1
      unless resultLines.length == rows.size do throw invalid
      resultLines.toArray.mapM decodeWriteResult
    acknowledgeBatch? := some fun rows => do
      if rows.isEmpty then return #[]
      let mut ids : Array String := #[]
      let mut stmts : Array String := #[]
      for (row, receipt) in rows do
        let id ← literal row.id
        let dest ← literal row.binding.destination
        let payload ← literal row.binding.payload
        let evidence ← literal receipt
        let matchesBinding := binding dest payload
        ids := ids.push id
        stmts := stmts.push s!"WITH written AS (UPDATE hydra_notifications.entries SET receipt = {evidence}
          WHERE {key scope id} AND {matchesBinding} AND receipt IS NULL RETURNING 1)
          SELECT CASE WHEN EXISTS (SELECT FROM written) THEN 'recorded' ELSE COALESCE((
            SELECT CASE WHEN {matchesBinding} AND receipt = {evidence} THEN 'replayed' ELSE 'conflict' END
            FROM hydra_notifications.entries WHERE {key scope id}
          ), 'unknown') END;"
      let lockSql := sortedAdvisoryLockSQL scope ids
      let body := lockSql ++ "\n" ++ String.intercalate "\n" stmts.toList
      let lines := (← history.run body).splitOn "\n"
      let resultLines := lines.drop 1
      unless resultLines.length == rows.size do throw invalid
      resultLines.toArray.mapM decodeWriteResult
    lookup := fun id => do
      let answer ← history.run (lookupSQL scope (← literal id))
      JournalJson.lookup invalid answer
    pending := do
      let answer ← history.run (pendingSQL scope)
      JournalJson.pending invalid ":" answer
  }

open scoped Hydra.Controller.Notifications.OccurrenceJson

/-- A publisher using the exact deposited occurrence as an inbox receipt.
Admission establishes no subsequent processing by the recipient. -/
public def History.publisher (history : History) (scope : String) :
    Store Id Destination Payload (Occurrence Id Destination Payload) :=
  history.store scope

section Refinement

open JournalJson Hydra.Semantics

/-- Every operation on this handle executes the startup guard again in
its own writable transaction. -/
public def Pinned (history : History) (service : Hydra.Sql.Postgres.Service) (pin : String) : Prop :=
  history.identity = pin ∧ ∀ command,
    history.run command = service.transaction (guarded pin command) false

/-- Peer writes in the selected scope between the snapshot of the WITH
statement and COMMIT. The hash includes the fixed scope. Its collisions
only rule out additional simultaneous writers. -/
public inductive Locked (hash : String → Int) (key : String) : Raw → Raw → Prop where
  | start (raw) : Locked hash key raw raw
  | peer {snapshot before id} (prior : Locked hash key snapshot before)
      (other : hash id ≠ hash key) (entry : Entry String String String) :
      Locked hash key snapshot (TwoStageLedger.Keyed.updateEntry before id (some entry))

/-- The two statements share one key lock. A missing receipt argument
requests INSERT, a supplied receipt requests the conditional UPDATE. -/
public structure Mutation where
  row : RawRow
  receipt : Option String

/-- The exact lock and mutation submitted to the guarded client. -/
public def Mutation.sql (op : Mutation) (scope : String) : String :=
  let id := blob op.row.id
  let dest := blob op.row.binding.destination
  let payload := blob op.row.binding.payload
  match op.receipt with
  | none => insertSQL (blob (encodeScope scope)) id dest payload
  | some receipt => acknowledgeSQL (blob (encodeScope scope)) id dest payload (blob receipt)

/-- The row contributing RETURNING 1. An existing key blocks INSERT.
UPDATE needs both matching columns and a null receipt. -/
public def Mutation.written (op : Mutation) (snapshot : Raw) :
    Option (Entry String String String) :=
  match op.receipt, snapshot op.row.id with
  | none, none => some ⟨op.row.binding, none⟩
  | some receipt, some entry =>
    if entry.binding = op.row.binding ∧ entry.receipt = none then
      some ⟨entry.binding, some receipt⟩
    else none
  | _, _ => none

/-- Fallback CASE expression when no row contributed RETURNING 1. -/
public def fallback (op : Mutation) (snapshot : Raw) : String :=
  match snapshot op.row.id with
  | none => "unknown"
  | some entry =>
    if entry.binding = op.row.binding ∧ (op.receipt = none ∨ entry.receipt = op.receipt)
      then "replayed" else "conflict"

/-- SQL CASE tests RETURNING first. The fallback subquery sees the
original snapshot. A null receipt cannot equal a supplied value. -/
public def Mutation.answer (op : Mutation) (snapshot : Raw) : String :=
  if (op.written snapshot).isSome then "recorded"
  else fallback op snapshot

/-- Apply only the row actually written, retaining disjoint peer commits. -/
public def Mutation.commit (op : Mutation) (snapshot before : Raw) : Raw :=
  match op.written snapshot with
  | none => before
  | some entry => TwoStageLedger.Keyed.updateEntry before op.row.id (some entry)

/-- The four successful output spellings accepted by the client. -/
public def tag : WriteResult → String
  | .recorded => "recorded" | .replayed => "replayed" | .conflict => "conflict" | .unknown => "unknown"

/-- Scoped raw journal operation observed at commit. -/
public def Mutation.change (op : Mutation) (raw : Raw) : WriteResult × Raw :=
  match op.receipt with
  | none => raw.record op.row.id op.row.binding
  | some receipt => raw.acknowledge op.row.id op.row.binding receipt

/-- The transaction's raw post-state and exact CASE result. At this cut
the WITH statement has a fresh snapshot after lock acquisition, and peers
respect the same transaction-level lock until this commit. -/
public structure Committed (op : Mutation) (before after : Raw) (answer : String) : Prop where
  transaction : ∃ (snapshot : Raw) (hash : String → Int),
    Locked hash op.row.id snapshot before ∧
    answer = op.answer snapshot ∧ after = op.commit snapshot before

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

/-- The representation invariant and the independently checked field codecs. -/
public structure Journal (raw : Raw) (state : State I D P R) : Prop where
  represents : Represents raw state
  key : Canonical I
  destination : Canonical D
  payload : Canonical P
  evidence : Canonical R

/-- Render the point query for an encoded key. -/
public def readKey (scope key : String) := lookupSQL (blob (encodeScope scope)) (blob key)

/-- Render the inventory query for this scope. -/
public def readScope (scope : String) := pendingSQL (blob (encodeScope scope))

end Refinement

end Hydra.Controller.Notifications.Postgres
