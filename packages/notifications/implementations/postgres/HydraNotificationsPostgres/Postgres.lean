module

public import HydraNotifications.Notifications
public import HydraSqlPostgres.Service
public import Lean.Data.Json
public import HydraSql.Batch

/-! Notification journals on a fixed PostgreSQL writer. The adapter owns
the schema and all mutations. The caller validates receipts. -/

namespace Hydra.Controller.Notifications.Postgres

open Hydra.Sql (encodeBlob decodeBlob)
open Hydra.Sql.Postgres (Service)
open Lean (ToJson FromJson toJson fromJson? Json)

/-- A handle pinned to one retained notification history. -/
public structure History where
  private mk ::
  identity : String
  private run : String → IO String

private def writer := "
  DO $writer$
  BEGIN
    IF pg_is_in_recovery() OR current_setting('fsync') <> 'on'
        OR current_setting('full_page_writes') <> 'on' THEN
      RAISE EXCEPTION 'expected durable notification writer';
    END IF;
  END;
  $writer$;"

/-- An independently provisioned registry publisher. All orchestration
commands on this configured path must run through its pinned transaction.
Deployment must exclude unguarded peers, rollback and same-identity copies. -/
public structure Publisher where
  private mk ::
  identity : String
  transaction : Hydra.Sql.Postgres.Transaction

/-- Provision once under independent operator control. Retain the returned
identity outside the database. After a lost provisioning reply, verify the
database and roster before recovering the identity from the singleton. -/
public def Publisher.provision (service : Service) (binding : ByteArray) : IO String := do
  let identity ← service.transaction s!"
    {writer}
    CREATE SCHEMA hydra_notification_source;
    CREATE TABLE hydra_notification_source.publisher (
      singleton boolean PRIMARY KEY CHECK (singleton),
      identity bytea NOT NULL CHECK (length(identity) = 32),
      binding bytea NOT NULL
    );
    INSERT INTO hydra_notification_source.publisher VALUES
      (true, uuid_send(gen_random_uuid()) || uuid_send(gen_random_uuid()),
       decode('{encodeBlob binding}', 'hex'))
      RETURNING encode(identity, 'hex')" false
  unless identity.length == 64 && (decodeBlob identity).isSome do
    throw (IO.userError "invalid PostgreSQL notification publisher identity")
  return identity

/-- Check the exact identity and ordered roster before executing any
statement, including bootstrap. Row locking needs a writable transaction
even when the command itself only reads. -/
public def Publisher.resume (service : Service) (identity : String) (binding : ByteArray) :
    IO Publisher := do
  unless identity.length == 64 && (decodeBlob identity).isSome do
    throw (IO.userError "invalid PostgreSQL notification publisher identity")
  let check := s!"
    {writer}
    SET LOCAL row_security = off;
    DO $publisher$
    BEGIN
      PERFORM FROM hydra_notification_source.publisher
        WHERE singleton AND identity = decode('{identity}', 'hex')
          AND binding = decode('{encodeBlob binding}', 'hex') FOR SHARE;
      IF NOT FOUND OR NOT EXISTS (SELECT FROM pg_class
          WHERE oid = 'hydra_notification_source.publisher'::regclass
          AND relkind = 'r' AND relpersistence = 'p') THEN
        RAISE EXCEPTION 'notification publisher or roster differs';
      END IF;
    END;
    $publisher$;"
  let transaction := fun (statement : String) (_ : Bool) => service.transaction (check ++ statement) false
  discard <| transaction "SELECT 1" true
  return ⟨identity, transaction⟩

/-- Pin every operation, including inventory reads, to the configured
history. The deployment must protect the schema and data, fence old writers
and exclude rollback or divergent copies carrying the same identity. -/
public def resume (service : Service) (identity : String) : IO History := do
  unless identity.length == 64 && (decodeBlob identity).isSome do
    throw (IO.userError "invalid PostgreSQL notification history identity")
  let run := fun (command : String) => service.transaction s!"
    {writer}
    SET LOCAL row_security = off;
    LOCK TABLE hydra_notifications.entries IN ACCESS SHARE MODE;
    DO $check$
    BEGIN
      PERFORM FROM hydra_notifications.lineage
        WHERE singleton AND identity = decode('{identity}', 'hex') FOR SHARE;
      IF NOT FOUND OR (SELECT count(*) FROM pg_class
          WHERE oid IN ('hydra_notifications.lineage'::regclass, 'hydra_notifications.entries'::regclass)
          AND relkind = 'r' AND relpersistence = 'p') <> 2 THEN
        RAISE EXCEPTION 'expected retained notification history';
      END IF;
    END;
    $check$;
    {command}" false
  discard <| run "SELECT scope, id, destination, payload, receipt FROM hydra_notifications.entries LIMIT 0"
  return ⟨identity, run⟩

/-- Create a fresh schema once. Retain the returned identity externally and
use `resume` on replacement. Synchronous commit assumes reliable storage.
After a client failure a submitted commit may already have taken effect.
If provisioning lost its reply, first independently confirm the new database
and schema, then recover the identity with
`SELECT encode(identity, 'hex') FROM hydra_notifications.lineage`. -/
public def provision (service : Service) : IO History := do
  let identity ← service.transaction s!"
    {writer}
    CREATE SCHEMA hydra_notifications;
    CREATE TABLE hydra_notifications.lineage (
      singleton boolean PRIMARY KEY CHECK (singleton),
      identity bytea NOT NULL CHECK (length(identity) = 32)
    );
    CREATE TABLE hydra_notifications.entries (
      scope bytea NOT NULL,
      id bytea NOT NULL,
      destination bytea NOT NULL,
      payload bytea NOT NULL,
      receipt bytea,
      PRIMARY KEY (scope, id)
    );
    INSERT INTO hydra_notifications.lineage VALUES
      (true, uuid_send(gen_random_uuid()) || uuid_send(gen_random_uuid()))
      RETURNING encode(identity, 'hex')" false
  resume service identity

private def invalid := IO.userError "invalid PostgreSQL notification journal observation"

private def encode {α : Type} [ToJson α] (value : α) : String :=
  encodeBlob (toJson value).compress.toUTF8

private def decode {α : Type} [FromJson α] [ToJson α] (field : String) : IO α := do
  let some bytes := decodeBlob field | throw invalid
  let some text := String.fromUTF8? bytes | throw invalid
  let .ok json := Json.parse text | throw invalid
  let .ok value := fromJson? (α := α) json | throw invalid
  unless encode value == field do throw invalid
  return value

private def literal {α : Type} [DecidableEq α] [ToJson α] [FromJson α] (value : α) : IO String := do
  let field := encode value
  unless (← decode field) = value do
    throw (IO.userError "lossy PostgreSQL notification encoding")
  return s!"decode('{field}', 'hex')"

-- Take the key lock before acquiring the READ COMMITTED snapshot. The
-- hash only schedules writers. Exact byte comparisons decide the result.
-- This also serializes acknowledgements racing the very first insert.
private def write (history : History) (scope id command exact : String) : IO WriteResult := do
  match ← history.run s!"
    SELECT pg_advisory_xact_lock(hashtextextended(
      encode({scope}, 'hex') || ':' || encode({id}, 'hex'), 0));
    WITH written AS ({command} RETURNING 1)
    SELECT CASE WHEN EXISTS (SELECT FROM written) THEN 'recorded' ELSE COALESCE((
      SELECT CASE WHEN {exact} THEN 'replayed' ELSE 'conflict' END
      FROM hydra_notifications.entries WHERE scope = {scope} AND id = {id}
    ), 'unknown') END" with
  | "recorded" => return .recorded
  | "replayed" => return .replayed
  | "conflict" => return .conflict
  | "unknown" => return .unknown
  | _ => throw invalid

variable {Id Destination Payload Receipt : Type}
  [DecidableEq Id] [ToJson Id] [FromJson Id]
  [DecidableEq Destination] [ToJson Destination] [FromJson Destination]
  [DecidableEq Payload] [ToJson Payload] [FromJson Payload]

/-- Keep the scope, field types and canonical JSON codecs fixed for the life
of each journal. Use distinct scopes for independent journals. Shared inbox
IDs must include the publisher namespace. Pending rows follow binary order
of encoded IDs in one statement. Encoded scope and ID together must
fit a PostgreSQL B-tree index entry. -/
public def History.store [DecidableEq Receipt] [ToJson Receipt] [FromJson Receipt]
    (history : History) (scope : String) : Store Id Destination Payload Receipt :=
  let scope := s!"decode('{encodeBlob scope.toUTF8}', 'hex')"
  let key := fun (id : String) => s!"scope = {scope} AND id = {id}"
  let binding := fun (dest payload : String) => s!"destination = {dest} AND payload = {payload}"
  {
    record := fun row => do
      let id ← literal row.id
      let dest ← literal row.binding.destination
      let payload ← literal row.binding.payload
      write history scope id s!"
        INSERT INTO hydra_notifications.entries (scope, id, destination, payload)
          VALUES ({scope}, {id}, {dest}, {payload})
          ON CONFLICT (scope, id) DO NOTHING" (binding dest payload)
    acknowledge := fun row receipt => do
      let id ← literal row.id
      let matchesBinding := binding (← literal row.binding.destination) (← literal row.binding.payload)
      let evidence ← literal receipt
      write history scope id s!"
        UPDATE hydra_notifications.entries SET receipt = {evidence}
          WHERE {key id} AND {matchesBinding} AND receipt IS NULL"
        s!"{matchesBinding} AND receipt = {evidence}"
    lookup := fun id => do
      let slot := key (← literal id)
      let answer ← history.run s!"
        SELECT COALESCE((
          SELECT encode(destination, 'hex') || ':' || encode(payload, 'hex') || ':' ||
            CASE WHEN receipt IS NULL THEN '-' ELSE encode(receipt, 'hex') END
          FROM hydra_notifications.entries WHERE {slot}
        ), 'absent');"
      if answer == "absent" then return none
      let [dest, payload, receipt] := answer.splitOn ":" | throw invalid
      let receipt ← if receipt == "-" then pure none else some <$> decode receipt
      return some ⟨⟨← decode dest, ← decode payload⟩, receipt⟩
    pending := do
      let answer ← history.run s!"
        WITH pending AS (
          SELECT id, destination, payload FROM hydra_notifications.entries
          WHERE scope = {scope} AND receipt IS NULL
        )
        SELECT line FROM (
          SELECT NULL::bytea AS id, count(*)::text AS line FROM pending
          UNION ALL
          SELECT id, encode(id, 'hex') || ':' || encode(destination, 'hex') || ':' ||
            encode(payload, 'hex') FROM pending
        ) inventory ORDER BY id NULLS FIRST"
      let count :: rows := answer.splitOn "\n" | throw invalid
      unless count == toString rows.length do throw invalid
      rows.mapM fun line => do
        let [id, dest, payload] := line.splitOn ":" | throw invalid
        return ⟨← decode id, ← decode dest, ← decode payload⟩
  }

local instance : ToJson (Occurrence Id Destination Payload) where
  toJson row := toJson (row.id, row.binding.destination, row.binding.payload)

local instance : FromJson (Occurrence Id Destination Payload) where
  fromJson? json := do
    let (id, dest, payload) ← fromJson? (α := Id × Destination × Payload) json
    return ⟨id, dest, payload⟩

/-- A publisher using the exact deposited occurrence as an inbox receipt.
Admission establishes no subsequent processing by the recipient. -/
public def History.publisher (history : History) (scope : String) :
    Store Id Destination Payload (Occurrence Id Destination Payload) :=
  history.store scope

end Hydra.Controller.Notifications.Postgres
