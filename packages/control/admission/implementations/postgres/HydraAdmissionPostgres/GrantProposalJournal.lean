module

public import HydraAdmission.GrantProposalJournal
public import HydraSqlPostgres.Transaction
import HydraCompletionSql.Codec
import HydraSqlApi.Identifier
import HydraSqlApi.Reply
import HydraSqlPostgres.Codec

/-! Exact preparation and receipt recovery for callers sharing one PostgreSQL
writer. Grants and slot charges remain in the configured authority. -/

namespace Hydra.Controller.PostgresGrantProposalJournal

open Hydra.Completion
open Hydra.Sql.Postgres (Transaction)
open Hydra.Controller.GrantProposalJournal

private abbrev State := GrantProposal.State UInt64 UInt64 String

private def invalidMessage : String :=
  "invalid row from PostgreSQL grant proposal journal"

-- Provision scopes under the schema lock. The surrogate keeps arbitrary
-- scope bytes out of the bounded PostgreSQL primary key index.
private def initializeScope (nameSql : String) : String :=
  Hydra.Sql.Postgres.withSchemaLockSql "hydra_grant_proposals.schema" r#"
CREATE SCHEMA IF NOT EXISTS hydra_grant_proposals;
CREATE TABLE IF NOT EXISTS hydra_grant_proposals.scopes (
  id bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
  name bytea NOT NULL UNIQUE
);
CREATE TABLE IF NOT EXISTS hydra_grant_proposals.calls (
  scope bigint NOT NULL REFERENCES hydra_grant_proposals.scopes,
  request_id numeric(20,0) NOT NULL,
  generation numeric(20,0) NOT NULL,
  operation numeric(20,0) NOT NULL,
  claimant numeric(20,0) NOT NULL,
  expected text COLLATE "C",
  descriptor bytea NOT NULL CHECK (octet_length(descriptor) <= 16384),
  receipt text COLLATE "C",
  PRIMARY KEY (scope, request_id, generation, operation)
);"# ++ s!"
INSERT INTO hydra_grant_proposals.scopes (name) VALUES ({nameSql})
  ON CONFLICT (name) DO NOTHING;
SELECT id FROM hydra_grant_proposals.scopes WHERE name = {nameSql};"

private def condition (scope : UInt64) (key : Key) (operation : UInt64) : String :=
  s!"scope = {scope} AND request_id = {key.request} AND generation = {key.generation}
    AND operation = {operation}"

private def entries := "SELECT concat(request_id, ':', generation, ':', operation, ':',
  claimant, ':', expected, ':', encode(descriptor, 'hex'), ':', receipt)
  FROM hydra_grant_proposals.calls"

private def parseEntry (row : String) : IO State := do
  let invalid := IO.userError invalidMessage
  let [request, generation, operation, claimant, stamp, hex, receipt] := row.splitOn ":"
    | throw invalid
  let expected ← if stamp.isEmpty then pure none else
    some <$> IO.ofExcept (Sql.parseNat invalidMessage stamp)
  let some descriptor := Sql.decodeBlob hex >>= String.fromUTF8? | throw invalid
  let decode := Sql.decodeUInt64
  buildState
    (key := ⟨← decode request, ← decode generation⟩)
    (operation := ← decode operation)
    (claimant := ← decode claimant)
    (expected := expected)
    (descriptor := descriptor)
    (receipt := if receipt.isEmpty then none else some receipt)
    (parseReceipt := decodeReceipt invalidMessage)

private def encodeDescriptorSql (text : String) : IO String := do
  discard <| Sql.encodeDispatchDescriptor text
  return Hydra.Sql.Postgres.sqlBytes text.toUTF8

private def operations (execute : Transaction) (id : UInt64) :
    GrantProposalJournal.Journal UInt64 UInt64 String :=
  fromSqlBackend {
    prepareSql := fun call => do
      let descSql ← encodeDescriptorSql call.request.descriptor
      -- A conflicting insert may commit after INSERT takes its snapshot. Read
      -- the winner in the next statement of this READ COMMITTED transaction.
      execute s!"
        INSERT INTO hydra_grant_proposals.calls
          (scope, request_id, generation, operation, claimant, expected, descriptor)
        VALUES ({id}, {call.key.request}, {call.key.generation}, {call.operation},
          {call.request.claimant}, {Sql.assignmentLiteral call.request.expected},
          {descSql})
        ON CONFLICT (scope, request_id, generation, operation) DO NOTHING;
        {entries} WHERE {condition id call.key call.operation};" false
    lookupSql := fun key operation =>
      execute s!"{entries} WHERE {condition id key operation};" true
    pendingSql :=
      execute s!"{entries} WHERE scope = {id} AND receipt IS NULL;" true
    settleSql := fun call _ encoded => do
      let descSql ← encodeDescriptorSql call.request.descriptor
      let key := condition id call.key call.operation
      -- Test existence at the UPDATE snapshot. A preparation committed later
      -- must not turn an unknown call into a spurious conflict.
      let answer ← execute s!"
        WITH accepted AS (
          UPDATE hydra_grant_proposals.calls SET receipt = '{encoded}'
          WHERE {key} AND claimant = {call.request.claimant}
            AND expected IS NOT DISTINCT FROM {Sql.assignmentLiteral call.request.expected}
            AND descriptor = {descSql}
            AND (receipt IS NULL OR receipt = '{encoded}') RETURNING 1
        ) SELECT CASE
          WHEN EXISTS (SELECT 1 FROM accepted) THEN 'settled'
          WHEN EXISTS (SELECT 1 FROM hydra_grant_proposals.calls WHERE {key}) THEN 'conflict'
          ELSE 'unknown' END;" false
      match answer with
      | "settled" => return .settled
      | "conflict" => return .conflict
      | "unknown" => return .unknown
      | _ => throw (IO.userError "invalid PostgreSQL grant settlement")
    parseEntry := parseEntry
    unexpectedPendingMessage := "unexpected settled PostgreSQL grant proposal"
    emptyPrepareIsUnprepared := false
  }

/-- Reopen one caller scope on the same protected writer and history. Route
every operation through a READ COMMITTED transaction. Keep the scope bound
to the same grant authority and operation identities across callers and
failover. Only authenticated recorded replies may settle calls. Scope and
descriptor each admit up to 16384 UTF-8 bytes. -/
public def openWith (execute : Transaction) (scope : String) :
    IO (GrantProposalJournal.Journal UInt64 UInt64 String) := do
  discard <| Sql.encodeDispatchDescriptor scope
  let nameSql := Hydra.Sql.Postgres.sqlBytes scope.toUTF8
  let id ← Sql.decodeUInt64 (← execute (initializeScope nameSql) false)
  return operations execute id

/-- Attach to an existing caller scope without initializing missing state.
A transaction checks and locks that same name and surrogate on every
operation. The deployment protects the journal against rollback or forks. -/
public def recoverWith (execute : Transaction) (scope : String) :
    IO (GrantProposalJournal.Journal UInt64 UInt64 String) := do
  discard <| Sql.encodeDispatchDescriptor scope
  let nameSql := Hydra.Sql.Postgres.sqlBytes scope.toUTF8
  let id ← Sql.decodeUInt64 (← execute s!"SELECT id FROM hydra_grant_proposals.scopes
    WHERE name = {nameSql}" true)
  let checked : Transaction := fun sql _ => execute s!"
    DO $caller$ BEGIN
      PERFORM FROM hydra_grant_proposals.scopes
        WHERE id = {id} AND name = {nameSql} FOR SHARE;
      IF NOT FOUND THEN RAISE EXCEPTION 'changed proposal scope'; END IF;
    END $caller$;
    {sql}" false
  return operations checked id

end Hydra.Controller.PostgresGrantProposalJournal
