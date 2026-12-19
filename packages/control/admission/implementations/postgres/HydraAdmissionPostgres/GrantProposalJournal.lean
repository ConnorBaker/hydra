module

public import HydraAdmission.GrantProposalJournal
public import HydraSqlPostgres.Transaction
import HydraCompletionSql.Codec
import HydraSqlApi.Identifier

/-! Exact preparation and receipt recovery for callers sharing one PostgreSQL
writer. Grants and slot charges remain in the configured authority. -/

namespace Hydra.Controller.PostgresGrantProposalJournal

open Hydra.Completion
open Hydra.Sql.Postgres (Transaction transactionOn)
open Hydra.Controller.GrantProposalJournal

private abbrev Call := GrantProposal.Call UInt64 UInt64 String
private abbrev State := GrantProposal.State UInt64 UInt64 String

-- Provision scopes under the schema lock. The surrogate keeps arbitrary
-- scope bytes out of the bounded PostgreSQL primary key index.
private def initializeScope (name : String) : String := s!"
SELECT pg_advisory_xact_lock(hashtext('hydra_grant_proposals.schema'));
CREATE SCHEMA IF NOT EXISTS hydra_grant_proposals;
CREATE TABLE IF NOT EXISTS hydra_grant_proposals.scopes (
  id bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
  name bytea NOT NULL
);
CREATE TABLE IF NOT EXISTS hydra_grant_proposals.calls (
  scope bigint NOT NULL REFERENCES hydra_grant_proposals.scopes,
  request_id numeric(20,0) NOT NULL,
  generation numeric(20,0) NOT NULL,
  operation numeric(20,0) NOT NULL,
  claimant numeric(20,0) NOT NULL,
  expected text COLLATE \"C\",
  descriptor bytea NOT NULL CHECK (octet_length(descriptor) <= 16384),
  receipt text COLLATE \"C\",
  PRIMARY KEY (scope, request_id, generation, operation)
);
INSERT INTO hydra_grant_proposals.scopes (name)
  SELECT decode('{name}', 'hex') WHERE NOT EXISTS (
    SELECT 1 FROM hydra_grant_proposals.scopes WHERE name = decode('{name}', 'hex'));
SELECT id FROM hydra_grant_proposals.scopes WHERE name = decode('{name}', 'hex');"

private def condition (scope : UInt64) (key : Key) (operation : UInt64) : String :=
  s!"scope = {scope} AND request_id = {key.request} AND generation = {key.generation}
    AND operation = {operation}"

private def entries := "SELECT concat(request_id, ':', generation, ':', operation, ':',
  claimant, ':', expected, ':', encode(descriptor, 'hex'), ':', receipt)
  FROM hydra_grant_proposals.calls"

private def parseEntry (row : String) : IO State := do
  let invalid := IO.userError "invalid row from PostgreSQL grant proposal journal"
  let [request, generation, operation, claimant, stamp, hex, receipt] := row.splitOn ":"
    | throw invalid
  let expected ← if stamp.isEmpty then pure none else do
    let some value := stamp.toNat? | throw invalid
    pure (some value)
  let some descriptor := Sql.decodeBlob hex >>= String.fromUTF8? | throw invalid
  let decode := Sql.decodeUInt64
  let call : Call := ⟨⟨← decode request, ← decode generation⟩, ← decode operation,
    ⟨← decode claimant, expected, descriptor⟩⟩
  if receipt.isEmpty then return .pending call
  let .recorded result ← Sql.parseGrantResult receipt | throw invalid
  return .settled call result

private structure ScopeCtx where
  execute : Transaction
  scope : UInt64

private abbrev JournalM := ReaderT ScopeCtx IO

private def exec (sql : String) (readOnly : Bool) : JournalM String := do
  let ctx ← read
  ctx.execute sql readOnly

private def prepare (call : Call) : JournalM Preparation := do
  let ctx ← read
  let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
  -- A conflicting insert may commit after INSERT takes its snapshot. Read
  -- the winner in the next statement of this READ COMMITTED transaction.
  let answer ← exec s!"
    INSERT INTO hydra_grant_proposals.calls
      (scope, request_id, generation, operation, claimant, expected, descriptor)
    VALUES ({ctx.scope}, {call.key.request}, {call.key.generation}, {call.operation},
      {call.request.claimant}, {Sql.assignmentLiteral call.request.expected},
      decode('{descriptor}', 'hex'))
    ON CONFLICT (scope, request_id, generation, operation) DO NOTHING;
    {entries} WHERE {condition ctx.scope call.key call.operation};" false
  match ← parseEntry answer with
  | .pending stored => return if stored = call then .pending else .conflict
  | .settled stored receipt => return if stored = call then .settled receipt else .conflict
  | .unprepared => throw (IO.userError "missing PostgreSQL grant preparation")

private def lookup (key : Key) (operation : UInt64) : JournalM State := do
  let ctx ← read
  let answer ← exec s!"{entries} WHERE {condition ctx.scope key operation};" true
  if answer.isEmpty then return .unprepared
  parseEntry answer

private def pending : JournalM (Array Call) := do
  let ctx ← read
  let answer ← exec s!"{entries} WHERE scope = {ctx.scope} AND receipt IS NULL;" true
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM fun row => do
    let .pending call ← parseEntry row
      | throw (IO.userError "unexpected settled PostgreSQL grant proposal")
    return call

private def settle (call : Call) (result : ReservedGrant.Result) : JournalM Settlement := do
  let ctx ← read
  let .grant (.recorded receipt) := result | return .notRecorded
  let encoded := match receipt with
    | .granted assignment => toString assignment
    | .rejected => "rejected"
  let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
  let key := condition ctx.scope call.key call.operation
  -- Test existence at the UPDATE snapshot. A preparation committed later
  -- must not turn an unknown call into a spurious conflict.
  let answer ← exec s!"
    WITH accepted AS (
      UPDATE hydra_grant_proposals.calls SET receipt = '{encoded}'
      WHERE {key} AND claimant = {call.request.claimant}
        AND expected IS NOT DISTINCT FROM {Sql.assignmentLiteral call.request.expected}
        AND descriptor = decode('{descriptor}', 'hex')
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

private def operations (execute : Transaction) (id : UInt64) :
    GrantProposalJournal.Journal UInt64 UInt64 String :=
  let ctx : ScopeCtx := ⟨execute, id⟩
  {
    prepare := fun call => (prepare call).run ctx
    lookup := fun key operation => (lookup key operation).run ctx
    pending := pending.run ctx
    settle := fun call result => (settle call result).run ctx
  }

/-- Reopen one caller scope on the same protected writer and history. Route
every operation through a READ COMMITTED transaction. Keep the scope bound
to the same grant authority and operation identities across callers and
failover. Only authenticated recorded replies may settle calls. Scope and
descriptor each admit up to 16384 UTF-8 bytes. -/
public def openWith (execute : Transaction) (scope : String) :
    IO (GrantProposalJournal.Journal UInt64 UInt64 String) := do
  let name ← Sql.encodeDispatchDescriptor scope
  let id ← Sql.decodeUInt64 (← execute (initializeScope name) false)
  return operations execute id

/-- Attach to an existing caller scope without initializing missing state.
A transaction checks and locks that same name and surrogate on every
operation. The deployment protects the journal against rollback or forks. -/
public def recoverWith (execute : Transaction) (scope : String) :
    IO (GrantProposalJournal.Journal UInt64 UInt64 String) := do
  let name ← Sql.encodeDispatchDescriptor scope
  let id ← Sql.decodeUInt64 (← execute s!"SELECT id FROM hydra_grant_proposals.scopes
    WHERE name = decode('{name}', 'hex')" true)
  let checked : Transaction := fun sql _ => execute s!"
    DO $caller$ BEGIN
      PERFORM FROM hydra_grant_proposals.scopes
        WHERE id = {id} AND name = decode('{name}', 'hex') FOR SHARE;
      IF NOT FOUND THEN RAISE EXCEPTION 'changed proposal scope'; END IF;
    END $caller$;
    {sql}" false
  return operations checked id

/-- Use the PostgreSQL writer selected by libpq's ambient configuration. -/
public def openJournal (executable : System.FilePath) (scope : String) :
    IO (GrantProposalJournal.Journal UInt64 UInt64 String) :=
  openWith (transactionOn {cmd := executable.toString}) scope

end Hydra.Controller.PostgresGrantProposalJournal
