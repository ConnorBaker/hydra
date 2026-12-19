module

public import HydraAdmission.GrantProposalJournal
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec
import HydraSqlApi.Identifier
import Lean.Data.Json

/-! Exact caller-side preparation and receipt recovery in a dedicated SQLite
table. The table contains no grant authority or resource allocations. -/

namespace Hydra.Controller.SQLiteGrantProposalJournal

open Hydra.Completion
open Hydra.Controller.GrantProposalJournal
open Lean (Json fromJson?)

private abbrev Call := GrantProposal.Call UInt64 UInt64 String
private abbrev State := GrantProposal.State UInt64 UInt64 String

private def schema : String := "
BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS hydra_grant_proposals (
  scope BLOB NOT NULL,
  request_id TEXT NOT NULL,
  generation TEXT NOT NULL,
  operation TEXT NOT NULL,
  claimant TEXT NOT NULL,
  expected TEXT,
  descriptor BLOB NOT NULL CHECK (length(descriptor) <= 16384),
  receipt TEXT,
  PRIMARY KEY (scope, request_id, generation, operation)
) STRICT;
COMMIT;"

private def condition (scope : String) (key : Key) (operation : UInt64) : String :=
  s!"scope = {scope} AND {SQLiteHistory.keyCondition key} AND operation = '{operation}'"

-- IDs and stamps go through JSON strings so SQLite never rounds their values.
-- json_array escapes control characters in the UTF-8 descriptor for line transport.
private def selectEntries : String := "
SELECT json_array(request_id, generation, operation, claimant, expected,
  CAST(descriptor AS TEXT), receipt) FROM hydra_grant_proposals"

private def decodeJsonUInt64 (json : Json) : IO UInt64 := do
  let digits : String ← IO.ofExcept (fromJson? json)
  Sql.decodeUInt64 digits

private def parseEntry (row : String) : IO State := do
  let fields ← IO.ofExcept (Json.parse row >>= Json.getArr?)
  let #[request, generation, operation, claimant, expected, descriptor, receipt] := fields
    | throw (IO.userError "invalid row from SQLite grant proposal journal")
  let expected : Option String ← IO.ofExcept (fromJson? expected)
  let expected ← expected.mapM fun digits => do
    let some stamp := digits.toNat?
      | throw (IO.userError "invalid expected assignment from SQLite grant proposal journal")
    return stamp
  let descriptor : String ← IO.ofExcept (fromJson? descriptor)
  let call : Call :=
    ⟨⟨← decodeJsonUInt64 request, ← decodeJsonUInt64 generation⟩,
      ← decodeJsonUInt64 operation, ⟨← decodeJsonUInt64 claimant, expected, descriptor⟩⟩
  let receipt : Option String ← IO.ofExcept (fromJson? receipt)
  match receipt with
  | none => return .pending call
  | some encoded =>
    let .recorded result ← Sql.parseGrantResult encoded
      | throw (IO.userError "invalid receipt from SQLite grant proposal journal")
    return .settled call result

private structure SQLiteCtx where
  executable : System.FilePath
  database : System.FilePath
  scope : String

private abbrev JournalM := ReaderT SQLiteCtx IO

private def querySQLite (sql : String) : JournalM String := do
  let ctx ← read
  SQLiteHistory.query ctx.executable ctx.database sql

private def queryEntry (sql : String) : JournalM State := do
  let answer ← querySQLite sql
  if answer.isEmpty then return .unprepared
  parseEntry answer

private def prepare (call : Call) : JournalM Preparation := do
  let ctx ← read
  let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
  let expected := Sql.assignmentLiteral call.request.expected
  let sql := s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_grant_proposals
      (scope, request_id, generation, operation, claimant, expected, descriptor)
    VALUES ({ctx.scope}, '{call.key.request}', '{call.key.generation}', '{call.operation}',
      '{call.request.claimant}', {expected}, X'{descriptor}')
    ON CONFLICT (scope, request_id, generation, operation) DO NOTHING;
    {selectEntries} WHERE {condition ctx.scope call.key call.operation};
    COMMIT;"
  match ← queryEntry sql with
  | .pending stored => return if stored = call then .pending else .conflict
  | .settled stored receipt => return if stored = call then .settled receipt else .conflict
  | .unprepared => throw (IO.userError "prepared call missing from SQLite grant proposal journal")

private def lookup (key : Key) (operation : UInt64) : JournalM State := do
  let ctx ← read
  queryEntry s!"{selectEntries} WHERE {condition ctx.scope key operation};"

private def pending : JournalM (Array Call) := do
  let ctx ← read
  let answer ← querySQLite s!"
    {selectEntries} WHERE scope = {ctx.scope} AND receipt IS NULL;"
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM fun row => do
    let .pending call ← parseEntry row
      | throw (IO.userError "settled call returned by SQLite pending-proposal query")
    return call

private def settle (call : Call) (result : ReservedGrant.Result) : JournalM Settlement := do
  let ctx ← read
  let .grant (.recorded receipt) := result | return .notRecorded
  let encoded := match receipt with
    | .granted assignment => toString assignment
    | .rejected => "rejected"
  let expected := Sql.assignmentLiteral call.request.expected
  let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
  let filter := condition ctx.scope call.key call.operation
  let sql := s!"
    BEGIN IMMEDIATE;
    UPDATE hydra_grant_proposals SET receipt = '{encoded}'
    WHERE {filter} AND receipt IS NULL AND claimant = '{call.request.claimant}'
      AND expected IS {expected} AND descriptor = X'{descriptor}';
    {selectEntries} WHERE {filter};
    COMMIT;"
  match ← queryEntry sql with
  | .unprepared => return .unknown
  | .pending _ => return .conflict
  | .settled stored prior =>
    return if stored = call ∧ prior = receipt then .settled else .conflict

/-- Open a named caller scope in a SQLite file. Use the same file and scope
after restart, and associate the scope with the same authority. The scope
and each descriptor accept up to 16384 UTF-8 bytes, stored exactly. SQLite
uses the rollback journal and EXTRA synchronization on the configured
filesystem. This handle has caller receipts only. -/
public def openJournal (executable database : System.FilePath) (scope : String) :
    IO (Journal UInt64 UInt64 String) := do
  let scope ← Sql.encodeDispatchDescriptor scope
  let scope := s!"X'{scope}'"
  let database ← SQLiteHistory.initializeStore executable database schema
  let ctx : SQLiteCtx := ⟨executable, database, scope⟩
  return {
    prepare := fun call => (prepare call).run ctx
    lookup := fun key operation => (lookup key operation).run ctx
    pending := pending.run ctx
    settle := fun call result => (settle call result).run ctx
  }

end Hydra.Controller.SQLiteGrantProposalJournal
