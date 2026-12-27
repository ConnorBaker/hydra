module

public import HydraAdmission.GrantProposalJournal
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec
import HydraFoundation.Config
import HydraSqlApi.Identifier
import HydraSqlApi.Reply
import Lean.Data.Json

/-! Exact caller-side preparation and receipt recovery in a dedicated SQLite
table. The table contains no grant authority or resource allocations. -/

namespace Hydra.Controller.SQLiteGrantProposalJournal

open Hydra.Completion
open Hydra.Controller.GrantProposalJournal
open Lean (Json fromJson?)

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

private def parseEntry (row : String) : IO State := do
  let fields ← IO.ofExcept (Json.parse row >>= Json.getArr?)
  let #[request, generation, operation, claimant, expected, descriptor, receipt] := fields
    | throw (IO.userError "invalid row from SQLite grant proposal journal")
  let expected : Option String ← IO.ofExcept (fromJson? expected)
  let expected ← expected.mapM fun digits =>
    IO.ofExcept (Sql.parseNat "invalid expected assignment from SQLite grant proposal journal" digits)
  let descriptor : String ← IO.ofExcept (fromJson? descriptor)
  let receipt : Option String ← IO.ofExcept (fromJson? receipt)
  buildState
    (key := ⟨← Hydra.Config.decodeJsonUInt64 request, ← Hydra.Config.decodeJsonUInt64 generation⟩)
    (operation := ← Hydra.Config.decodeJsonUInt64 operation)
    (claimant := ← Hydra.Config.decodeJsonUInt64 claimant)
    (expected := expected)
    (descriptor := descriptor)
    (receipt := receipt)
    (parseReceipt := decodeReceipt "invalid receipt from SQLite grant proposal journal")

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
  let query := SQLiteHistory.query executable database
  return fromSqlBackend {
    prepareSql := fun call => do
      let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
      let expected := Sql.assignmentLiteral call.request.expected
      query s!"
        BEGIN IMMEDIATE;
        INSERT INTO hydra_grant_proposals
          (scope, request_id, generation, operation, claimant, expected, descriptor)
        VALUES ({scope}, '{call.key.request}', '{call.key.generation}', '{call.operation}',
          '{call.request.claimant}', {expected}, X'{descriptor}')
        ON CONFLICT (scope, request_id, generation, operation) DO NOTHING;
        {selectEntries} WHERE {condition scope call.key call.operation};
        COMMIT;"
    lookupSql := fun key operation =>
      query s!"{selectEntries} WHERE {condition scope key operation};"
    pendingSql :=
      query s!"{selectEntries} WHERE scope = {scope} AND receipt IS NULL;"
    settleSql := fun call receipt encoded => do
      let expected := Sql.assignmentLiteral call.request.expected
      let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
      let filter := condition scope call.key call.operation
      let answer ← query s!"
        BEGIN IMMEDIATE;
        UPDATE hydra_grant_proposals SET receipt = '{encoded}'
        WHERE {filter} AND receipt IS NULL AND claimant = '{call.request.claimant}'
          AND expected IS {expected} AND descriptor = X'{descriptor}';
        {selectEntries} WHERE {filter};
        COMMIT;"
      let state ← if answer.isEmpty then pure .unprepared else parseEntry answer
      return classifySettled call receipt state
    parseEntry := parseEntry
    unexpectedPendingMessage := "settled call returned by SQLite pending-proposal query"
  }

end Hydra.Controller.SQLiteGrantProposalJournal
