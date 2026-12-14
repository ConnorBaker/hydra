module

public import HydraCompletionApi.Reserved
public import HydraAuthority.ProposalRetirement
import all HydraCompletion.ReservedSQLite
import HydraCompletionSql.SQLiteHistory
import HydraCompletionSql.Codec

/-! Exact proposal retirement in one SQLite unit-slot authority.
An optional adapter adds a retained fence at an unused operation identity.
Fresh comparisons and fences compete under the same SQLite writer lock.
An insertion guard also covers previously opened stock grant callers. -/

namespace Hydra.Completion.ReservedSQLite.Retirement

open Hydra.Completion.SQLiteHistory (absoluteDatabasePath keyCondition queryPinned)
open Hydra.ProposalRetirement (Submission)

/-- The full first-grant operation in this reserved SQLite ledger. -/
public abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

/-- A completion scope with explicit observations of proposal retirement.
Authorization of new placements and fresh retirements remains with the
trusted calling protocol. -/
public structure Ledger where
  /-- The ordinary scoped port supplies dispatch, completion, and settlement. -/
  pool : ReservedStore
  /-- Read the exact past comparison or retirement without changing either. -/
  observe : Call → IO (Option Hydra.ProposalRetirement.Observation)
  /-- Return the exact past decision, or retire if currently permitted.
  A timeout or other I/O failure can leave this effect uncertain. -/
  retire : (call : Call) → (permitted : Bool) → IO Hydra.ProposalRetirement.Retirement
  /-- Recheck the fence and capacity as part of the guarded grant transaction. -/
  submit : Call → IO Submission

private def tablePrefix := defaultTablePrefix

private def install : String := s!"
  BEGIN IMMEDIATE;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_retirements (
    request_id TEXT NOT NULL,
    generation TEXT NOT NULL,
    operation TEXT NOT NULL,
    claimant TEXT NOT NULL,
    expected TEXT,
    descriptor BLOB NOT NULL CHECK (length(descriptor) <= 16384),
    PRIMARY KEY (request_id, generation, operation)
  ) STRICT;
  CREATE TRIGGER IF NOT EXISTS {tablePrefix}_no_retired_grant
  BEFORE INSERT ON {tablePrefix}_grants
  WHEN EXISTS (
    SELECT 1 FROM {tablePrefix}_retirements AS r
    WHERE (r.request_id, r.generation, r.operation) = (NEW.request_id, NEW.generation, NEW.operation)
  )
  BEGIN
    SELECT RAISE(ABORT, 'a retired proposal cannot acquire a grant');
  END;
  COMMIT;"

private def address (call : Call) : String :=
  s!"{keyCondition call.key} AND operation = '{call.operation}'"

private def known (call : Call) (descriptor : String) : String :=
  let retired := s!"SELECT CASE
    WHEN claimant = '{call.request.claimant}' AND expected IS {Sql.assignmentLiteral call.request.expected}
      AND descriptor = X'{descriptor}' THEN 'retired'
    ELSE 'retirement-conflict' END
    FROM {tablePrefix}_retirements WHERE {address call}"
  let comparison := grantReceiptQuery tablePrefix call.key call.operation call.request descriptor
  s!"COALESCE(({retired}), ({comparison}))"

private def readKnown (answer : String) : IO Hydra.ProposalRetirement.Observation :=
  match answer with
  | "retired" => pure .retired
  | "retirement-conflict" => pure .conflict
  | _ => .comparison <$> Sql.parseGrantResult answer

private def observe (execute : String → IO String) (call : Call) :
    IO (Option Hydra.ProposalRetirement.Observation) := do
  let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
  let answer ← execute s!"SELECT COALESCE({known call descriptor}, 'unrecorded');"
  if answer == "unrecorded" then return none
  some <$> readKnown answer

private def retire (execute : String → IO String) (call : Call) (permitted : Bool) :
    IO Hydra.ProposalRetirement.Retirement := do
  let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
  let expected := Sql.assignmentLiteral call.request.expected
  let permission := if permitted then "1" else "0"
  let answer ← execute s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tablePrefix}_retirements (request_id, generation, operation, claimant, expected, descriptor)
    SELECT '{call.key.request}', '{call.key.generation}', '{call.operation}', '{call.request.claimant}',
      {expected}, X'{descriptor}'
    WHERE {permission} AND {unrecordedGrant tablePrefix call.key call.operation}
    ON CONFLICT (request_id, generation, operation) DO NOTHING;
    SELECT COALESCE({known call descriptor}, 'declined');
    COMMIT;"
  if answer == "declined" then return .declined
  return .observed (← readKnown answer)

private def submit (execute : String → IO String) (call : Call) : IO Submission := do
  let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
  let fresh := s!"{unrecordedGrant tablePrefix call.key call.operation}
    AND NOT EXISTS (SELECT 1 FROM {tablePrefix}_retirements WHERE {address call})"
  let answer ← execute
    (grantTransaction tablePrefix call.key call.operation call.request descriptor fresh (known call descriptor))
  if answer == "reservation-refused" then return .grant .reservationRefused
  match ← readKnown answer with
  | .retired => return .retired
  | .conflict => return .conflict
  | .comparison receipt => return .grant (.grant receipt)

/-- Enable exact retirement for the named default SQLite reservation pool.
The existing quota and assignments keep their meaning. An existing generic
grant handle cannot insert a comparison at a retired key. Use the typed port
to distinguish that permanent retirement from a failed call or a refusal. -/
public def openStore (executable database : System.FilePath) (pool : String) (slots : UInt64) :
    IO Ledger := do
  let database ← absoluteDatabasePath database
  let history ← ReservedSQLite.openStore executable database pool slots
  let some lineage := history.lineage | throw (IO.userError "missing SQLite retirement ledger identity")
  let execute := queryPinned lineage executable database
  discard <| execute install
  return ⟨history, observe execute, retire execute, submit execute⟩

end Hydra.Completion.ReservedSQLite.Retirement
