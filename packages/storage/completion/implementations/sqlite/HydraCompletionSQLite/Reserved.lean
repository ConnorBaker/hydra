module

public import HydraCompletionApi.ReservedEvidence
import HydraCompletionSQLite.Evidence.History
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec

/-! Atomic unit-slot grants in a local SQLite ledger. This history has its own
table namespace, separate from SQLite's unreserved history. -/

namespace Hydra.Completion.ReservedSQLite

open SQLiteHistory

private def defaultTablePrefix := "hydra_reserved"

private def schema (tablePrefix requestColumns : String) : String :=
  recoverableSchema tablePrefix
    "slot_held INTEGER NOT NULL CHECK (slot_held IN (0, 1)), CHECK (slot_held = 0 OR assignment IS NOT NULL), "
    requestColumns ++
  s!"
CREATE TABLE IF NOT EXISTS {tablePrefix}_pool (
  singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
  name BLOB NOT NULL,
  capacity TEXT NOT NULL
) STRICT;
CREATE INDEX IF NOT EXISTS {tablePrefix}_held
  ON {tablePrefix}_grants (slot_held) WHERE slot_held = 1;
"

private def checkPool (execute : String → IO String)
    (tablePrefix pool : String) (slots : UInt64) : IO Unit := do
  let name ← Sql.encodeDispatchDescriptor pool
  let sql := s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tablePrefix}_pool (singleton, name, capacity)
    VALUES (1, X'{name}', '{slots}')
    ON CONFLICT (singleton) DO NOTHING;
    SELECT CASE WHEN name = X'{name}' AND capacity = '{slots}' THEN 'ready' ELSE 'mismatch' END
    FROM {tablePrefix}_pool WHERE singleton = 1;
    COMMIT;"
  unless (← execute sql) == "ready" do
    throw (IO.userError "SQLite reservation pool name or capacity changed")

-- Compare the exact decimal values without narrowing UInt64 to SQLite INTEGER.
private def hasRoom (tablePrefix : String) : String := s!"
  (SELECT (length(usage), usage) < (length(capacity), capacity)
   FROM {tablePrefix}_pool CROSS JOIN (
     SELECT CAST(count(*) AS TEXT) AS usage FROM {tablePrefix}_grants WHERE slot_held = 1
   ) WHERE singleton = 1)"

private def grantReceiptQuery (tablePrefix : String) (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) (descriptor : String) : String :=
  s!"SELECT CASE WHEN claimant <> '{request.claimant}' THEN 'claimant-mismatch'
    WHEN expected IS NOT {Sql.assignmentLiteral request.expected} OR descriptor <> X'{descriptor}'
      THEN 'conflict'
    ELSE COALESCE(assignment, 'rejected') END
  FROM {tablePrefix}_grants
  WHERE {keyCondition key} AND operation = '{operation}'"

private def lookupGrantReceipt (execute : String → IO String) (tablePrefix : String) (key : Key)
    (operation : UInt64) (request : GrantRecovery.Request UInt64 String) :
    IO (Option GrantRecovery.Result) := do
  let descriptor ← Sql.encodeDispatchDescriptor request.descriptor
  let receipt := grantReceiptQuery tablePrefix key operation request descriptor
  Sql.parseGrantReceiptLookup (← execute s!"SELECT COALESCE(({receipt}), 'unrecorded');")

private def unrecordedGrant (tablePrefix : String) (key : Key) (operation : UInt64) : String :=
  s!"NOT EXISTS (SELECT 1 FROM {tablePrefix}_grants
    WHERE {keyCondition key} AND operation = '{operation}')"

private def grantTransaction (tablePrefix : String) (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) (descriptor fresh known : String) : String :=
  let expected := Sql.assignmentLiteral request.expected
  let next := request.expected.elim 0 Nat.succ
  s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tablePrefix}_requests (request_id, generation, state)
    SELECT '{key.request}', '{key.generation}', 'unknown' WHERE {fresh} AND {hasRoom tablePrefix}
    ON CONFLICT (request_id, generation) DO NOTHING;
    INSERT INTO {tablePrefix}_grants
      (request_id, generation, operation, claimant, expected, descriptor, assignment, slot_held)
    SELECT request_id, generation, '{operation}', '{request.claimant}', {expected}, X'{descriptor}',
      assigned, assigned IS NOT NULL
    FROM (
      SELECT r.request_id, r.generation,
        CASE WHEN r.state = 'pending' AND g.assignment IS {expected} THEN '{next}' ELSE NULL END AS assigned
      FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
      WHERE {keyCondition key "r."}
    ) WHERE {fresh} AND {hasRoom tablePrefix}
    ON CONFLICT (request_id, generation, operation) DO NOTHING;
    SELECT COALESCE({known}, (
      SELECT 'reservation-refused' FROM {tablePrefix}_pool
      WHERE singleton = 1 AND NOT {hasRoom tablePrefix}
    ));
    COMMIT;"

private def grant (execute : String → IO String) (tablePrefix : String) (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) : IO ReservedGrant.Result := do
  let descriptor ← Sql.encodeDispatchDescriptor request.descriptor
  let receipt := grantReceiptQuery tablePrefix key operation request descriptor
  let sql := grantTransaction tablePrefix key operation request descriptor
    (unrecordedGrant tablePrefix key operation) s!"({receipt})"
  let answer ← execute sql
  if answer == "reservation-refused" then return .reservationRefused
  return .grant (← Sql.parseGrantResult answer)

private def release (execute : String → IO String) (tablePrefix : String) (key : Key)
    (assignment : Authorized.Assignment) : IO Bool := do
  -- No changed row can mean a replay or a suppressed update. Check the
  -- same charge under the pinned write lock before acknowledging settlement.
  let held := s!"{keyCondition key} AND assignment = '{assignment}' AND slot_held = 1"
  let sql := s!"
    BEGIN IMMEDIATE;
    UPDATE {tablePrefix}_grants SET slot_held = 0 WHERE {held};
    SELECT CASE WHEN EXISTS (SELECT 1 FROM {tablePrefix}_grants WHERE {held})
      THEN 'held' ELSE changes() END;
    COMMIT;"
  match ← execute sql with
  | "1" => return true
  | "0" => return false
  | "held" => throw (IO.userError "SQLite settlement left the reservation held")
  | _ => throw (IO.userError "unexpected settlement result from SQLite")

private def discover (execute : String → IO String) (tablePrefix : String) : IO (Array Key) := do
  let sql := s!"SELECT r.request_id || ':' || r.generation
    FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
    WHERE r.state = 'pending' AND g.slot_held = 1;"
  Sql.parseDispatchKeys (← execute sql)

private def authorityQuery (tablePrefix : String) (key : Key) : String :=
  s!"SELECT COALESCE((
    SELECT CASE
      WHEN r.state = 'unknown' OR (r.state = 'pending' AND r.winning_operation IS NULL) THEN r.state
      ELSE r.state || ':' || COALESCE(g.assignment, 'invalid')
      END
    FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
    WHERE {keyCondition key "r."}
  ), 'unknown');"

private def authority (execute : String → IO String) (tablePrefix : String) (key : Key) :
    IO Authorized.Entry := do
  Sql.parseAuthorityEntry (← execute (authorityQuery tablePrefix key))

private def decodeUInt64 (text : String) : IO UInt64 := do
  let error := IO.userError "invalid completion key in SQLite held slots"
  let some value := text.toNat? | throw error
  if fits : value < UInt64.size then return UInt64.ofNatLT value fits
  throw error

private def held (execute : String → IO String) (tablePrefix : String) :
    IO (Array (Key × Authorized.Assignment)) := do
  let sql := s!"SELECT request_id || ':' || generation || ':' || assignment
    FROM {tablePrefix}_grants WHERE slot_held = 1;"
  let answer ← execute sql
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM fun row => do
    let error := IO.userError "invalid held slot from SQLite"
    let [request, generation, assignment] := row.splitOn ":" | throw error
    let some assignment := assignment.toNat? | throw error
    return (⟨← decodeUInt64 request, ← decodeUInt64 generation⟩, assignment)

private def openAt (executable database : System.FilePath) (pool tablePrefix : String)
    (slots : UInt64) (requestColumns : String)
    (resolve : (String → IO String) → Key → UInt64 → Authorized.Assignment → Decision →
      IO Authorized.ResolveResult)
    (read : (String → IO String) → Key → IO Read) :
    IO (ReservedStore UInt64 UInt64 String Decision Read) := do
  let database ← initializeStore executable database (schema tablePrefix requestColumns)
  let lineage ← pin executable database tablePrefix
  let execute := queryPinned lineage executable database
  checkPool execute tablePrefix pool slots
  return {
    lineage := some lineage
    reserve := reserveRecoverableUsing execute tablePrefix
    grant := grant execute tablePrefix
    lookupGrantReceipt := lookupGrantReceipt execute tablePrefix
    dispatch := fun key => dispatchRecoverableUsing execute tablePrefix key " AND g.slot_held = 1"
    discover := discover execute tablePrefix
    authority := authority execute tablePrefix
    resolve := resolve execute
    read := read execute
    release := release execute tablePrefix
    held := held execute tablePrefix
  }

private def openStatusAt (executable database : System.FilePath) (pool tablePrefix : String)
    (slots : UInt64) : IO ReservedStore :=
  openAt executable database pool tablePrefix slots ""
    (fun execute => resolveRecoverableUsing execute tablePrefix)
    (fun execute => readFromUsing execute s!"{tablePrefix}_requests")

/-- Open a named pool with an immutable unit-slot limit. The configured SQLite
file must keep designating this ledger during use. Trusted callers authenticate
claimants and settle an assignment only after its physical work has stopped.
Commits use the rollback journal and EXTRA synchronization. Unreserved stores
use their own history even when sharing the database file. -/
public def openStore (executable database : System.FilePath) (pool : String) (slots : UInt64) :
    IO ReservedStore :=
  openStatusAt executable database pool defaultTablePrefix slots

/-- Open an independently configured pool in the same database. The stable
namespace identifies its history and accepts lowercase ASCII, digits, and
underscore to preserve distinct SQLite table identifiers. -/
public def openScopedStore (executable database : System.FilePath) (pool : String) (slots : UInt64)
    (name : String) : IO ReservedStore := do
  unless !name.isEmpty && name.length <= 128 && name.toList.all (fun char =>
      ('a' <= char && char <= 'z') || ('0' <= char && char <= '9') || char == '_') do
    throw (IO.userError "expected a SQLite reservation scope of 1 through 128 lowercase ASCII letters, digits or underscores")
  openStatusAt executable database pool ("hydra_scoped_reserved_" ++ name) slots

/-- Open a named pool in which the guarded completion records the exact
success reference in the same ledger as grants and holds. The separate
namespace preserves legacy status-only and unreserved histories. Opening
this adapter does not move an existing workload to it. -/
public def openEvidenceStore (executable database : System.FilePath) (pool : String)
    (slots : UInt64) : IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray) := do
  let tablePrefix := "hydra_reserved_evidenced"
  openAt executable database pool tablePrefix slots SQLiteEvidence.History.requestColumns
    (fun execute => SQLiteEvidence.History.resolveAtUsing execute tablePrefix)
    (fun execute => SQLiteEvidence.History.readAtUsing execute tablePrefix)

end Hydra.Completion.ReservedSQLite
