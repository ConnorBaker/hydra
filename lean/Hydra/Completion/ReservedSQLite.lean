module

public import Hydra.Completion.Reserved
import Hydra.Completion.SQLiteHistory
import Hydra.Completion.Sql

/-! Atomic unit-slot grants in a local SQLite ledger. This history has its own
table namespace, separate from SQLite's unreserved history. -/

namespace Hydra.Completion.ReservedSQLite

open SQLiteHistory

private def tablePrefix := "hydra_reserved"

private def schema : String :=
  recoverableSchema tablePrefix
    "slot_held INTEGER NOT NULL CHECK (slot_held IN (0, 1)), CHECK (slot_held = 0 OR assignment IS NOT NULL), " ++
  "
CREATE TABLE IF NOT EXISTS hydra_reserved_pool (
  singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
  name BLOB NOT NULL,
  capacity TEXT NOT NULL
) STRICT;
CREATE INDEX IF NOT EXISTS hydra_reserved_held
  ON hydra_reserved_grants (slot_held) WHERE slot_held = 1;
"

private def checkPool (executable database : System.FilePath) (pool : String)
    (slots : UInt64) : IO Unit := do
  let name ← Sql.encodeDispatchDescriptor pool
  let sql := s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_reserved_pool (singleton, name, capacity)
    VALUES (1, X'{name}', '{slots}')
    ON CONFLICT (singleton) DO NOTHING;
    SELECT CASE WHEN name = X'{name}' AND capacity = '{slots}' THEN 'ready' ELSE 'mismatch' END
    FROM hydra_reserved_pool WHERE singleton = 1;
    COMMIT;"
  unless (← query executable database sql) == "ready" do
    throw (IO.userError "SQLite reservation pool name or capacity changed")

-- Compare the exact decimal values without narrowing UInt64 to SQLite INTEGER.
private def hasRoom : String := "
  (SELECT (length(usage), usage) < (length(capacity), capacity)
   FROM hydra_reserved_pool CROSS JOIN (
     SELECT CAST(count(*) AS TEXT) AS usage FROM hydra_reserved_grants WHERE slot_held = 1
   ) WHERE singleton = 1)"

private def grantReceiptQuery (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) (descriptor : String) : String :=
  s!"SELECT CASE WHEN claimant <> '{request.claimant}' THEN 'claimant-mismatch'
    WHEN expected IS NOT {Sql.assignmentLiteral request.expected} OR descriptor <> X'{descriptor}'
      THEN 'conflict'
    ELSE COALESCE(assignment, 'rejected') END
  FROM hydra_reserved_grants
  WHERE {keyCondition key} AND operation = '{operation}'"

private def lookupGrantReceipt (executable database : System.FilePath) (key : Key)
    (operation : UInt64) (request : GrantRecovery.Request UInt64 String) :
    IO (Option GrantRecovery.Result) := do
  let descriptor ← Sql.encodeDispatchDescriptor request.descriptor
  let receipt := grantReceiptQuery key operation request descriptor
  Sql.parseGrantReceiptLookup (← query executable database s!"SELECT COALESCE(({receipt}), 'unrecorded');")

private def grant (executable database : System.FilePath) (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) : IO ReservedGrant.Result := do
  let descriptor ← Sql.encodeDispatchDescriptor request.descriptor
  let receipt := grantReceiptQuery key operation request descriptor
  let expected := Sql.assignmentLiteral request.expected
  let next := request.expected.elim 0 Nat.succ
  let fresh := s!"NOT EXISTS (SELECT 1 FROM hydra_reserved_grants
    WHERE {keyCondition key} AND operation = '{operation}')"
  let sql := s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_reserved_requests (request_id, generation, state)
    SELECT '{key.request}', '{key.generation}', 'unknown' WHERE {fresh} AND {hasRoom}
    ON CONFLICT (request_id, generation) DO NOTHING;
    INSERT INTO hydra_reserved_grants
      (request_id, generation, operation, claimant, expected, descriptor, assignment, slot_held)
    SELECT request_id, generation, '{operation}', '{request.claimant}', {expected}, X'{descriptor}',
      assigned, assigned IS NOT NULL
    FROM (
      SELECT r.request_id, r.generation,
        CASE WHEN r.state = 'pending' AND g.assignment IS {expected} THEN '{next}' ELSE NULL END AS assigned
      FROM hydra_reserved_requests AS r {winningGrantJoin tablePrefix}
      WHERE {keyCondition key "r."}
    ) WHERE {fresh} AND {hasRoom}
    ON CONFLICT (request_id, generation, operation) DO NOTHING;
    SELECT COALESCE(({receipt}), (
      SELECT 'reservation-refused' FROM hydra_reserved_pool
      WHERE singleton = 1 AND NOT {hasRoom}
    ));
    COMMIT;"
  let answer ← query executable database sql
  if answer == "reservation-refused" then return .reservationRefused
  return .grant (← Sql.parseGrantResult answer)

private def release (executable database : System.FilePath) (key : Key)
    (assignment : Authorized.Assignment) : IO Bool := do
  let sql := s!"
    BEGIN IMMEDIATE;
    UPDATE hydra_reserved_grants SET slot_held = 0
    WHERE {keyCondition key} AND assignment = '{assignment}' AND slot_held = 1;
    SELECT changes();
    COMMIT;"
  match ← query executable database sql with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "unexpected settlement result from SQLite")

private def discover (executable database : System.FilePath) : IO (Array Key) := do
  let sql := s!"SELECT r.request_id || ':' || r.generation
    FROM hydra_reserved_requests AS r {winningGrantJoin tablePrefix}
    WHERE r.state = 'pending' AND g.slot_held = 1;"
  Sql.parseDispatchKeys (← query executable database sql)

private def authority (executable database : System.FilePath) (key : Key) :
    IO Authorized.Entry := do
  let sql := s!"SELECT COALESCE((
    SELECT CASE
      WHEN r.state = 'unknown' OR (r.state = 'pending' AND r.winning_operation IS NULL) THEN r.state
      ELSE r.state || ':' || COALESCE(g.assignment, 'invalid')
      END
    FROM hydra_reserved_requests AS r {winningGrantJoin tablePrefix}
    WHERE {keyCondition key "r."}
  ), 'unknown');"
  Sql.parseAuthorityEntry (← query executable database sql)

private def decodeUInt64 (text : String) : IO UInt64 := do
  let error := IO.userError "invalid completion key in SQLite held slots"
  let some value := text.toNat? | throw error
  if fits : value < UInt64.size then return UInt64.ofNatLT value fits
  throw error

private def held (executable database : System.FilePath) :
    IO (Array (Key × Authorized.Assignment)) := do
  let sql := "SELECT request_id || ':' || generation || ':' || assignment
    FROM hydra_reserved_grants WHERE slot_held = 1;"
  let answer ← query executable database sql
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM fun row => do
    let error := IO.userError "invalid held slot from SQLite"
    let [request, generation, assignment] := row.splitOn ":" | throw error
    let some assignment := assignment.toNat? | throw error
    return (⟨← decodeUInt64 request, ← decodeUInt64 generation⟩, assignment)

/-- Open a named pool with an immutable unit-slot limit. The configured SQLite
file must keep designating this ledger during use. Trusted callers authenticate
claimants and settle an assignment only after its physical work has stopped.
Commits use the rollback journal and EXTRA synchronization. Unreserved stores
use their own history even when sharing the database file. -/
public def openStore (executable database : System.FilePath) (pool : String) (slots : UInt64) :
    IO ReservedStore := do
  let database ← initializeStore executable database schema
  checkPool executable database pool slots
  return {
    reserve := reserveRecoverable executable database tablePrefix
    grant := grant executable database
    lookupGrantReceipt := lookupGrantReceipt executable database
    dispatch := fun key => dispatchRecoverable executable database tablePrefix key " AND g.slot_held = 1"
    discover := discover executable database
    authority := authority executable database
    resolve := resolveRecoverable executable database tablePrefix
    read := readFrom executable database "hydra_reserved_requests"
    release := release executable database
    held := held executable database
  }

end Hydra.Completion.ReservedSQLite
