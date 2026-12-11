module

public import Hydra.Completion.ResourceReservation
import all Hydra.Completion.ReservedSQLite
import Hydra.Completion.SQLiteHistory
import Hydra.Completion.Sql
import Std.Data.HashSet.Basic

/-! One local SQLite authority for a finite vector of named limits.
The writer checks capacity and installs the comparison and all its charges in
one transaction. Retained charge rows describe historical comparisons;
only unsettled successful grants count toward the current load. -/

namespace Hydra.Completion.ResourceReservedSQLite

open Hydra.Completion.ResourceReservation (Binding Charge Limit Load)
open Hydra.Completion.SQLiteHistory
open Lean (Json fromJson?)

private def tablePrefix := "hydra_resource_reserved"
private def integerMax : Nat := 9223372036854775807

private def schema : String :=
  recoverableSchema tablePrefix
    "slot_held INTEGER NOT NULL CHECK (slot_held IN (0, 1)), CHECK (slot_held = 0 OR assignment IS NOT NULL), " ++
  s!"
  BEGIN IMMEDIATE;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_scope (
    singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
    name BLOB NOT NULL
  ) STRICT;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_limits (
    name BLOB PRIMARY KEY NOT NULL,
    capacity INTEGER NOT NULL CHECK (capacity >= 0)
  ) STRICT;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_charges (
    request_id TEXT NOT NULL,
    generation TEXT NOT NULL,
    operation TEXT NOT NULL,
    resource BLOB NOT NULL REFERENCES {tablePrefix}_limits (name),
    units INTEGER NOT NULL CHECK (units >= 0),
    PRIMARY KEY (request_id, generation, operation, resource),
    FOREIGN KEY (request_id, generation, operation)
      REFERENCES {tablePrefix}_grants (request_id, generation, operation)
  ) STRICT;
  CREATE INDEX IF NOT EXISTS {tablePrefix}_charges_resource ON {tablePrefix}_charges (resource);
  COMMIT;"

private def pairs (rows : Array (String × Nat)) : String :=
  if rows.isEmpty then "SELECT NULL, NULL WHERE 0"
  else "VALUES " ++ String.intercalate ", " (rows.toList.map fun (name, amount) =>
    s!"(X'{Sql.encodeBlob name.toUTF8}', {amount})")

private def configure (executable database : System.FilePath) (pool : String)
    (limits : Array Limit) : IO Unit := do
  let name ← Sql.encodeDispatchDescriptor pool
  let rows := pairs (limits.map fun limit => (limit.name, limit.maximum))
  let configured := s!"WITH configured(name, capacity) AS ({rows})"
  let answer ← query executable database s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tablePrefix}_scope VALUES (1, X'{name}') ON CONFLICT DO NOTHING;
    {configured}
    INSERT INTO {tablePrefix}_limits (name, capacity)
    SELECT name, capacity FROM configured WHERE changes() = 1;
    {configured}
    SELECT CASE WHEN name = X'{name}'
      AND NOT EXISTS (SELECT * FROM configured EXCEPT SELECT * FROM {tablePrefix}_limits)
      AND NOT EXISTS (SELECT * FROM {tablePrefix}_limits EXCEPT SELECT * FROM configured)
      THEN 'ready' ELSE 'mismatch' END
    FROM {tablePrefix}_scope WHERE singleton = 1;
    COMMIT;"
  unless answer == "ready" do
    throw (IO.userError "SQLite resource reservation scope or limits changed")

private def heldUnits (resource : String) : String := s!"
  SELECT COALESCE(SUM(c.units), 0)
  FROM {tablePrefix}_charges AS c
  JOIN {tablePrefix}_grants AS g USING (request_id, generation, operation)
  WHERE c.resource = {resource} AND g.slot_held = 1"

-- The subtraction compares exact signed integers without adding a prospective
-- charge to the held total. In a valid ledger each held sum is already at
-- most its configured limit.
private def fits : String := s!"
  NOT EXISTS (
    SELECT 1 FROM demand AS d
    LEFT JOIN {tablePrefix}_limits AS l ON l.name = d.name
    WHERE l.name IS NULL OR d.units > l.capacity - ({heldUnits "d.name"})
  )"

private def grant (executable database : System.FilePath) (resources : Std.HashSet String)
    (key : Key) (operation : UInt64) (request : GrantRecovery.Request UInt64 String) :
    IO ReservedGrant.Result := do
  let binding ← IO.ofExcept (Binding.decode request.descriptor)
  unless binding.demand.all (fun row => resources.contains row.name && row.units ≤ integerMax) do
    throw (IO.userError "SQLite resource demand requires configured names and signed 64-bit quantities")
  let descriptor ← Sql.encodeDispatchDescriptor request.descriptor
  let rows := pairs (binding.demand.map fun row => (row.name, row.units))
  let demand := s!"WITH demand(name, units) AS ({rows})"
  let fresh := ReservedSQLite.unrecordedGrant tablePrefix key operation
  let receipt := ReservedSQLite.grantReceiptQuery tablePrefix key operation request descriptor
  let expected := Sql.assignmentLiteral request.expected
  let next := request.expected.elim 0 Nat.succ
  let answer ← query executable database s!"
    BEGIN IMMEDIATE;
    {demand}
    INSERT INTO {tablePrefix}_requests (request_id, generation, state)
    SELECT '{key.request}', '{key.generation}', 'unknown' WHERE {fresh} AND {fits}
    ON CONFLICT (request_id, generation) DO NOTHING;
    {demand}
    INSERT INTO {tablePrefix}_grants
      (request_id, generation, operation, claimant, expected, descriptor, assignment, slot_held)
    SELECT request_id, generation, '{operation}', '{request.claimant}', {expected}, X'{descriptor}',
      assigned, assigned IS NOT NULL
    FROM (
      SELECT r.request_id, r.generation,
        CASE WHEN r.state = 'pending' AND g.assignment IS {expected} THEN '{next}' ELSE NULL END AS assigned
      FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
      WHERE {keyCondition key "r."}
    ) WHERE {fresh} AND {fits}
    ON CONFLICT (request_id, generation, operation) DO NOTHING;
    {demand}
    INSERT INTO {tablePrefix}_charges (request_id, generation, operation, resource, units)
    SELECT '{key.request}', '{key.generation}', '{operation}', name, units
    FROM demand WHERE changes() = 1;
    SELECT COALESCE(({receipt}), 'reservation-refused');
    COMMIT;"
  if answer == "reservation-refused" then return .reservationRefused
  return .grant (← Sql.parseGrantResult answer)

private def capacity (executable database : System.FilePath) : IO (Array Load) := do
  let answer ← query executable database s!"
    SELECT json_array(CAST(l.name AS TEXT), CAST(l.capacity AS TEXT),
      CAST(({heldUnits "l.name"}) AS TEXT))
    FROM {tablePrefix}_limits AS l ORDER BY l.name;"
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM fun row => do
    let invalid := IO.userError "unexpected SQLite resource capacity observation"
    let values : Array String ← IO.ofExcept (Json.parse row >>= fromJson?)
    let #[name, capacity, used] := values | throw invalid
    let some limit := capacity.toNat? | throw invalid
    let some held := used.toNat? | throw invalid
    unless held ≤ limit do throw invalid
    return ⟨name, limit, held⟩

/-- Open an independent named vector authority with immutable limits. SQLite
stores each quantity exactly in its nonnegative signed integer range. A
deployment retains this scope and the file it designates. Trusted callers
authenticate requests and establish quiescence before releasing an attempt. -/
public def validateLimits (pool : String) (limits : Array Limit) : Except String Unit := do
  let names := limits.map (·.name)
  unless !pool.trimAscii.isEmpty && (names.toList.eraseDups.length == names.size) &&
      limits.all (fun limit => !limit.name.trimAscii.isEmpty && limit.maximum ≤ integerMax) do
    throw "configure a named pool with distinct resources and signed 64-bit limits"

/-- Open the local writer for one immutable configuration of named limits. -/
public def openStore (executable database : System.FilePath) (pool : String) (limits : Array Limit) :
    IO ResourceReservation.Store := do
  IO.ofExcept (validateLimits pool limits)
  let names := limits.map (·.name)
  let database ← initializeStore executable database schema
  configure executable database pool limits
  return ⟨{
      reserve := reserveRecoverable executable database tablePrefix
      grant := grant executable database (Std.HashSet.ofList names.toList)
      lookupGrantReceipt := ReservedSQLite.lookupGrantReceipt executable database tablePrefix
      dispatch := fun key => dispatchRecoverable executable database tablePrefix key " AND g.slot_held = 1"
      discover := ReservedSQLite.discover executable database tablePrefix
      authority := ReservedSQLite.authority executable database tablePrefix
      resolve := resolveRecoverable executable database tablePrefix
      read := readFrom executable database s!"{tablePrefix}_requests"
      release := ReservedSQLite.release executable database tablePrefix
      held := ReservedSQLite.held executable database tablePrefix
    }, capacity executable database⟩

end Hydra.Completion.ResourceReservedSQLite
