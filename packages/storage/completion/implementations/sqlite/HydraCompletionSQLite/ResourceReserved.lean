module

public import HydraCompletionApi.ResourceReservation.Json
public import HydraAuthority.GrantProposal
import all HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec
import HydraSqlApi.Identifier
import HydraFoundation.Config
import HydraFoundation.Distinct
import Std.Data.HashSet.Basic

/-! One local SQLite authority for a finite vector of named limits.
The writer checks capacity and installs the comparison and all its charges in
one transaction. Retained charge rows describe historical comparisons;
only unsettled successful grants count toward the current load. -/

namespace Hydra.Completion.ResourceReservedSQLite

open Hydra.Completion.ResourceReservation (Binding Charge Limit Load)
open Hydra.Completion.SQLiteHistory
open Lean (Json fromJson?)

public def tablePrefix := "hydra_resource_reserved"
private def integerMax : Nat := Hydra.Config.maxSignedInt64

private def schema : String :=
  recoverableSchema tablePrefix
    "slot_held INTEGER NOT NULL CHECK (slot_held IN (0, 1)), CHECK (slot_held = 0 OR assignment IS NOT NULL), " ++
  s!"
  BEGIN IMMEDIATE;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_scope (
    singleton INTEGER PRIMARY KEY CHECK (singleton = 1), name BLOB NOT NULL) STRICT;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_limits (
    name BLOB PRIMARY KEY NOT NULL, capacity INTEGER NOT NULL CHECK (capacity >= 0)) STRICT;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_charges (
    request_id TEXT NOT NULL, generation TEXT NOT NULL, operation TEXT NOT NULL,
    resource BLOB NOT NULL REFERENCES {tablePrefix}_limits (name),
    units INTEGER NOT NULL CHECK (units >= 0),
    PRIMARY KEY (request_id, generation, operation, resource),
    FOREIGN KEY (request_id, generation, operation)
      REFERENCES {tablePrefix}_grants (request_id, generation, operation)) STRICT;
  CREATE INDEX IF NOT EXISTS {tablePrefix}_charges_resource ON {tablePrefix}_charges (resource);
  CREATE INDEX IF NOT EXISTS {tablePrefix}_held_cursor ON
    {tablePrefix}_grants(length(request_id), request_id, generation, operation) WHERE slot_held = 1;
  COMMIT;"

public def pairs (rows : Array (String × Nat)) : String :=
  if rows.isEmpty then "SELECT NULL, NULL WHERE 0"
  else "VALUES " ++ String.intercalate ", " (rows.toList.map fun (name, amount) =>
    s!"({Hydra.Sql.SQLite.sqlUtf8Blob name}, {amount})")

/-- SQLite guard for the named launch journal's grant alias `g`. Compare
the full demand to the original charge rows in the claiming transaction.
Missing, additional or altered charges all prevent consumption. -/
public def exactCharges (descriptor : String) : String := Id.run do
  let .ok binding := Binding.decode descriptor | return "0"
  unless binding.demand.all (·.units ≤ integerMax) do return "0"
  let rows := pairs (binding.demand.map fun charge => (charge.name, charge.units))
  return s!"(WITH demand(resource, units) AS ({rows}),
         charged AS (SELECT c.resource, c.units FROM {tablePrefix}_charges AS c
           WHERE (c.request_id, c.generation, c.operation) = (g.request_id, g.generation, g.operation))
    SELECT NOT EXISTS (SELECT * FROM demand EXCEPT SELECT * FROM charged)
       AND NOT EXISTS (SELECT * FROM charged EXCEPT SELECT * FROM demand))"

private def configure (execute : String → IO String) (pool : String)
    (limits : Array Limit) : IO Unit := do
  discard <| Sql.encodeDispatchDescriptor pool
  let name := Hydra.Sql.SQLite.sqlUtf8Blob pool
  let rows := pairs (limits.map fun limit => (limit.name, limit.maximum))
  let configured := s!"WITH configured(name, capacity) AS ({rows})"
  let answer ← tx execute s!"INSERT INTO {tablePrefix}_scope VALUES (1, {name}) ON CONFLICT DO NOTHING;
    {configured} INSERT INTO {tablePrefix}_limits (name, capacity) SELECT name, capacity FROM configured WHERE changes() = 1;
    {configured} SELECT CASE WHEN name = {name}
      AND NOT EXISTS (SELECT * FROM configured EXCEPT SELECT * FROM {tablePrefix}_limits)
      AND NOT EXISTS (SELECT * FROM {tablePrefix}_limits EXCEPT SELECT * FROM configured)
      THEN 'ready' ELSE 'mismatch' END FROM {tablePrefix}_scope WHERE singleton = 1;"
  unless answer == "ready" do
    throw (IO.userError "SQLite resource reservation scope or limits changed")

private def heldUnits (resource : String) : String := s!"
  SELECT COALESCE(SUM(c.units), 0) FROM {tablePrefix}_charges AS c
  JOIN {tablePrefix}_grants AS g USING (request_id, generation, operation)
  WHERE c.resource = {resource} AND g.slot_held = 1"

-- The subtraction compares exact signed integers without adding a prospective
-- charge to the held total. In a valid ledger each held sum is already at
-- most its configured limit.
private def fits : String := s!"
  NOT EXISTS (SELECT 1 FROM demand AS d LEFT JOIN {tablePrefix}_limits AS l ON l.name = d.name
    WHERE l.name IS NULL OR d.units > l.capacity - ({heldUnits "d.name"}))"

private def grant (execute : String → IO String) (resources : Std.HashSet String)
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
  let answer ← tx execute s!"
    {demand}
    INSERT INTO {tablePrefix}_requests (request_id, generation, state)
    SELECT '{key.request}', '{key.generation}', 'unknown' WHERE {fresh} AND {fits} ON CONFLICT (request_id, generation) DO NOTHING;
    {demand}
    INSERT INTO {tablePrefix}_grants (request_id, generation, operation, claimant, expected, descriptor, assignment, slot_held)
    SELECT request_id, generation, '{operation}', '{request.claimant}', {expected}, X'{descriptor}', assigned, assigned IS NOT NULL
    FROM (SELECT r.request_id, r.generation, CASE WHEN r.state = 'pending' AND g.assignment IS {expected} THEN '{next}' ELSE NULL END AS assigned
      FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix} WHERE {keyCondition key "r."})
    WHERE {fresh} AND {fits} ON CONFLICT (request_id, generation, operation) DO NOTHING;
    {demand}
    INSERT INTO {tablePrefix}_charges (request_id, generation, operation, resource, units)
    SELECT '{key.request}', '{key.generation}', '{operation}', name, units FROM demand WHERE changes() = 1;
    SELECT COALESCE(({receipt}), 'reservation-refused');"
  Sql.parseReservedGrant answer

private def capacity (execute : String → IO String) : IO (Array Load) := do
  let answer ← execute s!"
    SELECT json_array(CAST(l.name AS TEXT), CAST(l.capacity AS TEXT),
      CAST(({heldUnits "l.name"}) AS TEXT))
    FROM {tablePrefix}_limits AS l ORDER BY l.name;"
  let invalid := "unexpected SQLite resource capacity observation"
  Hydra.Sql.parseLines answer fun row => do
    let #[name, capacity, used] ← Hydra.Sql.decodeJsonArr invalid row | throw (IO.userError invalid)
    let name : String ← IO.ofExcept (fromJson? name)
    let limit ← Hydra.Sql.parseNatIO invalid (← IO.ofExcept (fromJson? capacity))
    let held ← Hydra.Sql.parseNatIO invalid (← IO.ofExcept (fromJson? used))
    unless held ≤ limit do throw (IO.userError invalid)
    return ⟨name, limit, held⟩

private def validScope (lineage : LedgerLineage) (identity : String) : Bool :=
  lineage.domain == tablePrefix && identity.utf8ByteSize == 64 && (Sql.decodeBlob identity).isSome

private def scopedQuery (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (identity pool sql : String) : IO String := do
  unless validScope lineage identity do throw (IO.userError "expected a scoped named reservation ledger")
  let text ← SQLiteHistory.queryPinnedLines lineage sqlite database s!"BEGIN;
    SELECT EXISTS (SELECT 1 FROM {tablePrefix}_scope WHERE singleton = 1 AND name = {Hydra.Sql.SQLite.sqlUtf8Blob pool})
      AND EXISTS (SELECT 1 FROM hydra_resource_worker_scope WHERE singleton = 1 AND identity = X'{identity}');
    {sql} COMMIT;"
  let "1" :: rows := text.splitOn "\n" | throw (IO.userError "named capacity scope changed")
  return String.intercalate "\n" rows

/-- Read all limits and held charges at one cut guarded by the original
ledger lineage, worker scope and configured pool. -/
public def scopedCapacity (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (identity pool : String) : IO (Array Load) :=
  capacity (scopedQuery sqlite database lineage identity pool)

/-- Count grants still held in the inclusive request interval, once per
assignment irrespective of demand or current winner. Preserve the supplied
claimant order, including zeros, under the same guards as capacity. -/
public def scopedHeldCounts (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (identity pool : String) (first last : UInt64) (claimants : Array UInt64) :
    IO (Array (UInt64 × Nat)) := do
  unless first ≤ last do throw (IO.userError "invalid reservation request interval")
  let lo := toString first
  let hi := toString last
  let roster := (Lean.toJson (claimants.map toString)).compress
  let rows ← scopedQuery sqlite database lineage identity pool s!"
    WITH held AS (SELECT claimant, count(*) AS n FROM {tablePrefix}_grants WHERE slot_held = 1
        AND (length(request_id), request_id) >= ({lo.length}, '{lo}')
        AND (length(request_id), request_id) <= ({hi.length}, '{hi}') GROUP BY claimant)
    SELECT json_array(r.value, coalesce(h.n, 0))
    FROM json_each('{roster}') AS r LEFT JOIN held AS h ON h.claimant = r.value ORDER BY r.key;"
  Hydra.Sql.parseLines rows fun row => IO.ofExcept (Json.parse row >>= fromJson?)

-- Read only the winner in the same pinned transaction as its decision.
-- Historical charges can outlive a replacement or a terminal outcome.
private def decision (readGrants : Bool) (key : Key) : String :=
  ReservedSQLite.authorityQuery tablePrefix key ++ if !readGrants then "" else s!"
    SELECT COALESCE((
      SELECT g.operation || ':' || g.claimant || ':' || g.assignment || ':' || g.slot_held
      FROM {tablePrefix}_requests AS r {SQLiteHistory.winningGrantJoin tablePrefix}
      WHERE {SQLiteHistory.keyCondition key "r."}
    ), '-');"

private def invalidPage := IO.userError "inconsistent SQLite catalog observation"

/-- Check a registration binding and read the decisions and exact comparisons
in input order in one pinned transaction. The caller supplies the winner row
decoder shared with its other providers. Offer labels are opaque to storage. -/
public def decisionPage (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (identity binding : String)
    (requests : Array (Key × Array (β × UInt64 × GrantRecovery.Request UInt64 String)))
    (observe : Option (Key → Authorized.Entry → String → IO α)) :
    IO (List (Key × Authorized.Entry × Option α × List (β × UInt64 × Option GrantRecovery.Result))) := do
  unless validScope lineage identity do throw invalidPage
  let sql ← requests.mapM fun (key, offers) => do
    let mut statement := decision observe.isSome key
    for (_, op, request) in offers do
      let bytes ← Sql.encodeDispatchDescriptor request.descriptor
      let receipt := ReservedSQLite.grantReceiptQuery tablePrefix key op request bytes
      statement := statement ++ s!"\nSELECT COALESCE(({receipt}), 'unrecorded');"
    return statement
  let reply ← SQLiteHistory.queryPinned lineage sqlite database s!"
    BEGIN;
    SELECT COALESCE((SELECT lower(hex(evaluation)) || ':' || lower(hex(realization))
      FROM hydra_queue_registration_binding WHERE singleton = 1
      AND EXISTS (SELECT 1 FROM hydra_resource_worker_scope WHERE singleton = 1 AND identity = X'{identity}')), 'missing');
    {String.intercalate "\n" sql.toList}
    COMMIT;"
  let got :: lines := reply.splitOn "\n" | throw invalidPage
  unless got != "missing" && !binding.isEmpty && binding == got do throw invalidPage
  let mut rest := lines
  let mut result := #[]
  for (key, offers) in requests do
    let line :: tail := rest | throw invalidPage
    let entry ← Sql.parseAuthorityEntry line
    rest := tail
    let mut winner := none
    if let some decode := observe then
      let row :: tail := rest | throw invalidPage
      winner := some (← decode key entry row)
      rest := tail
    let mut reads := #[]
    for (label, op, _) in offers do
      let line :: tail := rest | throw invalidPage
      reads := reads.push (label, op, ← Sql.parseGrantReceiptLookup line)
      rest := tail
    result := result.push (key, entry, winner, reads.toList)
  unless rest.isEmpty do throw invalidPage
  return result.toList

/-- Open an independent named vector authority with immutable limits. SQLite
stores each quantity exactly in its nonnegative signed integer range. A
deployment retains this scope and the file it designates. Trusted callers
authenticate requests and establish quiescence before releasing an attempt. -/
public def validateLimits (pool : String) (limits : Array Limit) : Except String Unit := do
  unless !pool.trimAscii.isEmpty && limits.allDistinctBy (·.name) &&
      limits.all (fun limit => !limit.name.trimAscii.isEmpty && limit.maximum ≤ integerMax) do
    throw "configure a named pool with distinct resources and signed 64-bit limits"

/-- Check the original exact hold and read its generation's winner in
one snapshot, including after the winner's own release. The immutable
comparison inputs are checked separately by exact grant receipt lookup. -/
public def winnerWhileHeldUsing (execute : String → IO String) (key : Key)
    (held : GrantRecovery.Dispatch UInt64 UInt64 String) :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) := do
  let descriptor ← Sql.encodeDispatchDescriptor held.descriptor
  let answer ← execute s!"SELECT COALESCE((
      SELECT {SQLiteHistory.dispatchProjection "w."} FROM {tablePrefix}_grants AS g
      JOIN {tablePrefix}_requests AS r USING (request_id, generation)
      JOIN {tablePrefix}_grants AS w ON (w.request_id, w.generation, w.operation) =
        (r.request_id, r.generation, r.winning_operation)
      WHERE {keyCondition key "g."} AND g.operation = '{held.operation}'
        AND g.claimant = '{held.claimant}' AND g.assignment = '{held.assignment}'
        AND g.descriptor = X'{descriptor}' AND g.slot_held = 1 AND {exactCharges held.descriptor}
    ), 'none');"
  Sql.parseDispatch answer

public def winnerWhileHeld (executable database : System.FilePath) (key : Key)
    (held : GrantRecovery.Dispatch UInt64 UInt64 String) :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) :=
  winnerWhileHeldUsing (fun sql => query executable database sql) key held

/-- Read the winning realization after success, including after slot release.
The original history and active worker scope must match in the same snapshot.
This dispatch is historical evidence, never permission to launch. -/
public def successfulDispatch (executable database : System.FilePath) (lineage : LedgerLineage)
    (scope : String) (key : Key) : IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) := do
  unless validScope lineage scope do
    throw (IO.userError "expected a scoped named reservation ledger")
  Sql.parseDispatch (← queryPinned lineage executable database s!"
    SELECT COALESCE((
      SELECT {SQLiteHistory.dispatchProjection "g."}
      FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
      WHERE {keyCondition key "r."} AND r.state = 'succeeded'
        AND EXISTS (SELECT 1 FROM hydra_resource_worker_scope
                    WHERE singleton = 1 AND identity = X'{scope}')
    ), 'none');")

/-- Reopen an existing named pool under the lineage observed at startup.
Even the configuration transaction checks this original identity. -/
public def openPinnedStore (executable database : System.FilePath) (pool : String) (limits : Array Limit)
    (lineage : LedgerLineage) : IO ResourceReservation.Store := do
  unless lineage.domain == tablePrefix do throw (IO.userError "expected the named reservation ledger")
  IO.ofExcept (validateLimits pool limits)
  let names := limits.map (·.name)
  let database ← absoluteDatabasePath database
  let execute := queryPinned lineage executable database
  -- The caller observed this identity before opening the store. Verify
  -- the store's own path even when it names an alias of that observation.
  let lineage := atIdentity lineage.domain lineage.identity executable database
  configure execute pool limits
  return ⟨{
      lineage := some lineage
      reserve := reserveRecoverableUsing execute tablePrefix
      grant := grant execute (Std.HashSet.ofList names.toList)
      lookupGrantReceipt := ReservedSQLite.lookupGrantReceipt execute tablePrefix
      dispatch := fun key => dispatchRecoverableUsing execute tablePrefix key " AND g.slot_held = 1"
      discover := ReservedSQLite.discover execute tablePrefix
      authority := ReservedSQLite.authority execute tablePrefix
      resolve := resolveRecoverableUsing execute tablePrefix
      read := readFromUsing execute s!"{tablePrefix}_requests"
      release := ReservedSQLite.release execute tablePrefix
      held := ReservedSQLite.held execute tablePrefix
    }, capacity execute, winnerWhileHeldUsing execute⟩

/-- Open the local writer for one immutable configuration of named limits. -/
public def openStore (executable database : System.FilePath) (pool : String) (limits : Array Limit) :
    IO ResourceReservation.Store := do
  IO.ofExcept (validateLimits pool limits)
  let database ← initializeStore executable database schema
  openPinnedStore executable database pool limits (← pin executable database tablePrefix)

/-- The original call and assignment in a committed grant inventory.
This observation does not authorize a fresh start. -/
public structure RecordedGrant where
  /-- The exact request, operation and inputs of the original comparison. -/
  call : Hydra.GrantProposal.Call UInt64 UInt64 String
  /-- The assignment recorded at the comparison. -/
  assignment : Authorized.Assignment

/-- In the held inventory this observation was restricted to charged grants. -/
public abbrev HeldGrant := RecordedGrant

/-- Position in the held inventory, including the operation. Reuse the
opaque value within one authority and request range. -/
public def RecordedGrant.anchor (grant : RecordedGrant) : String :=
  s!"{grant.call.key.request}:{grant.call.key.generation}:{grant.call.operation}"

private def tuple (key : Key) (operation : UInt64) : String :=
  s!"({(toString key.request).length}, '{key.request}', '{key.generation}', '{operation}')"

private def decodeAnchor (anchor : String) : IO (Key × UInt64) := do
  let [request, generation, operation] := anchor.splitOn ":"
    | throw (IO.userError "malformed named reservation inventory anchor")
  let key : Key := ⟨← Sql.decodeUInt64 request, ← Sql.decodeUInt64 generation⟩
  let operation ← Sql.decodeUInt64 operation
  return (key, operation)

public def afterCondition (after : Option String) : IO String := do
  let some anchor := after | return ""
  let (key, operation) ← decodeAnchor anchor
  return s!"AND (length(request_id), request_id, generation, operation) > {tuple key operation}"

public def decodeRecordedGrant (line : String) : IO RecordedGrant := do
  let invalid := "unexpected named reservation inventory row"
  let #[request, generation, operation, claimant, expected, descriptor, assignment] ←
    Hydra.Sql.decodeJsonArr invalid line | throw (IO.userError invalid)
  let key : Key := ⟨← Hydra.Sql.decodeJsonUInt64 request, ← Hydra.Sql.decodeJsonUInt64 generation⟩
  let expected ← (← IO.ofExcept (fromJson? (α := Option String) expected)).mapM
    (Hydra.Sql.parseNatIO invalid)
  let descriptor ← Hydra.Sql.decodeTextBlobIO invalid (← IO.ofExcept (fromJson? descriptor))
  let assignment ← Hydra.Sql.parseNatIO invalid (← IO.ofExcept (fromJson? assignment))
  return ⟨⟨key, ← Hydra.Sql.decodeJsonUInt64 operation,
    ⟨← Hydra.Sql.decodeJsonUInt64 claimant, expected, descriptor⟩⟩, assignment⟩

/-- Recover a successful grant in one pinned history, including after
physical settlement. The caller still has to check the terminal assignment
and managed execution before using this as a result attribution. -/
public def recordedGrant (executable database : System.FilePath) (key : Key)
    (operation : UInt64) (lineage : LedgerLineage) : IO RecordedGrant := do
  unless lineage.domain == tablePrefix do throw (IO.userError "expected the named reservation ledger")
  let row ← queryPinned lineage executable database s!"
    SELECT json_array(request_id, generation, operation, claimant, expected, lower(hex(descriptor)), assignment)
    FROM {tablePrefix}_grants WHERE {keyCondition key} AND operation = '{operation}' AND assignment IS NOT NULL;"
  if row.isEmpty then throw (IO.userError "missing recorded named grant")
  decodeRecordedGrant row

private def inventoryQuery (executable database : System.FilePath) (lineage : Option LedgerLineage) :
    String → IO String :=
  match lineage with
  | some pin => queryPinned pin executable database
  | none => fun sql => query executable database sql

private def checkLimit (limit : Nat) : IO Unit := do
  unless 0 < limit && limit ≤ 1024 do
    throw (IO.userError "named reservation inventory limit must be in 1 through 1024")

/-- Read one ordered, bounded page of still-charged allocations in the
supplied request range. Include superseded and logically terminal holds.
The cursor orders request identities numerically, then generation and
operation text. A consumer rechecks each exact grant before acting. -/
public def heldPage (executable database : System.FilePath) (maximumRequest : UInt64)
    (after : Option String) (limit : Nat) (minimumRequest : UInt64 := 0)
    (lineage : Option LedgerLineage := none) : IO (Array HeldGrant) := do
  checkLimit limit
  let after ← afterCondition after
  let minimum := toString minimumRequest
  let maximum := toString maximumRequest
  let rows ← inventoryQuery executable database lineage s!"
    SELECT json_array(request_id, generation, operation, claimant, expected, lower(hex(descriptor)), assignment)
    FROM {tablePrefix}_grants WHERE slot_held = 1
      AND (length(request_id), request_id) <= ({maximum.length}, '{maximum}')
      AND (length(request_id), request_id) >= ({minimum.length}, '{minimum}') {after}
    ORDER BY length(request_id), request_id, generation, operation LIMIT {limit};"
  Hydra.Sql.parseLines rows decodeRecordedGrant

private structure Round where
  after : String
  through : UInt64
  deriving Lean.FromJson, Lean.ToJson

-- The upper bound is numeric even above SQLite's signed integer range.
-- Two seeks avoid scanning a long suffix of the other role's grants.
public def lastRequest (execute : String → IO String) (condition : String)
    (maximumRequest : UInt64) : IO (Option UInt64) := do
  let maximum := toString maximumRequest
  let row ← execute s!"SELECT COALESCE(
      (SELECT request_id FROM {tablePrefix}_grants WHERE {condition}
       AND length(request_id) = {maximum.length} AND request_id <= '{maximum}' ORDER BY request_id DESC LIMIT 1),
      (SELECT request_id FROM {tablePrefix}_grants WHERE {condition}
       AND length(request_id) < {maximum.length} ORDER BY length(request_id) DESC, request_id DESC LIMIT 1));"
  if row.isEmpty then return none
  return some (← Sql.decodeUInt64 row)

-- Held and unfinished report scans have different membership predicates.
-- Both save the last tuple and fixed request bound in one cursor revision.
public def grantRound (minimum maximum : UInt64) (after : Option String)
    (latest : IO (Option UInt64)) (page : UInt64 → Option String → IO (Array RecordedGrant)) :
    IO (Array RecordedGrant × Option String) := do
  let read := fun through anchor => do
    let rows ← page through anchor
    return (rows, rows.back?.map fun last => (Lean.toJson (⟨last.anchor, through⟩ : Round)).compress)
  if let some encoded := after then
    let round : Round ← IO.ofExcept (Json.parse encoded >>= fromJson?)
    let (key, _) ← decodeAnchor round.after
    unless minimum ≤ key.request && key.request ≤ round.through && round.through ≤ maximum do
      throw (IO.userError "grant scan marker outside its request range")
    let page ← read round.through (some round.after)
    unless page.1.isEmpty do return page
  let some through ← latest | return (#[], none)
  if through < minimum then return (#[], none)
  read through none

/-- Visit charged grants through the highest held request seen at the start
of a round. Wrap on an empty suffix even if the previous boundary disappeared.
Later lower keys can join the remaining suffix. Only after visiting a nonempty
page may the caller advance the same cursor with the returned marker. -/
public def heldRound (executable database : System.FilePath) (maximumRequest : UInt64)
    (after : Option String) (limit : Nat) (minimumRequest : UInt64 := 0)
    (lineage : Option LedgerLineage := none) : IO (Array HeldGrant × Option String) := do
  checkLimit limit
  unless minimumRequest ≤ maximumRequest do throw (IO.userError "invalid held grant request range")
  if lineage.any (·.domain != tablePrefix) then throw (IO.userError "expected the named reservation ledger")
  grantRound minimumRequest maximumRequest after
    (lastRequest (inventoryQuery executable database lineage) "slot_held = 1" maximumRequest)
    (fun through anchor => heldPage executable database through anchor limit minimumRequest lineage)

/-- Transfer a single charged assignment to its conditional successor in
one pinned transaction. The caller authenticates retirement of the entire
old occurrence and authorizes the exact new work. Neither the claimant nor
the demand may change. Under the existing resource invariant, copying the
verified charges preserves every pool total even at a saturated limit.

A competing comparison or settlement may win first. A missed comparison
leaves no new receipt. Recover an ambiguous reply by reading the original
operation and exact request on the same history. The adapter supplies
a trusted SQL condition evaluated under the pinned writer lock. -/
public def turnoverWhen (sqlite ledger : System.FilePath) (lineage : LedgerLineage)
    (old : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment)
    (next : Hydra.GrantProposal.Call UInt64 UInt64 String) (condition : String) : IO Bool := do
  unless lineage.domain == tablePrefix && old.key == next.key && old.operation != next.operation &&
      old.request.claimant == next.request.claimant && next.request.expected == some assignment do
    return false
  let before ← IO.ofExcept (ResourceReservation.Binding.decode old.request.descriptor)
  let after ← IO.ofExcept (ResourceReservation.Binding.decode next.request.descriptor)
  unless before.demand = after.demand do return false
  let receipt := fun (call : Hydra.GrantProposal.Call UInt64 UInt64 String) => do
    let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
    return ReservedSQLite.grantReceiptQuery tablePrefix call.key call.operation call.request descriptor
  let prior ← receipt old
  let successor ← receipt next
  let bytes ← Sql.encodeDispatchDescriptor next.request.descriptor
  let eligible := "EXISTS (SELECT 1 FROM turnover_source)"
  let current := s!"FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
    WHERE {keyCondition old.key "r."} AND r.state = 'pending' AND g.slot_held = 1"
  let original := s!"{keyCondition old.key} AND operation = '{old.operation}'"
  let result ← queryPinnedWrite lineage sqlite ledger #[
    s!"CREATE TEMP TABLE turnover_source AS SELECT 1 {current} AND g.operation = '{old.operation}'
         AND ({prior}) = '{assignment}' AND {exactCharges old.request.descriptor}
         AND {ReservedSQLite.unrecordedGrant tablePrefix next.key next.operation} AND ({condition});",
    s!"UPDATE {tablePrefix}_grants SET slot_held = 0 WHERE {original} AND {eligible};",
    s!"INSERT INTO {tablePrefix}_grants (request_id, generation, operation, claimant, expected, descriptor, assignment, slot_held)
       SELECT '{old.key.request}', '{old.key.generation}', '{next.operation}', '{next.request.claimant}', '{assignment}', X'{bytes}', '{assignment.succ}', 1 WHERE {eligible};",
    s!"INSERT INTO {tablePrefix}_charges (request_id, generation, operation, resource, units)
       SELECT request_id, generation, '{next.operation}', resource, units FROM {tablePrefix}_charges WHERE {original} AND {eligible};",
    -- A suppressed release, insertion, winner change or charge must abort
    -- the whole transaction. A losing comparison did not enter this path.
    "CREATE TEMP TABLE turnover_check (ok INTEGER NOT NULL CHECK (ok = 1));",
    s!"INSERT OR ROLLBACK INTO turnover_check VALUES (CASE WHEN NOT ({eligible}) OR (({prior}) = '{assignment}' AND EXISTS (SELECT 1 FROM {tablePrefix}_grants WHERE {original} AND slot_held = 0)
         AND ({successor}) = '{assignment.succ}' AND EXISTS (SELECT 1 {current} AND g.operation = '{next.operation}' AND {exactCharges next.request.descriptor})) THEN 1 ELSE 0 END);",
    s!"SELECT {eligible};"]
  Sql.parseBoolIO "1" "0" "unexpected named assignment turnover result" result

/-- Turn over the same demand without additional adapter conditions.
The caller must separately authorize exclusive successor identities. -/
public def turnover (sqlite ledger : System.FilePath) (lineage : LedgerLineage)
    (old : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment)
    (next : Hydra.GrantProposal.Call UInt64 UInt64 String) : IO Bool :=
  turnoverWhen sqlite ledger lineage old assignment next "1"

end Hydra.Completion.ResourceReservedSQLite
