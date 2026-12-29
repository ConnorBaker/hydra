module

public import HydraCompletionApi.Store
public import HydraCompletionApi.Reserved
public import HydraSqlSQLite.Client
import HydraSqlSQLite.Lineage
import HydraCompletionSql.Codec

/-! Shared request history operations for SQLite completion adapters. The
adapters supply their fixed table namespace. -/

namespace Hydra.Completion.SQLiteHistory

open Hydra.Sql.SQLite.Lineage (guarded validPrefix)

-- Preserve the historical names for existing completion clients.
export Hydra.Sql.SQLite (query absoluteDatabasePath initializeStore)
open Hydra.Sql.SQLite (queryLinesPooled)

public def keyCondition (key : Key) (qualifier := "") : String :=
  s!"{qualifier}request_id = '{key.request}' AND {qualifier}generation = '{key.generation}'"

/-- Project `operation:claimant:assignment:hex(descriptor)` from a grant row. -/
public def dispatchProjection (qualifier := "") : String :=
  s!"{qualifier}operation || ':' || {qualifier}claimant || ':' || {qualifier}assignment || ':' || lower(hex({qualifier}descriptor))"

/-- Execute statements inside an immediate SQLite transaction. -/
public def tx (execute : String → IO String) (body : String) : IO String :=
  execute s!"BEGIN IMMEDIATE;\n{body}\nCOMMIT;"

/-- Bind a retained identity to a database path without provisioning it.
Verification and guarded queries both require the matching lineage row. -/
public def atIdentity (domain identity : String) (executable database : System.FilePath) :
    LedgerLineage :=
  ⟨domain, identity, discard (guarded domain identity executable database "SELECT 1;")⟩

private def pinUsing (execute : System.FilePath → System.FilePath → String → IO String)
    (executable database : System.FilePath) (tablePrefix : String) : IO LedgerLineage := do
  unless validPrefix tablePrefix do throw (IO.userError "invalid SQLite ledger namespace")
  let database ← absoluteDatabasePath database
  let identity ← execute executable database s!"
    PRAGMA temp_store = MEMORY;
    BEGIN IMMEDIATE;
    CREATE TEMP TABLE provision AS SELECT NOT EXISTS (
      SELECT 1 FROM sqlite_schema WHERE name = '{tablePrefix}_lineage') AS fresh;
    CREATE TABLE IF NOT EXISTS {tablePrefix}_lineage (
      singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
      identity BLOB NOT NULL CHECK (length(identity) = 32)) STRICT;
    INSERT INTO {tablePrefix}_lineage SELECT 1, randomblob(32) FROM provision WHERE fresh;
    SELECT lower(hex(identity)) FROM {tablePrefix}_lineage WHERE singleton = 1;
    COMMIT;"
  unless identity.utf8ByteSize == 64 && (Sql.decodeBlob identity).isSome do
    throw (IO.userError "missing or invalid SQLite ledger identity")
  return atIdentity tablePrefix identity executable database

/-- Bind to one reservation history. Provision a fresh identity only when
the lineage table is first introduced. An existing but empty table indicates
lost identity and must not silently acquire a replacement. Writable copies of
a single history still require deployment fencing. -/
public def pin (executable database : System.FilePath) (tablePrefix : String) : IO LedgerLineage :=
  pinUsing (fun exe path sql => query exe path sql) executable database tablePrefix

/-- Provision with a post-commit marker, including when first enrolling
an existing completion history. -/
public def pinLines (executable database : System.FilePath) (tablePrefix : String) : IO LedgerLineage :=
  pinUsing (fun exe path sql => queryLinesPooled exe path sql) executable database tablePrefix

/-- Require the saved identity inside the transaction and a completion
marker after the commit. Statements terminate on separate lines. -/
public def queryPinnedLines (lineage : LedgerLineage) (executable database : System.FilePath)
    (sql : String) : IO String :=
  Hydra.Sql.SQLite.Lineage.guardedLines lineage.domain lineage.identity executable database sql

/-- Execute a single statement or a single explicit transaction beginning
with BEGIN or BEGIN IMMEDIATE against the pinned SQLite history. The identity
comparison is part of the same transaction as the observation or effect. -/
public def queryPinned (lineage : LedgerLineage) (executable database : System.FilePath)
    (sql : String) : IO String :=
  guarded lineage.domain lineage.identity executable database sql

/-- Execute complete statements in one pinned immediate transaction.
Each statement must end in a semicolon. The runner supplies the commit. -/
public def queryPinnedWrite (lineage : LedgerLineage) (executable database : System.FilePath)
    (statements : Array String) : IO String :=
  Hydra.Sql.SQLite.Lineage.guardedWrite lineage.domain lineage.identity executable database statements

/-- Pin an optional observation to a lineage and a further adapter predicate
under the same transaction lock. The busy timeout applies to each SQLite
lock wait. Zero disables busy retries. -/
public def queryPinnedWhen (lineage : LedgerLineage) (executable database : System.FilePath)
    (busyMs : Nat) (condition sql : String) : IO String :=
  guarded lineage.domain lineage.identity executable database sql busyMs condition

public def readFromUsing (execute : String → IO String) (table : String) (key : Key) :
    IO Observation := do
  let line ← execute s!"
    SELECT COALESCE((SELECT state FROM {table} WHERE {keyCondition key}), 'unknown');"
  Sql.parseObservation line

public def readFrom (executable database : System.FilePath) (table : String) (key : Key) :
    IO Observation :=
  readFromUsing (fun sql => query executable database sql) table key

public def recoverableSchema (tablePrefix : String) (grantColumns := "") (requestColumns := "") : String := s!"
BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS {tablePrefix}_requests (
  request_id TEXT NOT NULL, generation TEXT NOT NULL,
  state TEXT NOT NULL CHECK (state IN ('unknown', 'pending', 'succeeded', 'failed', 'cancelled')),
  winning_operation TEXT,
  {requestColumns}CHECK (state IN ('unknown', 'pending') OR winning_operation IS NOT NULL),
  CHECK (state <> 'unknown' OR winning_operation IS NULL),
  PRIMARY KEY (request_id, generation)) STRICT;
CREATE TABLE IF NOT EXISTS {tablePrefix}_grants (
  request_id TEXT NOT NULL, generation TEXT NOT NULL, operation TEXT NOT NULL,
  claimant TEXT NOT NULL, expected TEXT,
  descriptor BLOB NOT NULL CHECK (length(descriptor) <= 16384), assignment TEXT,
  {grantColumns}PRIMARY KEY (request_id, generation, operation),
  UNIQUE (request_id, generation, assignment),
  FOREIGN KEY (request_id, generation) REFERENCES {tablePrefix}_requests (request_id, generation)) STRICT;
CREATE TRIGGER IF NOT EXISTS {tablePrefix}_advance
AFTER INSERT ON {tablePrefix}_grants WHEN NEW.assignment IS NOT NULL
BEGIN
  UPDATE {tablePrefix}_requests SET winning_operation = NEW.operation
  WHERE request_id = NEW.request_id AND generation = NEW.generation;
END;
COMMIT;"

public def winningGrantJoin (tablePrefix : String) : String := s!"
    LEFT JOIN {tablePrefix}_grants AS g
      ON (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)"

public def reserveRecoverableUsing (execute : String → IO String)
    (tablePrefix : String) (key : Key) : IO Unit := do
  discard <| execute s!"
    INSERT INTO {tablePrefix}_requests (request_id, generation, state)
    VALUES ('{key.request}', '{key.generation}', 'pending')
    ON CONFLICT (request_id, generation) DO UPDATE SET state = 'pending'
      WHERE {tablePrefix}_requests.state = 'unknown';"

/-- Check both reservation insertion and the resulting pending state. -/
public def reserveCheckedUsing (execute : String → IO String) (tablePrefix : String)
    (key : Key) : IO Unit :=
  discard <| tx execute s!"
    CREATE TEMP TABLE reservation (ok INTEGER NOT NULL CHECK (ok = 1));
    INSERT INTO reservation SELECT 1 WHERE NOT EXISTS (
      SELECT 1 FROM {tablePrefix}_requests WHERE {keyCondition key} AND state <> 'unknown');
    INSERT INTO {tablePrefix}_requests (request_id, generation, state)
    VALUES ('{key.request}', '{key.generation}', 'pending')
    ON CONFLICT (request_id, generation) DO UPDATE SET state = 'pending' WHERE {tablePrefix}_requests.state = 'unknown';
    {Hydra.Sql.SQLite.tempCheckUpdate "reservation" s!"changes() = 1 AND EXISTS (
      SELECT 1 FROM {tablePrefix}_requests WHERE {keyCondition key} AND state = 'pending' AND winning_operation IS NULL)"}"

public def reserveRecoverable (executable database : System.FilePath)
    (tablePrefix : String) (key : Key) : IO Unit :=
  reserveCheckedUsing (fun sql => queryLinesPooled executable database sql) tablePrefix key

private def grantReceiptQuery (tablePrefix : String) (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) (descriptor : String) : String :=
  s!"SELECT CASE WHEN claimant <> '{request.claimant}' THEN 'claimant-mismatch'
    WHEN expected IS NOT {Sql.assignmentLiteral request.expected} OR descriptor <> X'{descriptor}'
      THEN 'conflict'
    ELSE COALESCE(assignment, 'rejected') END
  FROM {tablePrefix}_grants
  WHERE {keyCondition key} AND operation = '{operation}'"

private def unrecordedGrant (tablePrefix : String) (key : Key) (operation : UInt64) : String :=
  s!"NOT EXISTS (SELECT 1 FROM {tablePrefix}_grants WHERE {keyCondition key} AND operation = '{operation}')"

-- Snapshot the comparison once, before touching the request. A missing
-- request compares as unknown. Neither a replay nor a refused reservation
-- gets a fresh row, so neither can create a placeholder or reacquire a slot.
-- Read back by operation (many rejected comparisons can have NULL assignment).
private def insertGrant (tablePrefix : String) (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) (descriptor : String)
    (reservation : Option String := none) (charges : Option (String × String) := none) : String :=
  let expected := Sql.assignmentLiteral request.expected
  let next := request.expected.elim 0 Nat.succ
  let (slot, held, checked) := if reservation.isSome then
    (", slot_held", ", assigned IS NOT NULL", "AND g.slot_held = (assigned IS NOT NULL)") else ("", "", "")
  let (write, confirmed) := match charges with
    | none => ("", "changes() = 1")
    | some (insert, check) =>
      (Hydra.Sql.SQLite.tempCheckUpdate "fresh_grant" "changes() = 1" ++ "\n" ++ insert, check)
  s!"BEGIN IMMEDIATE;
    CREATE TEMP TABLE fresh_grant (state TEXT, winner TEXT, assigned TEXT, ok INTEGER NOT NULL DEFAULT 1 CHECK (ok = 1));
    INSERT INTO fresh_grant (state, winner, assigned)
    SELECT r.state, r.winning_operation,
      CASE WHEN r.state = 'pending' AND g.assignment IS {expected} THEN '{next}' ELSE NULL END
    FROM (SELECT 1 WHERE CASE WHEN {unrecordedGrant tablePrefix key operation}
        THEN ({reservation.getD "1"}) ELSE 0 END)
    LEFT JOIN {tablePrefix}_requests AS r ON {keyCondition key "r."} {winningGrantJoin tablePrefix};
    INSERT INTO {tablePrefix}_requests (request_id, generation, state)
    SELECT '{key.request}', '{key.generation}', 'unknown' FROM fresh_grant WHERE state IS NULL;
    {Hydra.Sql.SQLite.tempCheckUpdate "fresh_grant" "changes() = (state IS NULL)"}
    INSERT INTO {tablePrefix}_grants (request_id, generation, operation, claimant, expected, descriptor, assignment{slot})
    SELECT '{key.request}', '{key.generation}', '{operation}', '{request.claimant}', {expected}, X'{descriptor}', assigned{held} FROM fresh_grant;
    {write}
    UPDATE OR ROLLBACK fresh_grant SET ok = coalesce((
      SELECT r.state = coalesce(fresh_grant.state, 'unknown')
        AND r.winning_operation IS CASE WHEN assigned IS NULL THEN winner ELSE '{operation}' END
        AND g.claimant = '{request.claimant}' AND g.assignment IS assigned
        AND g.expected IS {expected} AND g.descriptor = X'{descriptor}' {checked} AND ({confirmed})
      FROM {tablePrefix}_requests r JOIN {tablePrefix}_grants g USING (request_id, generation)
      WHERE {keyCondition key "r."} AND g.operation = '{operation}'), 0);"

/-- Reservation and receipt readback on the same SQLite connection. -/
public def grantBatch (tablePrefix : String) (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) (descriptor : String) : String :=
  s!"{insertGrant tablePrefix key operation request descriptor}
    {grantReceiptQuery tablePrefix key operation request descriptor};
    COMMIT;"

/-- Share the exact comparison and receipt transaction for unreserved
SQLite histories. The prefix names the adapter's fixed table namespace. -/
public def grantRecoverableUsing (execute : String → IO String) (tablePrefix : String)
    (key : Key) (operation : UInt64) (request : GrantRecovery.Request UInt64 String) :
    IO GrantRecovery.Result := do
  let descriptor ← Sql.encodeDispatchDescriptor request.descriptor
  let command := grantBatch tablePrefix key operation request descriptor
  Sql.parseGrantResult (← execute command)

public def grantRecoverable (executable database : System.FilePath) (tablePrefix : String)
    (key : Key) (operation : UInt64) (request : GrantRecovery.Request UInt64 String) :
    IO GrantRecovery.Result :=
  grantRecoverableUsing (fun sql => queryLinesPooled executable database sql) tablePrefix key operation request

/-- Record a first grant and hand off the attempt only on the fresh insertion
that won it. A lost reply can leave a durable grant, whose observation alone
confers no launch permission. The caller supplies a fixed operation identity. -/
public def grantFresh (executable database : System.FilePath) (tablePrefix : String)
    (key : Key) (operation claimant : UInt64) (description : String) :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) := do
  let descriptor ← Sql.encodeDispatchDescriptor description
  let command := s!"{insertGrant tablePrefix key operation ⟨claimant, none, description⟩ descriptor}
    SELECT COALESCE((SELECT {dispatchProjection} FROM {tablePrefix}_grants
      WHERE EXISTS (SELECT 1 FROM fresh_grant) AND {keyCondition key} AND operation = '{operation}'), 'none'); COMMIT;"
  Sql.parseDispatch (← queryLinesPooled executable database command)

public def dispatchRecoverableUsing (execute : String → IO String)
    (tablePrefix : String) (key : Key) (filter := "") :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) := do
  Sql.parseDispatch (← execute s!"SELECT COALESCE((SELECT {dispatchProjection "g."}
      FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
      WHERE {keyCondition key "r."} AND r.state = 'pending'{filter}), 'none');")

public def dispatchRecoverable (executable database : System.FilePath)
    (tablePrefix : String) (key : Key) (filter := "") :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) :=
  dispatchRecoverableUsing (fun sql => query executable database sql) tablePrefix key filter

/-- Maximum byte length of a success reference in SQLite histories. -/
public def referenceLimit : Nat := 16384

private def referenceLiteral : Evidenced.Decision ByteArray → IO String
  | .succeeded reference => do
    discard <| Sql.encodeBoundedBlob referenceLimit
      s!"SQLite success reference exceeds {referenceLimit} bytes" reference
    return Hydra.Sql.SQLite.sqlBlob reference
  | .failed | .cancelled => pure "NULL"

private def resolutionBatch (tablePrefix : String) (key : Key) (claimant : UInt64)
    (assignment : Authorized.Assignment) (status : Outcome) (reference : Option String)
    (eligible : String) : String :=
  let outcome := Sql.outcomeName status
  let write := reference.elim "" fun ref => s!", success_reference = {ref}"
  let matchesDecision := s!"r.state = '{outcome}'" ++
    reference.elim "" fun ref => s!" AND r.success_reference IS {ref}"
  let winner := s!"FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
      WHERE {keyCondition key "r."} AND g.claimant = '{claimant}' AND g.assignment = '{assignment}'
        AND ({eligible})"
  s!"BEGIN IMMEDIATE;
    CREATE TEMP TABLE hydra_resolution (operation TEXT NOT NULL, applied INTEGER NOT NULL DEFAULT 1 CHECK (applied = 1));
    INSERT INTO hydra_resolution (operation) SELECT r.winning_operation {winner} AND r.state = 'pending';
    UPDATE {tablePrefix}_requests AS r SET state = '{outcome}'{write}
    WHERE {keyCondition key "r."} AND r.state = 'pending' AND r.winning_operation = (SELECT operation FROM hydra_resolution);
    UPDATE OR ROLLBACK hydra_resolution SET applied = (changes() = 1 AND EXISTS (
      SELECT 1 {winner} AND r.winning_operation = hydra_resolution.operation AND {matchesDecision}));
    SELECT CASE WHEN EXISTS (SELECT 1 FROM hydra_resolution) THEN 'committed' ELSE COALESCE((
      SELECT CASE WHEN r.state = 'unknown' THEN 'unknown'
        WHEN g.claimant IS NOT '{claimant}' OR g.assignment IS NOT '{assignment}' THEN 'stale'
        WHEN {matchesDecision} THEN 'already-committed' ELSE 'conflict' END
      FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix} WHERE {keyCondition key "r."}
    ), 'unknown') END; COMMIT;"

/-- Resolve under a single writer lock in the adapter's fixed tables.
Save the eligible operation before updating so a suppressed write cannot
look like a rejected guard. The temporary CHECK rolls back the transaction
if the write count or readback disagrees. Each batch uses a fresh connection.
For an evidenced success the adapter may require an extra predicate on the
request alias r and encoded reference, both before and after the write. -/
public def resolveUsing (execute : String → IO String) (tablePrefix : String) (key : Key)
    (claimant : UInt64) (assignment : Authorized.Assignment)
    (decision : Outcome ⊕ Evidenced.Decision ByteArray)
    (successGuard : String → String := fun _ => "1") : IO Authorized.ResolveResult := do
  let (status, reference, eligible) ← match decision with
    | .inl outcome => pure (outcome, none, "1")
    | .inr value => do
      let literal ← referenceLiteral value
      let guard := match value with
        | .succeeded _ => successGuard literal
        | .failed | .cancelled => "1"
      pure (value.status, some literal, guard)
  let command := resolutionBatch tablePrefix key claimant assignment status reference eligible
  Sql.parseAuthorizedResolveResult (← execute command)

public def resolveRecoverableUsing (execute : String → IO String)
    (tablePrefix : String) (key : Key)
    (claimant : UInt64) (assignment : Authorized.Assignment) (outcome : Outcome) :
    IO Authorized.ResolveResult :=
  resolveUsing execute tablePrefix key claimant assignment (.inl outcome)

public def resolveRecoverable (executable database : System.FilePath)
    (tablePrefix : String) (key : Key)
    (claimant : UInt64) (assignment : Authorized.Assignment) (outcome : Outcome) :
    IO Authorized.ResolveResult :=
  resolveRecoverableUsing (fun sql => queryLinesPooled executable database sql) tablePrefix key claimant assignment outcome

end Hydra.Completion.SQLiteHistory
