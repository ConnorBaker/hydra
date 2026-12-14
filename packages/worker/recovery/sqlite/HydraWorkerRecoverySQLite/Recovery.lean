module

public import HydraWorkerRecovery.Recovery.Core
import all HydraWorkerRecovery.Recovery.Core
import all HydraWorkerRecoverySQLite.Recovery.WarmSQLite
import HydraCompletion.ResourceReservedSQLite
import HydraCompletionSql.SQLiteHistory
import HydraCompletionSql.Codec

/-! SQLite launch permissions and durable retirement evidence. -/

namespace Hydra.Agent.Recovery

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open SQLiteHistory

private structure Tables where
  pool : String
  worker : String
  directScope : Option ByteArray
  warmClaimant : Option UInt64

private def statusTables : Tables := ⟨"hydra_reserved", "hydra_worker", none, none⟩
private def evidenceTables : Tables := ⟨"hydra_reserved_evidenced", "hydra_evidenced_worker", none, none⟩
private def namedTables : Tables := ⟨"hydra_resource_reserved", "hydra_resource_worker", none, none⟩

-- Reopening the launch journal installs the guard for existing managed
-- claims as well as new ones. A shared pool also serves direct and unused
-- grants, for which there is no managed execution to drain.
private def schema (tables : Tables) : String := s!"
  BEGIN IMMEDIATE;
  {if tables.pool == namedTables.pool then WarmSQLite.schema else ""}
  CREATE TABLE IF NOT EXISTS {tables.worker}_launch_authority (
    enabled INTEGER PRIMARY KEY CHECK (enabled = 1)
  ) STRICT;
  CREATE TABLE IF NOT EXISTS {tables.worker}_launches (
    request_id TEXT NOT NULL,
    generation TEXT NOT NULL,
    assignment TEXT NOT NULL,
    state TEXT NOT NULL CHECK (state IN ('claimed', 'retired-unused', 'retired-claimed')),
    PRIMARY KEY (request_id, generation, assignment),
    FOREIGN KEY (request_id, generation, assignment)
      REFERENCES {tables.pool}_grants (request_id, generation, assignment)
  ) STRICT;
  CREATE TABLE IF NOT EXISTS {tables.worker}_executions (
    request_id TEXT NOT NULL,
    generation TEXT NOT NULL,
    assignment TEXT NOT NULL,
    boundary BLOB NOT NULL CHECK (length(boundary) BETWEEN 1 AND 4096),
    occurrence BLOB NOT NULL CHECK (length(occurrence) BETWEEN 1 AND 4096),
    quiet_evidence BLOB CHECK (length(quiet_evidence) BETWEEN 1 AND 4096),
    PRIMARY KEY (request_id, generation, assignment),
    UNIQUE (boundary, occurrence),
    FOREIGN KEY (request_id, generation, assignment)
      REFERENCES {tables.worker}_launches (request_id, generation, assignment)
  ) STRICT;
  CREATE TRIGGER IF NOT EXISTS {tables.worker}_require_managed_settlement
  BEFORE UPDATE OF slot_held ON {tables.pool}_grants
  WHEN OLD.slot_held = 1 AND NEW.slot_held = 0 AND EXISTS (
    SELECT 1 FROM {tables.worker}_executions AS e
    LEFT JOIN {tables.worker}_launches AS l USING (request_id, generation, assignment)
    WHERE (e.request_id, e.generation, e.assignment) = (OLD.request_id, OLD.generation, OLD.assignment)
      AND (l.state IS NOT 'retired-claimed' OR e.quiet_evidence IS NULL)
  )
  BEGIN
    SELECT RAISE(ABORT, 'managed slot settlement requires retirement and quiescence evidence');
  END;
  INSERT INTO {tables.worker}_launch_authority (enabled)
  SELECT 1 WHERE NOT EXISTS (SELECT 1 FROM {tables.pool}_grants WHERE slot_held = 1)
  ON CONFLICT DO NOTHING;
  SELECT COALESCE((SELECT 'ready' FROM {tables.worker}_launch_authority), 'pool-busy');
  COMMIT;"

private def exactGrant (tables : Tables) (key : Key) (dispatch : Dispatch UInt64 UInt64 String)
    (descriptor : String) : String :=
  let exact := s!"{keyCondition key "g."} AND g.assignment = '{dispatch.assignment}'
     AND g.operation = '{dispatch.operation}'
     AND g.claimant = '{dispatch.claimant}' AND g.descriptor = X'{descriptor}'"

  -- Check the mode under the same lock as claim or retirement. A
  -- managed claim and its occurrence are inserted in one transaction.
  match tables.directScope with
  | none => exact
  | some scope => s!"{exact}
    AND EXISTS (SELECT 1 FROM {tables.worker}_scope
      WHERE singleton = 1 AND identity = X'{Sql.encodeBlob scope}')
    AND NOT EXISTS (SELECT 1 FROM {tables.worker}_executions AS e
      WHERE (e.request_id, e.generation, e.assignment) = (g.request_id, g.generation, g.assignment))"

-- Used by the optional observation store in this package. Keep the table
-- selection and the managed-execution exclusion with the launch journal.
def directObservationGrant (scope : ByteArray) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) : IO String := do
  let tables := { namedTables with directScope := some scope }
  return exactGrant tables key dispatch (← Sql.encodeDispatchDescriptor dispatch.descriptor)

private def permission (tables : Tables) (exact : String) : String :=
  s!"SELECT COALESCE((
    SELECT COALESCE(l.state, 'unrecorded') FROM {tables.pool}_grants AS g
    LEFT JOIN {tables.worker}_launches AS l USING (request_id, generation, assignment)
    WHERE {exact}
  ), 'unknown')"

private def readSQLite (tables : Tables) (lineage : LedgerLineage) (executable database : System.FilePath) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) : IO Permission := do
  let exact := exactGrant tables key dispatch (← Sql.encodeDispatchDescriptor dispatch.descriptor)
  match ← queryPinned lineage executable database (permission tables exact ++ ";") with
  | "unknown" => return .unknown
  | "unrecorded" => return .unrecorded
  | "claimed" => return .claimed
  | "retired-unused" => return .retiredUnused
  | "retired-claimed" => return .retiredClaimed
  | _ => throw (IO.userError "unexpected worker launch permission from SQLite")

private def encodeIdentityPart (part : String) : IO String := do
  let bytes := part.toUTF8
  unless !bytes.isEmpty && bytes.size ≤ 4096 do
    throw (IO.userError "worker execution identity and evidence must contain 1 through 4096 UTF-8 bytes")
  return Sql.encodeBlob bytes

private def decodeIdentityPart (part : String) : Option String :=
  (Sql.decodeBlob part).bind String.fromUTF8?

private def executionCondition (identity : ExecutionIdentity) : IO String := do
  let boundary ← encodeIdentityPart identity.boundary
  let occurrence ← encodeIdentityPart identity.occurrence
  return s!"e.boundary = X'{boundary}' AND e.occurrence = X'{occurrence}'"

private def readManagedSQLite (tables : Tables) (lineage : LedgerLineage) (executable database : System.FilePath) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) : IO (Option ManagedPermission) := do
  let exact := exactGrant tables key dispatch (← Sql.encodeDispatchDescriptor dispatch.descriptor)
  let answer ← queryPinned lineage executable database s!"
    SELECT lower(hex(e.boundary)) || ':' || lower(hex(e.occurrence)) || ':' ||
      COALESCE(lower(hex(e.quiet_evidence)), '')
    FROM {tables.pool}_grants AS g
    JOIN {tables.worker}_executions AS e USING (request_id, generation, assignment)
    WHERE {exact};"
  if answer.isEmpty then return none
  let invalid := IO.userError "unexpected managed worker execution from SQLite"
  let [boundary, occurrence, receipt] := answer.splitOn ":" | throw invalid
  let some boundary := decodeIdentityPart boundary | throw invalid
  let some occurrence := decodeIdentityPart occurrence | throw invalid
  let identity : ExecutionIdentity := ⟨boundary, occurrence⟩
  if receipt.isEmpty then return some ⟨identity, none⟩
  let some receipt := decodeIdentityPart receipt | throw invalid
  return some ⟨identity, some receipt⟩

/-- A detached executor checks the persisted origin in the same snapshot as
the managed claim. Never provision a missing journal while reading a claim. -/
public def readManagedSQLiteAt (domain identity : String) (executable database : System.FilePath)
    (key : Key) (dispatch : Dispatch UInt64 UInt64 String) : IO (Option ManagedPermission) := do
  let some tables := [statusTables, evidenceTables, namedTables].find? (·.pool == domain)
    | throw (IO.userError "unknown SQLite launch authority")
  let lineage := atIdentity domain identity executable database
  readManagedSQLite tables lineage executable database key dispatch

private def claimSQLite (tables : Tables) (lineage : LedgerLineage) (executable database : System.FilePath) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) (identity : Option ExecutionIdentity := none)
    (presented : Option WorkerInstance := none) : IO Claim := do
  let exact := exactGrant tables key dispatch (← Sql.encodeDispatchDescriptor dispatch.descriptor)
  let charged := if tables.pool == namedTables.pool then
    ResourceReservedSQLite.exactCharges dispatch.descriptor else "1"
  let permitted := if tables.pool == namedTables.pool then
    WarmSQLite.permits tables.directScope tables.warmClaimant presented else "1"
  let authorized := s!"{exact} AND {permitted}"
  let bindExecution ← match identity with
    | none => pure ""
    | some identity => do
      let boundary ← encodeIdentityPart identity.boundary
      let occurrence ← encodeIdentityPart identity.occurrence
      pure s!"
        INSERT INTO {tables.worker}_executions (request_id, generation, assignment, boundary, occurrence)
        SELECT g.request_id, g.generation, g.assignment, X'{boundary}', X'{occurrence}'
        FROM {tables.pool}_grants AS g WHERE changes() = 1 AND {exact};"
  let result ← queryPinned lineage executable database s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tables.worker}_launches (request_id, generation, assignment, state)
    SELECT g.request_id, g.generation, g.assignment, 'claimed'
    FROM {tables.pool}_requests AS r JOIN {tables.pool}_grants AS g
      ON (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)
    WHERE r.state = 'pending' AND g.slot_held = 1 AND {authorized} AND {charged}
    ON CONFLICT (request_id, generation, assignment) DO NOTHING;
    SELECT CASE WHEN changes() = 1 THEN 'acquired' ELSE ({permission tables authorized}) END;
    {bindExecution}
    COMMIT;"
  match result with
  | "acquired" => return .acquired
  | "claimed" => return .alreadyClaimed
  | "unknown" | "unrecorded" | "retired-unused" | "retired-claimed" => return .refused
  | _ => throw (IO.userError "unexpected worker launch claim from SQLite")

private def retireSQLite (tables : Tables) (lineage : LedgerLineage) (executable database : System.FilePath)
    (retirementScope : Option String) (key : Key) (dispatch : Dispatch UInt64 UInt64 String) : IO Retirement := do
  let exact := exactGrant tables key dispatch (← Sql.encodeDispatchDescriptor dispatch.descriptor)
  -- The named controller can retire an unused permission locally. Keep the
  -- scope check in that transaction, under the same lock as the lineage.
  let guard ← match retirementScope with
    | none => pure "1"
    | some scope => do
      let some bytes := Sql.decodeBlob scope | throw (IO.userError "invalid named retirement scope")
      unless tables.pool == namedTables.pool && bytes.size == 32 do
        throw (IO.userError "expected a named retirement scope")
      pure s!"EXISTS (SELECT 1 FROM {tables.worker}_scope
        WHERE singleton = 1 AND identity = X'{Sql.encodeBlob bytes}') AND
        {ResourceReservedSQLite.exactCharges dispatch.descriptor}"
  let result ← queryPinned lineage executable database s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tables.worker}_launches (request_id, generation, assignment, state)
    SELECT g.request_id, g.generation, g.assignment, 'retired-unused'
    FROM {tables.pool}_grants AS g WHERE g.slot_held = 1 AND {exact} AND {guard}
    ON CONFLICT (request_id, generation, assignment) DO UPDATE SET state = CASE
      WHEN {tables.worker}_launches.state = 'claimed' THEN 'retired-claimed'
      ELSE {tables.worker}_launches.state END;
    {permission tables exact};
    COMMIT;"
  match result with
  | "retired-unused" => return .unused
  | "claimed" | "retired-claimed" => return .claimed
  | "unknown" | "unrecorded" => return .unavailable
  | _ => throw (IO.userError "unexpected worker launch retirement from SQLite")

private def recordQuietSQLite (tables : Tables) (lineage : LedgerLineage) (executable database : System.FilePath) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) (receipt : Quiescence) : IO Bool := do
  let exact := exactGrant tables key dispatch (← Sql.encodeDispatchDescriptor dispatch.descriptor)
  let evidence ← encodeIdentityPart receipt.evidence
  let matchExecution ← executionCondition receipt.identity
  let result ← queryPinned lineage executable database s!"
    BEGIN IMMEDIATE;
    UPDATE {tables.worker}_executions AS e SET quiet_evidence = X'{evidence}'
    WHERE e.quiet_evidence IS NULL AND {matchExecution} AND EXISTS (
      SELECT 1 FROM {tables.pool}_grants AS g
      JOIN {tables.worker}_launches AS l USING (request_id, generation, assignment)
      WHERE {exact} AND l.state = 'retired-claimed'
        AND (e.request_id, e.generation, e.assignment) = (g.request_id, g.generation, g.assignment)
    );
    SELECT EXISTS (
      SELECT 1 FROM {tables.pool}_grants AS g
      JOIN {tables.worker}_executions AS e USING (request_id, generation, assignment)
      WHERE {exact} AND {matchExecution} AND e.quiet_evidence = X'{evidence}'
    );
    COMMIT;"
  match result with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "unexpected managed worker quiescence result from SQLite")

private def unsettledSQLite (tables : Tables) (lineage : LedgerLineage) (executable database : System.FilePath) (scope : String)
    (scan : ManagedScan) :
    IO (Array (ManagedBinding UInt64 UInt64 String)) := do
  let boundary ← encodeIdentityPart scope
  let after := scan.after.elim "" fun cursor =>
    s!"AND (g.request_id, g.generation, g.assignment) >
      ('{cursor.key.request}', '{cursor.key.generation}', '{cursor.assignment}')"
  let limit := scan.limit.elim "" fun count => s!"LIMIT {count}"
  let answer ← queryPinned lineage executable database s!"
    SELECT g.request_id || ':' || g.generation || '|' ||
      g.operation || ':' || g.claimant || ':' || g.assignment || ':' || lower(hex(g.descriptor)) || '|' ||
      lower(hex(e.occurrence))
    FROM {tables.pool}_grants AS g
    JOIN {tables.worker}_executions AS e USING (request_id, generation, assignment)
    JOIN {tables.worker}_launches AS l USING (request_id, generation, assignment)
    WHERE e.boundary = X'{boundary}' AND g.slot_held = 1
      AND l.state IN ('claimed', 'retired-claimed') {after}
    ORDER BY g.request_id, g.generation, g.assignment {limit};"
  if answer.isEmpty then return #[]
  let invalid := IO.userError "unexpected unsettled managed launch binding from SQLite"
  (answer.splitOn "\n").toArray.mapM fun row => do
    let [key, dispatch, occurrence] := row.splitOn "|" | throw invalid
    let #[key] ← Sql.parseDispatchKeys key | throw invalid
    let some dispatch ← Sql.parseDispatch dispatch | throw invalid
    let some occurrence := decodeIdentityPart occurrence | throw invalid
    return ⟨key, dispatch, occurrence⟩

private def retireUnsettledSQLite (tables : Tables) (lineage : LedgerLineage) (executable database : System.FilePath) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) (identity : ExecutionIdentity) : IO Bool := do
  let exact := exactGrant tables key dispatch (← Sql.encodeDispatchDescriptor dispatch.descriptor)
  let execution ← executionCondition identity
  let result ← queryPinned lineage executable database s!"
    BEGIN IMMEDIATE;
    UPDATE {tables.worker}_launches AS l SET state = 'retired-claimed'
    WHERE l.state = 'claimed' AND EXISTS (
      SELECT 1 FROM {tables.pool}_grants AS g
      JOIN {tables.worker}_executions AS e USING (request_id, generation, assignment)
      JOIN {tables.pool}_requests AS r USING (request_id, generation)
      WHERE {exact} AND {execution} AND g.slot_held = 1
        AND (r.state <> 'pending' OR r.winning_operation IS NOT g.operation)
        AND (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
    );
    SELECT EXISTS (
      SELECT 1 FROM {tables.worker}_launches AS l
      JOIN {tables.pool}_grants AS g USING (request_id, generation, assignment)
      JOIN {tables.worker}_executions AS e USING (request_id, generation, assignment)
      WHERE {exact} AND {execution} AND l.state = 'retired-claimed'
        AND (g.slot_held = 1 OR e.quiet_evidence IS NOT NULL)
    );
    COMMIT;"
  match result with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "unexpected managed worker retirement result from SQLite")

private def bindLedger (tables : Tables) (executable database : System.FilePath)
    (expected : Option LedgerLineage) : IO LedgerLineage := do
  let some lineage := expected | pin executable database tables.pool
  unless lineage.domain == tables.pool do
    throw (IO.userError "unexpected SQLite worker ledger family")
  -- The journal and ledger can have different paths to the same history.
  -- The journal's verifier must check its own path.
  return atIdentity lineage.domain lineage.identity executable database

private def isEnabledAt (tables : Tables) (executable database : System.FilePath)
    (expected : Option LedgerLineage) : IO Bool := do
  let database ← absoluteDatabasePath database
  let lineage ← bindLedger tables executable database expected
  let name := s!"{tables.worker}_launch_authority"
  let table ← queryPinned lineage executable database s!"
    SELECT name FROM sqlite_schema WHERE type = 'table' AND name = '{name}';"
  if table.isEmpty then return false
  match ← queryPinned lineage executable database s!"SELECT enabled FROM {name};" with
  | "" => return false
  | "1" => return true
  | _ => throw (IO.userError "unexpected worker launch authority from SQLite")

private def openAt (tables : Tables) (executable database : System.FilePath)
    (expected : Option LedgerLineage) (retirementScope : Option String := none) :
    IO (Journal UInt64 UInt64 String) := do
  let database ← absoluteDatabasePath database
  let lineage ← bindLedger tables executable database expected
  unless (← queryPinned lineage executable database (schema tables)) == "ready" do
    throw (IO.userError "worker launch tracking requires an empty held inventory at first activation")
  return {
    lineage := some lineage
    read := readSQLite tables lineage executable database
    claim := fun key dispatch => claimSQLite tables lineage executable database key dispatch
    retire := retireSQLite tables lineage executable database retirementScope
    managed := some {
      read := readManagedSQLite tables lineage executable database
      claim := fun key dispatch identity => claimSQLite tables lineage executable database key dispatch (some identity)
      recordQuiet := recordQuietSQLite tables lineage executable database
      unsettled := unsettledSQLite tables lineage executable database
      retireUnsettled := retireUnsettledSQLite tables lineage executable database
    }
  }

/-- Check whether the status-only reserved pool has activated durable launches. -/
public def isEnabledSQLite (executable database : System.FilePath)
    (expected : Option LedgerLineage := none) : IO Bool :=
  isEnabledAt statusTables executable database expected

/-- Check whether the evidence-retaining pool has activated durable launches. -/
public def isEvidenceEnabledSQLite (executable database : System.FilePath)
    (expected : Option LedgerLineage := none) : IO Bool :=
  isEnabledAt evidenceTables executable database expected

/-- Open the launch authority inside the already configured SQLite reserved
pool. First activation requires an empty held inventory. The deployment
closes all untracked launch permissions and accounts for their physical work
before enabling this mode. All launchers use this ledger before starting
work. Restoring the pool preserves committed launch markers together with
grants and holds. -/
public def openSQLite (executable database : System.FilePath)
    (expected : Option LedgerLineage := none) :
    IO (Journal UInt64 UInt64 String) :=
  openAt statusTables executable database expected

/-- Open the launch authority for the evidence-retaining SQLite reserved pool.
Its grants, activation, and execution identities have their own authority in
the database. Use an execution boundary scope provisioned for this pool. -/
public def openEvidenceSQLite (executable database : System.FilePath)
    (expected : Option LedgerLineage := none) :
    IO (Journal UInt64 UInt64 String) :=
  openAt evidenceTables executable database expected

/-- Provision durable launch tracking before the first named queue grant.
A legacy pool still holding untracked grants may continue admission and
drain them. Workers must still successfully open the journal before use. -/
public def prepareNamedSQLite (executable database : System.FilePath) : IO Unit := do
  let database ← absoluteDatabasePath database
  let lineage ← pin executable database namedTables.pool
  match ← queryPinned lineage executable database (schema namedTables) with
  | "ready" | "pool-busy" => pure ()
  | _ => throw (IO.userError "unexpected named launch tracking activation result")

/-- Open the launch journal of an existing named-capacity pool. First
activation requires an empty held inventory. A controller acting locally
for a protected route supplies its original scope for every retirement. -/
public def openNamedSQLite (executable database : System.FilePath)
    (expected : Option LedgerLineage := none) (retirementScope : Option String := none) :
    IO (Journal UInt64 UInt64 String) :=
  openAt namedTables executable database expected retirementScope

/-- Release a superseded or terminal named hold using the retained proof
that its permission was never consumed. The authority must have tracked
all starts since activation. Recheck the tombstone and the entire binding
under the write lock, even on retry. False means an exact repeat. A failed
guard raises an error and leaves every hold untouched. -/
public def settleUnusedNamedSQLite (executable database : System.FilePath)
    (lineage : LedgerLineage) (scope : String) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) : IO Bool := do
  let some bytes := Sql.decodeBlob scope | throw (IO.userError "invalid named worker scope")
  unless lineage.domain == namedTables.pool && bytes.size == 32 do
    throw (IO.userError "expected a scoped named reservation ledger")
  let tables := { namedTables with directScope := some bytes }
  let exact := exactGrant tables key dispatch (← Sql.encodeDispatchDescriptor dispatch.descriptor)
  let guard := s!"EXISTS (SELECT 1 FROM {tables.worker}_launch_authority WHERE enabled = 1)
    AND EXISTS (
      SELECT 1 FROM {tables.pool}_grants AS g
      JOIN {tables.worker}_launches AS l USING (request_id, generation, assignment)
      JOIN {tables.pool}_requests AS r USING (request_id, generation)
      JOIN {tables.pool}_grants AS w ON (w.request_id, w.generation, w.operation) =
        (r.request_id, r.generation, r.winning_operation)
      WHERE {exact} AND {ResourceReservedSQLite.exactCharges dispatch.descriptor}
        AND l.state = 'retired-unused' AND w.assignment IS NOT NULL
        AND (r.state IN ('succeeded', 'failed', 'cancelled')
          OR (r.state = 'pending' AND w.operation <> g.operation)))"
  match ← queryPinnedWhen lineage executable database 5000 guard s!"
    BEGIN IMMEDIATE;
    UPDATE {tables.pool}_grants SET slot_held = 0
    WHERE {keyCondition key} AND assignment = '{dispatch.assignment}' AND slot_held = 1;
    SELECT changes();
    COMMIT;" with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "unexpected unused named settlement result from SQLite")

/-- Expose only direct permissions on the retained route. A managed
occurrence removes its assignment from the direct journal's view.
A warm listener must name its claimant. Only a bound claim presenting the
currently admitted instance can consume its permission. An unenrolled
warm claimant has no admitted instance. -/
public def openDirectNamedSQLite (executable database : System.FilePath)
    (expected : LedgerLineage) (scope : String) (warmClaimant : Option UInt64 := none) : IO DirectJournal := do
  let some bytes := Sql.decodeBlob scope | throw (IO.userError "invalid named worker scope")
  unless bytes.size == 32 do throw (IO.userError "invalid named worker scope")
  let database ← absoluteDatabasePath database
  let tables := { namedTables with directScope := some bytes, warmClaimant }
  let journal ← openAt tables executable database (some expected) (some scope)
  if let some who := warmClaimant then
    WarmSQLite.checkGates (queryPinned expected executable database) scope #[who]
  let claimAt := fun worker key dispatch =>
    claimSQLite tables expected executable database key dispatch none (some worker)
  return directRepresentation.2 (scope, { journal with managed := none }, claimAt)

end Hydra.Agent.Recovery
