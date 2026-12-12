module

public import Hydra.Agent.Recovery.Core
public import Hydra.Completion.Postgres
public import Hydra.Completion.PromotionRoute.Postgres
import all Hydra.Completion.Postgres
import all Hydra.Completion.ReservedPostgres
import Hydra.Completion.Sql

/-!
# PostgreSQL launch permissions

The launch journal and reserved completion store share one PostgreSQL
history. A claim takes the generation lock used by replacement and
resolution and locks the exact slot row shared with settlement. Retirement
and evidence updates serialize on that slot. Ordinary reserved stores
use a separate authority. The caller supplies one fixed or fenced writer.
-/

namespace Hydra.Agent.RecoveryPostgres

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Agent.Recovery
open Lean (FromJson ToJson toJson)

/-- Whether the managed pool uses one fixed writer or an explicitly fenced
routing scope. The scope names one retained routing authority. -/
public inductive AuthorityMode where
  /-- Every client uses one fixed, configured writer. -/
  | fixed
  /-- Every client checks the current writer of this scope in its transaction. -/
  | routed (scope : String)
  /-- Every client reads the named route authority and checks its selected writer. -/
  | externalRoute (scope : String) (identity : PromotionRoute.Postgres.Identity)

/-- One fixed libpq service. The service file supplies the endpoint, database,
role, and transport settings for both the worker and its detached executor. -/
public structure Service where
  /-- Absolute path to the packaged PostgreSQL client. -/
  psql : System.FilePath
  /-- Absolute path to the libpq service file. -/
  serviceFile : System.FilePath
  /-- A simple service name in the specified file. -/
  name : String
  deriving FromJson, ToJson

/-- The libpq service reference supplied by a deployment configuration. -/
public structure Target where
  /-- The name of one fixed writer's configured service. -/
  service : String
  /-- An absolute path accessible to the worker and detached executor. -/
  serviceFile : System.FilePath
  deriving FromJson, ToJson

/-- Bind the deployment's packaged client to this service reference. -/
public def Target.connection (target : Target) (psql : System.FilePath) : Service :=
  ⟨psql, target.serviceFile, target.service⟩

/-- Validate the detached process reference without reading credentials. -/
public def Service.validate (service : Service) : IO Unit := do
  unless service.psql.isAbsolute && service.serviceFile.isAbsolute do
    throw (IO.userError "managed PostgreSQL requires absolute psql and service file paths")
  unless !service.name.isEmpty &&
      service.name.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') do
    throw (IO.userError "managed PostgreSQL requires a simple libpq service name")

/-- Select the explicit libpq service without inheriting ambient connection
settings. The same client serves fixed and guarded transactions. -/
public def Service.client (service : Service) : IO IO.Process.SpawnArgs := do
  service.validate
  return {
    cmd := service.psql.toString
    args := #["--dbname", s!"service={service.name}"]
    env := #[("PGSERVICEFILE", some service.serviceFile.toString), ("PGCONNECT_TIMEOUT", some "5")]
    inheritEnv := false
  }

/-- Supply one fixed-writer transaction runner for trusted adapter SQL. The
process carries only the explicit service configuration. -/
public def Service.transaction (service : Service) : Postgres.Transaction := fun command readOnly => do
  Postgres.transactionOn (← service.client) command readOnly

private def scope : Postgres.RecoverableNamespace := .reservedLaunch
private def table : String := scope.sqlName

private def schema := s!"
CREATE TABLE IF NOT EXISTS {table}.launches (
  request_id numeric(20, 0) NOT NULL,
  generation numeric(20, 0) NOT NULL,
  assignment numeric NOT NULL,
  state text NOT NULL CHECK (state IN ('claimed', 'retired-unused', 'retired-claimed')),
  boundary bytea CHECK (octet_length(boundary) BETWEEN 1 AND 4096),
  occurrence bytea CHECK (octet_length(occurrence) BETWEEN 1 AND 4096),
  quiet_evidence bytea CHECK (octet_length(quiet_evidence) BETWEEN 1 AND 4096),
  PRIMARY KEY (request_id, generation, assignment),
  UNIQUE (boundary, occurrence),
  FOREIGN KEY (request_id, generation, assignment)
    REFERENCES {table}.recoverable_grants (request_id, generation, assignment),
  CHECK ((boundary IS NULL) = (occurrence IS NULL)),
  CHECK ((state = 'retired-unused') = (boundary IS NULL)),
  CHECK (quiet_evidence IS NULL OR (boundary IS NOT NULL AND state = 'retired-claimed'))
);

CREATE OR REPLACE FUNCTION {table}.require_launch_settlement() RETURNS trigger
LANGUAGE plpgsql AS $settlement$
BEGIN
  IF OLD.held AND NOT NEW.held AND NOT EXISTS (
    SELECT 1 FROM {table}.recoverable_grants AS g JOIN {table}.launches AS l
      USING (request_id, generation, assignment)
    WHERE (g.request_id, g.generation, g.operation) = (NEW.request_id, NEW.generation, NEW.operation)
      AND (l.state = 'retired-unused' OR (l.state = 'retired-claimed' AND l.quiet_evidence IS NOT NULL))
  ) THEN
    RAISE EXCEPTION 'slot settlement requires exact launch closure';
  END IF;
  RETURN NEW;
END;
$settlement$;

DO $activate_launches$
BEGIN
  IF NOT EXISTS (
    SELECT 1 FROM pg_catalog.pg_trigger
    WHERE tgname = 'require_launch_settlement' AND tgrelid = '{table}.slot_grants'::regclass
  ) THEN
    CREATE TRIGGER require_launch_settlement BEFORE UPDATE OF held ON {table}.slot_grants
      FOR EACH ROW EXECUTE FUNCTION {table}.require_launch_settlement();
  END IF;
END;
$activate_launches$;

CREATE OR REPLACE FUNCTION {table}.claim_launch(
  wanted_request numeric, wanted_generation numeric, wanted_operation numeric,
  wanted_claimant numeric, wanted_assignment text, wanted_descriptor bytea,
  launch_boundary bytea, launch_occurrence bytea
) RETURNS text LANGUAGE plpgsql VOLATILE AS $claim_launch$
DECLARE
  current_state text;
  current_operation numeric;
  matched_assignment numeric;
  answer text;
BEGIN
  SELECT state, winning_operation INTO current_state, current_operation
  FROM {table}.recoverable_requests
  WHERE (request_id, generation) = (wanted_request, wanted_generation) FOR UPDATE;
  IF NOT FOUND THEN RETURN 'unknown'; END IF;

  SELECT g.assignment INTO matched_assignment
  FROM {table}.recoverable_grants AS g
  WHERE (g.request_id, g.generation, g.operation, g.claimant) =
    (wanted_request, wanted_generation, wanted_operation, wanted_claimant)
    AND g.assignment::text = wanted_assignment AND g.descriptor = wanted_descriptor;
  IF NOT FOUND THEN RETURN 'unknown'; END IF;

  IF current_state = 'pending' AND current_operation = wanted_operation THEN
    PERFORM 1 FROM {table}.slot_grants
    WHERE (request_id, generation, operation) = (wanted_request, wanted_generation, wanted_operation)
      AND held FOR UPDATE;
    IF FOUND THEN
      INSERT INTO {table}.launches (request_id, generation, assignment, state, boundary, occurrence)
      VALUES (wanted_request, wanted_generation, matched_assignment, 'claimed', launch_boundary, launch_occurrence)
      ON CONFLICT (request_id, generation, assignment) DO NOTHING;
      IF FOUND THEN RETURN 'acquired'; END IF;
    END IF;
  END IF;

  SELECT state INTO answer FROM {table}.launches
  WHERE (request_id, generation, assignment) = (wanted_request, wanted_generation, matched_assignment);
  RETURN COALESCE(answer, 'unrecorded');
END;
$claim_launch$;
"

private abbrev Contract := Dispatch UInt64 UInt64 String

private def bytea (hex : String) : String := s!"decode('{hex}', 'hex')"

private def exactGrant (key : Key) (dispatch : Contract) : IO String := do
  let descriptor ← Sql.encodeDispatchDescriptor dispatch.descriptor
  return s!"(g.request_id, g.generation, g.operation, g.claimant) =
    ({key.request}, {key.generation}, {dispatch.operation}, {dispatch.claimant})
    AND g.assignment::text = '{dispatch.assignment}' AND g.descriptor = {bytea descriptor}"

private def lockGeneration (key : Key) : String := s!"
  DO $$ BEGIN PERFORM 1 FROM {table}.recoverable_requests
    WHERE (request_id, generation) = ({key.request}, {key.generation}) FOR UPDATE; END $$;"

private def lockSlot (key : Key) (dispatch : Contract) : String := s!"
  DO $$ BEGIN PERFORM 1 FROM {table}.slot_grants
    WHERE (request_id, generation, operation) = ({key.request}, {key.generation}, {dispatch.operation})
    FOR UPDATE; END $$;"

private def heldSlot : String := ReservedPostgres.heldGrantJoin table

private def invalid : IO.Error :=
  IO.userError "unexpected worker launch observation from PostgreSQL"

private def permission (exact : String) : String := s!"SELECT COALESCE((
    SELECT COALESCE(l.state, 'unrecorded') FROM {table}.recoverable_grants AS g
    LEFT JOIN {table}.launches AS l USING (request_id, generation, assignment)
    WHERE {exact}
  ), 'unknown')"

private def readPermission (execute : Postgres.Transaction) (key : Key) (dispatch : Contract) :
    IO Permission := do
  let exact ← exactGrant key dispatch
  match ← execute (permission exact) true with
  | "unknown" => return .unknown
  | "unrecorded" => return .unrecorded
  | "claimed" => return .claimed
  | "retired-unused" => return .retiredUnused
  | "retired-claimed" => return .retiredClaimed
  | _ => throw invalid

private def encodePart (value : String) : IO String := do
  let bytes := value.toUTF8
  if bytes.isEmpty || bytes.size > 4096 then
    throw (IO.userError "worker identity and evidence must contain 1 through 4096 UTF-8 bytes")
  return bytea (Sql.encodeBlob bytes)

private def decodePart (encoded : String) : IO String := do
  let some value := (Sql.decodeBlob encoded).bind String.fromUTF8? | throw invalid
  return value

private def exactIdentity (identity : ExecutionIdentity) : IO String := do
  let boundary ← encodePart identity.boundary
  let occurrence ← encodePart identity.occurrence
  return s!"l.boundary = {boundary} AND l.occurrence = {occurrence}"

private def claim (execute : Postgres.Transaction) (key : Key) (dispatch : Contract)
    (identity : ExecutionIdentity) : IO Claim := do
  let descriptor ← Sql.encodeDispatchDescriptor dispatch.descriptor
  let boundary ← encodePart identity.boundary
  let occurrence ← encodePart identity.occurrence
  -- Grant allocation and logical resolution acquire the same generation lock.
  let answer ← execute s!"
    SELECT {table}.claim_launch({key.request}, {key.generation}, {dispatch.operation}, {dispatch.claimant},
      '{dispatch.assignment}', {bytea descriptor}, {boundary}, {occurrence});" false
  match answer with
  | "acquired" => return .acquired
  | "claimed" => return .alreadyClaimed
  | "unknown" | "unrecorded" | "retired-unused" | "retired-claimed" => return .refused
  | _ => throw invalid

private def retire (execute : Postgres.Transaction) (key : Key) (dispatch : Contract) :
    IO Retirement := do
  let exact ← exactGrant key dispatch
  let answer ← execute s!"
    {lockSlot key dispatch}
    INSERT INTO {table}.launches AS l (request_id, generation, assignment, state)
    SELECT g.request_id, g.generation, g.assignment, 'retired-unused'
    FROM {table}.recoverable_grants AS g {heldSlot} WHERE {exact}
    ON CONFLICT (request_id, generation, assignment) DO UPDATE SET state = CASE
      WHEN l.state = 'claimed' THEN 'retired-claimed' ELSE l.state END;
    {permission exact};" false
  match answer with
  | "retired-unused" => return .unused
  | "claimed" | "retired-claimed" => return .claimed
  | "unknown" | "unrecorded" => return .unavailable
  | _ => throw invalid

private def readManaged (execute : Postgres.Transaction) (key : Key) (dispatch : Contract)
    (pool := "true") :
    IO (Option ManagedPermission) := do
  let exact ← exactGrant key dispatch
  let answer ← execute s!"
    SELECT concat(encode(l.boundary, 'hex'), ':', encode(l.occurrence, 'hex'), ':',
      encode(l.quiet_evidence, 'hex'))
    FROM {table}.recoverable_grants AS g JOIN {table}.launches AS l
      USING (request_id, generation, assignment)
    WHERE {exact} AND l.boundary IS NOT NULL AND {pool}" true
  if answer.isEmpty then return none
  let [boundary, occurrence, evidence] := answer.splitOn ":" | throw invalid
  let identity : ExecutionIdentity := ⟨← decodePart boundary, ← decodePart occurrence⟩
  let quiet ← if evidence.isEmpty then pure none else some <$> decodePart evidence
  return some ⟨identity, quiet⟩

private def parseBool : String → IO Bool
  | "t" => pure true
  | "f" => pure false
  | _ => throw invalid

private def recordQuiet (execute : Postgres.Transaction) (key : Key) (dispatch : Contract)
    (receipt : Quiescence) : IO Bool := do
  let exact ← exactGrant key dispatch
  let identity ← exactIdentity receipt.identity
  let evidence ← encodePart receipt.evidence
  parseBool (← execute s!"
    {lockSlot key dispatch}
    UPDATE {table}.launches AS l SET quiet_evidence = {evidence}
    FROM {table}.recoverable_grants AS g
    WHERE (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
      AND {exact} AND {identity} AND l.state = 'retired-claimed' AND l.quiet_evidence IS NULL;
    SELECT EXISTS (
      SELECT 1 FROM {table}.recoverable_grants AS g JOIN {table}.launches AS l
        USING (request_id, generation, assignment)
      WHERE {exact} AND {identity} AND l.quiet_evidence = {evidence}
    );" false)

private def unsettled (execute : Postgres.Transaction) (boundary : String) (scan : ManagedScan) :
    IO (Array (ManagedBinding UInt64 UInt64 String)) := do
  let boundary ← encodePart boundary
  let after := scan.after.elim "" fun cursor =>
    s!"AND (g.request_id, g.generation, g.assignment) >
      ({cursor.key.request}, {cursor.key.generation}, {cursor.assignment})"
  let limit := scan.limit.elim "" fun count => s!"LIMIT {count}"
  let answer ← execute s!"
    SELECT concat(g.request_id, ':', g.generation, '|',
      g.operation, ':', g.claimant, ':', g.assignment, ':', encode(g.descriptor, 'hex'), '|',
      encode(l.occurrence, 'hex'))
    FROM {table}.recoverable_grants AS g {heldSlot}
    JOIN {table}.launches AS l ON (l.request_id, l.generation, l.assignment) =
      (g.request_id, g.generation, g.assignment)
    WHERE l.boundary = {boundary} {after}
    ORDER BY g.request_id, g.generation, g.assignment {limit}" true
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM fun row => do
    let [key, dispatch, occurrence] := row.splitOn "|" | throw invalid
    let #[key] ← Sql.parseDispatchKeys key | throw invalid
    let some dispatch ← Sql.parseDispatch dispatch | throw invalid
    return ⟨key, dispatch, ← decodePart occurrence⟩

private def retireUnsettled (execute : Postgres.Transaction) (key : Key) (dispatch : Contract)
    (execution : ExecutionIdentity) : IO Bool := do
  let exact ← exactGrant key dispatch
  let identity ← exactIdentity execution
  parseBool (← execute s!"
    {lockGeneration key}
    {lockSlot key dispatch}
    UPDATE {table}.launches AS l SET state = 'retired-claimed'
    FROM {table}.recoverable_requests AS r
    JOIN {table}.recoverable_grants AS g USING (request_id, generation) {heldSlot}
    WHERE (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
      AND {exact} AND {identity} AND l.state = 'claimed'
      AND (r.state <> 'pending' OR r.winning_operation IS DISTINCT FROM g.operation);
    SELECT EXISTS (
      SELECT 1 FROM {table}.recoverable_grants AS g
      JOIN {table}.slot_grants AS s USING (request_id, generation, operation)
      JOIN {table}.launches AS l ON (l.request_id, l.generation, l.assignment) =
        (g.request_id, g.generation, g.assignment)
      WHERE {exact} AND {identity} AND l.state = 'retired-claimed'
        AND (s.held OR l.quiet_evidence IS NOT NULL)
    );" false)

private def textLiteral (value : String) : String :=
  s!"convert_from(decode('{Sql.encodeBlob value.toUTF8}', 'hex'), 'UTF8')"

private def scopeLiteral (scope : String) : IO String := do
  if scope.isEmpty then throw (IO.userError "managed PostgreSQL routing requires a nonempty scope")
  return textLiteral scope

private def modeLiterals : AuthorityMode → IO (String × String)
  | .fixed => pure ("NULL", "NULL")
  | .routed scope => return (← scopeLiteral scope, "NULL")
  | .externalRoute scope identity => do
    unless identity.valid do throw (IO.userError "invalid PostgreSQL route authority identity")
    return (← scopeLiteral scope, textLiteral (toJson identity).compress)

private def bindPoolMode (pool : String) (slots : UInt64) (mode : AuthorityMode) : IO String := do
  let name ← Sql.encodeDispatchDescriptor pool
  let (scope, identity) ← modeLiterals mode
  -- The surrounding schema transaction serializes first provisioning.
  -- An existing row without a route scope belongs to the fixed authority.
  return s!"
    ALTER TABLE {table}.slot_pool ADD COLUMN IF NOT EXISTS launch_route_scope text;
    ALTER TABLE {table}.slot_pool ADD COLUMN IF NOT EXISTS launch_route_authority text;
    INSERT INTO {table}.slot_pool (singleton, name, slots, launch_route_scope, launch_route_authority)
    VALUES (true, {bytea name}, {slots}, {scope}, {identity}) ON CONFLICT (singleton) DO NOTHING;
    DO $bind_launch_authority$
    BEGIN
      IF NOT EXISTS (SELECT 1 FROM {table}.slot_pool WHERE singleton
          AND launch_route_scope IS NOT DISTINCT FROM {scope}
          AND launch_route_authority IS NOT DISTINCT FROM {identity}) THEN
        RAISE EXCEPTION 'PostgreSQL launch pool uses a different authority mode';
      END IF;
    END $bind_launch_authority$;"

/-- Use one transaction authority for capacity, completion, and the launch
journal, including recovery observations and quiescence evidence. First
provisioning fixes the pool mode. A routed caller supplies a transaction
authority that actually checks the route's gate. -/
public def openWith (execute : Postgres.Transaction) (pool : String) (slots : UInt64)
    (mode : AuthorityMode := .fixed) :
    IO (ReservedStore × Recovery.Journal UInt64 UInt64 String) := do
  let binding ← bindPoolMode pool slots mode
  let store ← ReservedPostgres.openAt scope execute pool slots (schema ++ binding)
  let journal : Recovery.Journal UInt64 UInt64 String := {
    read := readPermission execute
    claim := fun _ _ => pure .refused
    retire := retire execute
    managed := some {
      read := fun key dispatch => readManaged execute key dispatch
      claim := claim execute
      recordQuiet := recordQuiet execute
      unsettled := unsettled execute
      retireUnsettled := retireUnsettled execute
    }
  }
  return (store, journal)

/-- Open one reserved pool and its launch journal on a fixed libpq target from
the environment. Every acquired permission has an exact managed occurrence. -/
public def openStore (executable : System.FilePath) (pool : String) (slots : UInt64) :
    IO (ReservedStore × Recovery.Journal UInt64 UInt64 String) :=
  openWith (Postgres.defaultTransaction executable) pool slots

/-- Open a pool through the configured service, isolating its connection
from the worker's ambient PostgreSQL environment. -/
public def openService (service : Service) (pool : String) (slots : UInt64) :
    IO (ReservedStore × Recovery.Journal UInt64 UInt64 String) :=
  openWith service.transaction pool slots

private def poolCondition (pool : String) (slots : UInt64) (mode : AuthorityMode) : IO String := do
  let name ← Sql.encodeDispatchDescriptor pool
  let (scope, identity) ← modeLiterals mode
  -- A pre-mode fixed pool can serve this detached read without schema setup.
  return s!"EXISTS (
    SELECT 1 FROM {table}.slot_pool AS pool
    WHERE singleton AND name = {bytea name} AND slots = {slots}
      AND (to_jsonb(pool) ->> 'launch_route_scope') IS NOT DISTINCT FROM {scope}
      AND (to_jsonb(pool) ->> 'launch_route_authority') IS NOT DISTINCT FROM {identity})"

/-- Read the exact occurrence and pool binding in the provided transaction.
The detached executor can use this operation without initializing the pool.
The fixed mode also reads a legacy pool with no mode column. -/
public def readClaimWith (execute : Postgres.Transaction) (pool : String) (slots : UInt64)
    (key : Key) (dispatch : Dispatch UInt64 UInt64 String) (mode : AuthorityMode := .fixed) :
    IO (Option ManagedPermission) := do
  readManaged execute key dispatch (← poolCondition pool slots mode)

/-- Read a consumed permission that still belongs to the current, held, and
unretired dispatch. This is an observation before the executor tries to enter
its separate local boundary. The boundary still arbitrates with retirement. -/
public def readLaunchableWith (execute : Postgres.Transaction) (pool : String) (slots : UInt64)
    (key : Key) (dispatch : Dispatch UInt64 UInt64 String) (mode : AuthorityMode) :
    IO (Option ManagedPermission) := do
  let pool ← poolCondition pool slots mode
  readManaged execute key dispatch s!"{pool} AND l.state = 'claimed' AND l.quiet_evidence IS NULL
    AND EXISTS (
      SELECT 1 FROM {table}.recoverable_requests AS r
      JOIN {table}.slot_grants AS s USING (request_id, generation)
      WHERE (r.request_id, r.generation, r.winning_operation, s.operation) =
        (g.request_id, g.generation, g.operation, g.operation) AND r.state = 'pending' AND s.held)"

/-- Read the exact occurrence and pool binding from one committed fixed-writer
snapshot. The detached executor does not initialize or modify the ledger. -/
public def readClaim (service : Service) (pool : String) (slots : UInt64) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) : IO (Option ManagedPermission) :=
  readClaimWith service.transaction pool slots key dispatch

end Hydra.Agent.RecoveryPostgres
