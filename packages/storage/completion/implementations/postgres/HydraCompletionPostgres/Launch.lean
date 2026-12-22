module

public import HydraCompletionApi.LaunchRecovery
public import HydraCompletionPostgres.Store
public import HydraCompletionPostgres.PromotionRoute
public import HydraSqlPostgres.Service
import all HydraCompletionPostgres.Store
import all HydraCompletionPostgres.Reserved
import HydraCompletionSql.Codec
import Lean.Data.Json.Printer

/-!
# PostgreSQL launch permissions

The launch journal and reserved completion store share one PostgreSQL
history. A claim takes the generation lock used by replacement and
resolution and locks the exact slot row shared with settlement. Retirement
and evidence updates serialize on that slot. Ordinary reserved stores
use a separate authority. Each launch authority pairs the retained pool
mode and the transaction for that mode. Routed operations check the writer
gate in their application transaction, including reads.
-/

namespace Hydra.Agent.RecoveryPostgres

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Agent.Recovery
open Lean (FromJson ToJson toJson)

/-- Whether the managed pool uses one fixed writer or an explicitly fenced
routing scope. The scope names one retained routing authority. -/
private inductive AuthorityMode where
  /-- Every client uses one fixed, configured writer. -/
  | fixed
  /-- Every client checks the current writer of this scope in its transaction. -/
  | routed (scope : String)
  /-- Every client reads the named route authority and checks its selected writer. -/
  | externalRoute (scope : String) (identity : PromotionRoute.Postgres.Identity)

private opaque launchAuthorityRepresentation :
    Σ carrier : Type, (AuthorityMode × Postgres.Transaction) ≃ carrier :=
  ⟨_, Equiv.refl _⟩

/-- The pool binding and the transaction that implements it. Each constructor
chooses both together. The caller supplies the configured client and, for a
routed pool, the locator that observes the intended route authority. -/
public def LaunchAuthority := launchAuthorityRepresentation.1

private def LaunchAuthority.mode (authority : LaunchAuthority) : AuthorityMode :=
  (launchAuthorityRepresentation.2.symm authority).1

private def LaunchAuthority.transaction (authority : LaunchAuthority) : Postgres.Transaction :=
  (launchAuthorityRepresentation.2.symm authority).2

private def LaunchAuthority.fixedWith (execute : Postgres.Transaction) : LaunchAuthority :=
  launchAuthorityRepresentation.2 (.fixed, execute)

/-- A fixed pool executes on its configured client. The same pool cannot reopen
in routed mode. -/
public def LaunchAuthority.fixed (client : IO IO.Process.SpawnArgs) : LaunchAuthority :=
  LaunchAuthority.fixedWith fun statement readOnly => do
    Postgres.transactionOn (← client) statement readOnly

/-- A fixed pool executes on its configured transaction runner. The same pool
cannot reopen in routed mode. -/
public def LaunchAuthority.fixedTransaction (tx : Postgres.Transaction) : LaunchAuthority :=
  LaunchAuthority.fixedWith tx

/-- A fixed pool executes on its configured libpq service, using the persistent
in-process `libpq` pool when `useFfiClient` holds. -/
public def LaunchAuthority.fixedService (s : Hydra.Sql.Postgres.Service) : LaunchAuthority :=
  LaunchAuthority.fixedTransaction s.transaction

/-- Bind this scope and check the selected writer in the same transaction as
every launch operation. The locator supplies no client for a pending route. -/
public def LaunchAuthority.routed (scope : String)
    (locate : IO (Option (Promotion.Route × IO.Process.SpawnArgs))) : LaunchAuthority :=
  launchAuthorityRepresentation.2 (.routed scope, Postgres.routedTransaction scope locate)

/-- Bind this scope and check the selected writer in the same transaction as
every launch operation using a transaction runner locator. The locator supplies
no runner for a pending route. -/
public def LaunchAuthority.routedWith (scope : String)
    (locate : IO (Option (Promotion.Route × Postgres.Transaction))) : LaunchAuthority :=
  launchAuthorityRepresentation.2 (.routed scope, Postgres.routedTransactionWith scope locate)

/-- Bind a scope with an independently identified route database. The locator
observes that database. Each application transaction checks the selected
writer and the configured data cluster's identity. -/
public def LaunchAuthority.externalRoute (scope : String) (identity : PromotionRoute.Postgres.Identity)
    (dataSystemId : Nat) (locate : IO (Option (Promotion.Route × IO.Process.SpawnArgs))) :
    LaunchAuthority :=
  launchAuthorityRepresentation.2 (.externalRoute scope identity, fun statement readOnly => do
    unless identity.valid && 0 < dataSystemId && dataSystemId < UInt64.size &&
        dataSystemId != identity.systemId do
      throw (IO.userError "route authority requires an identified PostgreSQL cluster independent of the data writer")
    Postgres.routedTransaction scope locate
      (PromotionRoute.Postgres.systemIdentityStatement dataSystemId ++ "\n" ++ statement) readOnly)

/-- Bind a scope with an independently identified route database using a
transaction runner locator. The locator observes that database. Each
application transaction checks the selected writer and the configured data
cluster's identity. -/
public def LaunchAuthority.externalRouteWith (scope : String) (identity : PromotionRoute.Postgres.Identity)
    (dataSystemId : Nat) (locate : IO (Option (Promotion.Route × Postgres.Transaction))) :
    LaunchAuthority :=
  launchAuthorityRepresentation.2 (.externalRoute scope identity, fun statement readOnly => do
    unless identity.valid && 0 < dataSystemId && dataSystemId < UInt64.size &&
        dataSystemId != identity.systemId do
      throw (IO.userError "route authority requires an identified PostgreSQL cluster independent of the data writer")
    Postgres.routedTransactionWith scope locate
      (PromotionRoute.Postgres.systemIdentityStatement dataSystemId ++ "\n" ++ statement) readOnly)

private def scope : Postgres.RecoverableNamespace := .reservedLaunch
private def table : String := scope.sqlName

-- These pools use the same claim and settlement protocol. Only the
-- provider owning the reservation transaction can choose its namespace.
public inductive LaunchHistory where
  | status
  | evidenced
  | named

public def LaunchHistory.table : LaunchHistory → String
  | .status => scope.sqlName
  | .evidenced => Postgres.RecoverableNamespace.reservedEvidence.sqlName
  | .named => Postgres.RecoverableNamespace.resourceLaunch.sqlName

public def settlementSchema (history : LaunchHistory) := s!"
CREATE TABLE IF NOT EXISTS {history.table}.launches (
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
    REFERENCES {history.table}.recoverable_grants (request_id, generation, assignment),
  CHECK ((boundary IS NULL) = (occurrence IS NULL)),
  CHECK ((state = 'retired-unused') = (boundary IS NULL)),
  CHECK (quiet_evidence IS NULL OR (boundary IS NOT NULL AND state = 'retired-claimed'))
);

CREATE OR REPLACE FUNCTION {history.table}.require_launch_settlement() RETURNS trigger LANGUAGE plpgsql AS $settlement$
BEGIN
  IF OLD.held AND NOT NEW.held AND NOT EXISTS (
    SELECT 1 FROM {history.table}.recoverable_grants AS g
    JOIN {history.table}.launches AS l ON (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
    WHERE (g.request_id, g.generation, g.operation) = (NEW.request_id, NEW.generation, NEW.operation)
      AND (l.state = 'retired-unused' OR (l.state = 'retired-claimed' AND l.quiet_evidence IS NOT NULL))
  ) THEN RAISE EXCEPTION 'slot settlement requires exact launch closure'; END IF;
  RETURN NEW;
END; $settlement$;
DO $activate_launches$ BEGIN
  IF NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger
      WHERE tgname = 'require_launch_settlement' AND tgrelid = '{history.table}.slot_grants'::regclass) THEN
    CREATE TRIGGER require_launch_settlement BEFORE UPDATE OF held ON {history.table}.slot_grants
      FOR EACH ROW EXECUTE FUNCTION {history.table}.require_launch_settlement();
  END IF;
END; $activate_launches$;
"

-- The managed warm adapter supplies its own instance-bound insertion.
private def schema (history : LaunchHistory) := settlementSchema history ++ s!"
CREATE OR REPLACE FUNCTION {history.table}.claim_launch(
  wanted_request numeric, wanted_generation numeric, wanted_operation numeric,
  wanted_claimant numeric, wanted_assignment text, wanted_descriptor bytea,
  launch_boundary bytea, launch_occurrence bytea
) RETURNS text LANGUAGE plpgsql VOLATILE AS $claim_launch$
DECLARE current_state text; current_operation numeric; matched_assignment numeric; answer text;
BEGIN
  SELECT state, winning_operation INTO current_state, current_operation FROM {history.table}.recoverable_requests
  WHERE (request_id, generation) = (wanted_request, wanted_generation) FOR UPDATE;
  IF NOT FOUND THEN RETURN 'unknown'; END IF;
  SELECT g.assignment INTO matched_assignment FROM {history.table}.recoverable_grants AS g
  WHERE (g.request_id, g.generation, g.operation, g.claimant) =
    (wanted_request, wanted_generation, wanted_operation, wanted_claimant)
    AND g.assignment::text = wanted_assignment AND g.descriptor = wanted_descriptor;
  IF NOT FOUND THEN RETURN 'unknown'; END IF;
  IF current_state = 'pending' AND current_operation = wanted_operation THEN
    PERFORM 1 FROM {history.table}.slot_grants
    WHERE (request_id, generation, operation) = (wanted_request, wanted_generation, wanted_operation) AND held FOR UPDATE;
    IF FOUND THEN
      INSERT INTO {history.table}.launches (request_id, generation, assignment, state, boundary, occurrence)
      VALUES (wanted_request, wanted_generation, matched_assignment, 'claimed', launch_boundary, launch_occurrence)
      ON CONFLICT (request_id, generation, assignment) DO NOTHING;
      IF FOUND THEN RETURN 'acquired'; END IF;
    END IF;
  END IF;
  SELECT state INTO answer FROM {history.table}.launches
  WHERE (request_id, generation, assignment) = (wanted_request, wanted_generation, matched_assignment);
  RETURN COALESCE(answer, 'unrecorded');
END; $claim_launch$;
"

public abbrev Contract := Dispatch UInt64 UInt64 String

private def bytea (hex : String) : String := s!"decode('{hex}', 'hex')"

public def exactGrant (key : Key) (dispatch : Contract) : IO String := do
  let descriptor ← Sql.encodeDispatchDescriptor dispatch.descriptor
  return s!"(g.request_id, g.generation, g.operation, g.claimant) =
    ({key.request}, {key.generation}, {dispatch.operation}, {dispatch.claimant})
    AND g.assignment::text = '{dispatch.assignment}' AND g.descriptor = {bytea descriptor}"

public def lockGeneration (history : LaunchHistory) (key : Key) : String := s!"
  DO $$ BEGIN PERFORM 1 FROM {history.table}.recoverable_requests
    WHERE (request_id, generation) = ({key.request}, {key.generation}) FOR UPDATE; END $$;"

public def lockSlot (history : LaunchHistory) (key : Key) (dispatch : Contract) : String := s!"
  DO $$ BEGIN PERFORM 1 FROM {history.table}.slot_grants
    WHERE (request_id, generation, operation) = ({key.request}, {key.generation}, {dispatch.operation})
    FOR UPDATE; END $$;"

public def heldSlot (history : LaunchHistory) : String := ReservedPostgres.heldGrantJoin history.table

private def invalid : IO.Error :=
  IO.userError "unexpected worker launch observation from PostgreSQL"

public def permission (history : LaunchHistory) (exact : String) : String := s!"SELECT COALESCE((
    SELECT COALESCE(l.state, 'unrecorded') FROM {history.table}.recoverable_grants AS g
    LEFT JOIN {history.table}.launches AS l ON (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
    WHERE {exact}
  ), 'unknown')"

private structure LaunchEnv where
  history : LaunchHistory
  execute : Postgres.Transaction

private abbrev LaunchM := ReaderT LaunchEnv IO

private def readPermissionM (key : Key) (dispatch : Contract) : LaunchM Permission := do
  let env ← read
  let exact ← exactGrant key dispatch
  match ← env.execute (permission env.history exact) true with
  | "unknown" => return .unknown
  | "unrecorded" => return .unrecorded
  | "claimed" => return .claimed
  | "retired-unused" => return .retiredUnused
  | "retired-claimed" => return .retiredClaimed
  | _ => throw invalid

public def encodePart (value : String) : IO String := do
  let bytes := value.toUTF8
  if bytes.isEmpty || bytes.size > 4096 then
    throw (IO.userError "worker identity and evidence must contain 1 through 4096 UTF-8 bytes")
  return bytea (Sql.encodeBlob bytes)

private def decodePart (encoded : String) : IO String := do
  let some value := (Sql.decodeBlob encoded).bind String.fromUTF8? | throw invalid
  return value

public def exactIdentity (identity : ExecutionIdentity) : IO String := do
  let boundary ← encodePart identity.boundary
  let occurrence ← encodePart identity.occurrence
  return s!"l.boundary = {boundary} AND l.occurrence = {occurrence}"

private def claimM (key : Key) (dispatch : Contract) (identity : ExecutionIdentity) : LaunchM Claim := do
  let env ← read
  let descriptor ← Sql.encodeDispatchDescriptor dispatch.descriptor
  let boundary ← encodePart identity.boundary
  let occurrence ← encodePart identity.occurrence
  -- Grant allocation and logical resolution acquire the same generation lock.
  let answer ← env.execute s!"
    SELECT {env.history.table}.claim_launch({key.request}, {key.generation}, {dispatch.operation}, {dispatch.claimant},
      '{dispatch.assignment}', {bytea descriptor}, {boundary}, {occurrence});" false
  match answer with
  | "acquired" => return .acquired
  | "claimed" => return .alreadyClaimed
  | "unknown" | "unrecorded" | "retired-unused" | "retired-claimed" => return .refused
  | _ => throw invalid

private def retireM (key : Key) (dispatch : Contract) : LaunchM Retirement := do
  let env ← read
  let exact ← exactGrant key dispatch
  let answer ← env.execute s!"{lockSlot env.history key dispatch}
    INSERT INTO {env.history.table}.launches AS l (request_id, generation, assignment, state)
    SELECT g.request_id, g.generation, g.assignment, 'retired-unused'
    FROM {env.history.table}.recoverable_grants AS g {heldSlot env.history} WHERE {exact}
    ON CONFLICT (request_id, generation, assignment) DO UPDATE SET state = CASE
      WHEN l.state = 'claimed' THEN 'retired-claimed' ELSE l.state END;
    {permission env.history exact};" false
  match answer with
  | "retired-unused" => return .unused
  | "claimed" | "retired-claimed" => return .claimed
  | "unknown" | "unrecorded" => return .unavailable
  | _ => throw invalid

private def readManagedM (key : Key) (dispatch : Contract) (pool := "true") :
    LaunchM (Option ManagedPermission) := do
  let env ← read
  let exact ← exactGrant key dispatch
  let answer ← env.execute s!"
    SELECT concat(encode(l.boundary, 'hex'), ':', encode(l.occurrence, 'hex'), ':', encode(l.quiet_evidence, 'hex'))
    FROM {env.history.table}.recoverable_grants AS g JOIN {env.history.table}.launches AS l
      ON (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
    WHERE {exact} AND l.boundary IS NOT NULL AND {pool}" true
  if answer.isEmpty then return none
  let [boundary, occurrence, evidence] := answer.splitOn ":" | throw invalid
  let identity : ExecutionIdentity := ⟨← decodePart boundary, ← decodePart occurrence⟩
  let quiet ← if evidence.isEmpty then pure none else some <$> decodePart evidence
  return some ⟨identity, quiet⟩

private def readManaged (history : LaunchHistory) (execute : Postgres.Transaction) (key : Key) (dispatch : Contract)
    (pool := "true") :
    IO (Option ManagedPermission) :=
  (readManagedM key dispatch pool).run ⟨history, execute⟩

private def recordQuietM (key : Key) (dispatch : Contract) (receipt : Quiescence) : LaunchM Bool := do
  let env ← read
  let exact ← exactGrant key dispatch
  let identity ← exactIdentity receipt.identity
  let evidence ← encodePart receipt.evidence
  Sql.parseBoolIO "t" "f" "unexpected worker launch observation from PostgreSQL" (← env.execute s!"
    {lockSlot env.history key dispatch}
    UPDATE {env.history.table}.launches AS l SET quiet_evidence = {evidence}
    FROM {env.history.table}.recoverable_grants AS g
    WHERE (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
      AND {exact} AND {identity} AND l.state = 'retired-claimed' AND l.quiet_evidence IS NULL;
    SELECT EXISTS (SELECT 1 FROM {env.history.table}.recoverable_grants AS g
      JOIN {env.history.table}.launches AS l ON (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
      WHERE {exact} AND {identity} AND l.quiet_evidence = {evidence});" false)

private def unsettledM (boundary : String) (scan : ManagedScan) :
    LaunchM (Array (ManagedBinding UInt64 UInt64 String)) := do
  let env ← read
  let boundary ← encodePart boundary
  let after := scan.after.elim "" fun cursor =>
    s!"AND (g.request_id, g.generation, g.assignment) > ({cursor.key.request}, {cursor.key.generation}, {cursor.assignment})"
  let limit := scan.limit.elim "" fun count => s!"LIMIT {count}"
  let answer ← env.execute s!"
    SELECT concat(g.request_id, ':', g.generation, '|', {Postgres.dispatchSelect "g"}, '|', encode(l.occurrence, 'hex'))
    FROM {env.history.table}.recoverable_grants AS g {heldSlot env.history}
    JOIN {env.history.table}.launches AS l
      ON (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
    WHERE l.boundary = {boundary} {after} ORDER BY g.request_id, g.generation, g.assignment {limit}" true
  Hydra.Sql.parseLines answer fun row => do
    let [key, dispatch, occurrence] := row.splitOn "|" | throw invalid
    let #[key] ← Sql.parseDispatchKeys key | throw invalid
    let some dispatch ← Sql.parseDispatch dispatch | throw invalid
    return ⟨key, dispatch, ← decodePart occurrence⟩

private def retireUnsettledM (key : Key) (dispatch : Contract) (execution : ExecutionIdentity) : LaunchM Bool := do
  let env ← read
  let exact ← exactGrant key dispatch
  let identity ← exactIdentity execution
  Sql.parseBoolIO "t" "f" "unexpected worker launch observation from PostgreSQL" (← env.execute s!"
    {lockGeneration env.history key} {lockSlot env.history key dispatch}
    UPDATE {env.history.table}.launches AS l SET state = 'retired-claimed'
    FROM {env.history.table}.recoverable_requests AS r
    JOIN {env.history.table}.recoverable_grants AS g ON (g.request_id, g.generation) = (r.request_id, r.generation) {heldSlot env.history}
    WHERE (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
      AND {exact} AND {identity} AND l.state = 'claimed'
      AND (r.state <> 'pending' OR r.winning_operation IS DISTINCT FROM g.operation);
    SELECT EXISTS (SELECT 1 FROM {env.history.table}.recoverable_grants AS g
      JOIN {env.history.table}.slot_grants AS s ON (s.request_id, s.generation, s.operation) = (g.request_id, g.generation, g.operation)
      JOIN {env.history.table}.launches AS l ON (l.request_id, l.generation, l.assignment) = (g.request_id, g.generation, g.assignment)
      WHERE {exact} AND {identity} AND l.state = 'retired-claimed' AND (s.held OR l.quiet_evidence IS NOT NULL));" false)

private def launchJournal (history : LaunchHistory) (execute : Postgres.Transaction)
    (lineage : Option LedgerLineage) : Recovery.Journal UInt64 UInt64 String :=
  let env : LaunchEnv := ⟨history, execute⟩
  { lineage
    read := fun key dispatch => (readPermissionM key dispatch).run env
    claim := fun _ _ => pure .refused
    retire := fun key dispatch => (retireM key dispatch).run env
    managed := some {
      read := fun key dispatch => (readManagedM key dispatch).run env
      claim := fun key dispatch identity => (claimM key dispatch identity).run env
      recordQuiet := fun key dispatch receipt => (recordQuietM key dispatch receipt).run env
      unsettled := fun boundary scan => (unsettledM boundary scan).run env
      retireUnsettled := fun key dispatch execution => (retireUnsettledM key dispatch execution).run env } }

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
  return s!"ALTER TABLE {table}.slot_pool ADD COLUMN IF NOT EXISTS launch_route_scope text,
      ADD COLUMN IF NOT EXISTS launch_route_authority text;
    INSERT INTO {table}.slot_pool (singleton, name, slots, launch_route_scope, launch_route_authority)
    VALUES (true, {bytea name}, {slots}, {scope}, {identity}) ON CONFLICT (singleton) DO NOTHING;
    DO $bind_launch_authority$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM {table}.slot_pool WHERE singleton
          AND launch_route_scope IS NOT DISTINCT FROM {scope}
          AND launch_route_authority IS NOT DISTINCT FROM {identity}) THEN
        RAISE EXCEPTION 'PostgreSQL launch pool uses a different authority mode';
      END IF;
    END $bind_launch_authority$;"

/-- Use one authority for capacity, completion, and the launch journal,
including recovery observations and quiescence evidence. First provisioning
binds the pool to that authority mode. -/
public def openWith (authority : LaunchAuthority) (pool : String) (slots : UInt64) :
    IO (ReservedStore × Recovery.Journal UInt64 UInt64 String) := do
  let execute := authority.transaction
  let binding ← bindPoolMode pool slots authority.mode
  let store ← ReservedPostgres.openAt scope execute pool slots (schema .status ++ binding)
  return (store, launchJournal .status execute none)

/-- Open one reserved pool and its launch journal on a fixed libpq target from
the environment. Every acquired permission has an exact managed occurrence. -/
public def openStore (executable : System.FilePath) (pool : String) (slots : UInt64) :
    IO (ReservedStore × Recovery.Journal UInt64 UInt64 String) :=
  openWith (LaunchAuthority.fixedWith (Postgres.defaultTransaction executable)) pool slots

private def poolCondition (pool : String) (slots : UInt64) (mode : AuthorityMode) : IO String := do
  let name ← Sql.encodeDispatchDescriptor pool
  let (scope, identity) ← modeLiterals mode
  -- A pre-mode fixed pool can serve this detached read without schema setup.
  return s!"EXISTS (SELECT 1 FROM {table}.slot_pool AS pool
    WHERE singleton AND name = {bytea name} AND slots = {slots}
      AND (to_jsonb(pool) ->> 'launch_route_scope') IS NOT DISTINCT FROM {scope}
      AND (to_jsonb(pool) ->> 'launch_route_authority') IS NOT DISTINCT FROM {identity})"

/-- Read the exact occurrence and pool binding in one authority transaction.
The detached executor can use this operation without initializing the pool.
The fixed mode also reads a legacy pool with no mode column. -/
public def readClaimWith (authority : LaunchAuthority) (pool : String) (slots : UInt64)
    (key : Key) (dispatch : Dispatch UInt64 UInt64 String) : IO (Option ManagedPermission) := do
  readManaged .status authority.transaction key dispatch (← poolCondition pool slots authority.mode)

public def readLaunchableIn (history : LaunchHistory) (execute : Postgres.Transaction)
    (key : Key) (dispatch : Contract) (pool : String) : IO (Option ManagedPermission) := do
  readManaged history execute key dispatch s!"{pool} AND l.state = 'claimed' AND l.quiet_evidence IS NULL
    AND EXISTS (
      SELECT 1 FROM {history.table}.recoverable_requests AS r
      JOIN {history.table}.slot_grants AS s ON (s.request_id, s.generation) = (r.request_id, r.generation)
      WHERE (r.request_id, r.generation, r.winning_operation, s.operation) =
        (g.request_id, g.generation, g.operation, g.operation) AND r.state = 'pending' AND s.held)"

/-- Read a consumed permission that still belongs to the current, held, and
unretired dispatch. This is an observation before the executor tries to enter
its separate local boundary. The boundary still arbitrates with retirement. -/
public def readLaunchableWith (authority : LaunchAuthority) (pool : String) (slots : UInt64)
    (key : Key) (dispatch : Dispatch UInt64 UInt64 String) : IO (Option ManagedPermission) := do
  readLaunchableIn .status authority.transaction key dispatch (← poolCondition pool slots authority.mode)

end Hydra.Agent.RecoveryPostgres
