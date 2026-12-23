module

public import HydraAuthority.Discovery
public import HydraCompletionApi.Store
public import HydraCompletionPostgres.Gate
public import HydraSqlPostgres.Transaction
public import HydraCompletionSql.Codec

/-! A PostgreSQL completion store using a fresh `psql` connection per operation.
Connections inherit libpq's environment and service settings. The configured
writer and its storage must provide the commit durability promised to callers.
-/

namespace Hydra.Completion.Postgres

open Hydra.Sql.Postgres (Transaction transactionOn commandTransaction)

private def schema : String := r#"
SELECT pg_advisory_xact_lock(hashtext('hydra_completion.schema'));
CREATE SCHEMA IF NOT EXISTS hydra_completion;
CREATE TABLE IF NOT EXISTS hydra_completion.requests (
  request_id numeric(20, 0) NOT NULL CHECK (request_id BETWEEN 0 AND 18446744073709551615),
  generation numeric(20, 0) NOT NULL CHECK (generation BETWEEN 0 AND 18446744073709551615),
  state text NOT NULL CHECK (state IN ('pending', 'succeeded', 'failed', 'cancelled')),
  PRIMARY KEY (request_id, generation)
);

CREATE OR REPLACE FUNCTION hydra_completion.resolve_request(
  input_request numeric, input_generation numeric, proposed_state text
) RETURNS text
LANGUAGE plpgsql
AS $resolve$
DECLARE
  current_state text;
BEGIN
  SELECT state INTO current_state
  FROM hydra_completion.requests
  WHERE request_id = input_request AND generation = input_generation
  FOR UPDATE;
  IF NOT FOUND THEN RETURN 'unknown'; END IF;
  IF current_state = proposed_state THEN RETURN 'already-committed'; END IF;
  IF current_state <> 'pending' THEN RETURN 'conflict'; END IF;
  UPDATE hydra_completion.requests
  SET state = proposed_state
  WHERE request_id = input_request AND generation = input_generation
  RETURNING CASE WHEN request_id = input_request AND generation = input_generation
    THEN state ELSE 'mismatched' END INTO STRICT current_state;
  IF current_state <> proposed_state THEN RAISE EXCEPTION 'incorrect completion decision'; END IF;
  RETURN 'committed';
END;
$resolve$;
"#

private def guardedSchema : String := r#"
SELECT pg_advisory_xact_lock(hashtext('hydra_completion.schema'));
CREATE SCHEMA IF NOT EXISTS hydra_completion;
CREATE TABLE IF NOT EXISTS hydra_completion.authorized_requests (
  request_id numeric(20, 0) NOT NULL CHECK (request_id BETWEEN 0 AND 18446744073709551615),
  generation numeric(20, 0) NOT NULL CHECK (generation BETWEEN 0 AND 18446744073709551615),
  state text NOT NULL CHECK (state IN ('pending', 'succeeded', 'failed', 'cancelled')),
  assignment numeric CHECK (
    assignment >= 0 AND assignment < 'Infinity'::numeric AND scale(assignment) = 0
  ),
  CHECK (state = 'pending' OR assignment IS NOT NULL),
  PRIMARY KEY (request_id, generation)
);
CREATE OR REPLACE FUNCTION hydra_completion.resolve_authorized_request(
  input_request numeric, input_generation numeric, proposed_assignment text, proposed_state text
) RETURNS text
LANGUAGE plpgsql
AS $resolve$
DECLARE
  current_state text;
  current_assignment text;
BEGIN
  SELECT state, assignment::text INTO current_state, current_assignment
  FROM hydra_completion.authorized_requests
  WHERE request_id = input_request AND generation = input_generation
  FOR UPDATE;
  IF NOT FOUND THEN RETURN 'unknown'; END IF;
  IF proposed_assignment IS NULL OR current_assignment IS DISTINCT FROM proposed_assignment THEN RETURN 'stale'; END IF;
  IF current_state = proposed_state THEN RETURN 'already-committed'; END IF;
  IF current_state <> 'pending' THEN RETURN 'conflict'; END IF;
  UPDATE hydra_completion.authorized_requests
  SET state = proposed_state
  WHERE request_id = input_request AND generation = input_generation;
  RETURN 'committed';
END;
$resolve$;
"#

public inductive RecoverableNamespace where
  | ordinary
  | reserved
  | reservedLaunch
  | reservedEvaluation
  | reservedEvidence
  | resourceReserved
  | resourceLaunch

@[expose] public def RecoverableNamespace.sqlName : RecoverableNamespace → String
  | .ordinary => "hydra_completion"
  | .reserved => "hydra_reserved_completion"
  | .reservedLaunch => "hydra_reserved_launch_completion"
  | .reservedEvaluation => "hydra_reserved_evaluation"
  | .reservedEvidence => "hydra_reserved_evidenced"
  | .resourceReserved | .resourceLaunch => "hydra_resource_reserved"

public def classifyGrantReceipt (record claimant expected descriptor : String) : String := s!"CASE
  WHEN {record}.claimant IS DISTINCT FROM {claimant} THEN 'claimant-mismatch'
  WHEN {record}.expected IS DISTINCT FROM {expected}
    OR {record}.descriptor IS DISTINCT FROM {descriptor} THEN 'conflict'
  ELSE COALESCE({record}.assignment::text, 'rejected')
END"

public def recoverableSchema (scope : RecoverableNamespace) : String :=
  let schemaName := scope.sqlName
  -- Only evidenced histories accept a success reference. Other
  -- schemas keep their original function signatures and status semantics.
  let evidence := fun (sql : String) => match scope with
    | .reservedEvidence | .resourceLaunch => sql
    | _ => ""
  s!"
SELECT pg_advisory_xact_lock(hashtext('{schemaName}.schema'));
CREATE SCHEMA IF NOT EXISTS {schemaName};
CREATE TABLE IF NOT EXISTS {schemaName}.recoverable_requests (
  request_id numeric(20, 0) NOT NULL CHECK (request_id BETWEEN 0 AND 18446744073709551615),
  generation numeric(20, 0) NOT NULL CHECK (generation BETWEEN 0 AND 18446744073709551615),
  state text NOT NULL CHECK (state IN ('unknown', 'pending', 'succeeded', 'failed', 'cancelled')),
  winning_operation numeric(20, 0),
  {evidence "success_reference bytea CHECK (octet_length(success_reference) <= 16384),
    CHECK ((state = 'succeeded') = (success_reference IS NOT NULL)),"}
  CHECK (state IN ('unknown', 'pending') OR winning_operation IS NOT NULL),
  CHECK (state <> 'unknown' OR winning_operation IS NULL),
  PRIMARY KEY (request_id, generation));
CREATE TABLE IF NOT EXISTS {schemaName}.recoverable_grants (
  request_id numeric(20, 0) NOT NULL, generation numeric(20, 0) NOT NULL,
  operation numeric(20, 0) NOT NULL CHECK (operation BETWEEN 0 AND 18446744073709551615),
  claimant numeric(20, 0) NOT NULL CHECK (claimant BETWEEN 0 AND 18446744073709551615),
  expected text, descriptor bytea NOT NULL CHECK (octet_length(descriptor) <= 16384),
  assignment numeric CHECK (assignment >= 0 AND assignment < 'Infinity'::numeric AND scale(assignment) = 0),
  PRIMARY KEY (request_id, generation, operation), UNIQUE (request_id, generation, assignment),
  FOREIGN KEY (request_id, generation) REFERENCES {schemaName}.recoverable_requests (request_id, generation));
CREATE OR REPLACE FUNCTION {schemaName}.record_grant_request(
  input_request numeric, input_generation numeric, input_operation numeric,
  input_claimant numeric, input_expected text, input_descriptor bytea
) RETURNS text LANGUAGE plpgsql AS $grant$
DECLARE
  current_state text; current_winner numeric; current_assignment numeric;
  recorded_assignment numeric; placeholder boolean; original {schemaName}.recoverable_grants%ROWTYPE;
BEGIN
  -- An operation can be durably refused before reservation. The unknown row
  -- keeps that receipt and provides the same lock as later reservation.
  INSERT INTO {schemaName}.recoverable_requests (request_id, generation, state)
  VALUES (input_request, input_generation, 'unknown')
  ON CONFLICT (request_id, generation) DO NOTHING
  RETURNING (request_id = input_request AND generation = input_generation
    AND state = 'unknown' AND winning_operation IS NULL) INTO placeholder;
  IF placeholder IS FALSE THEN RAISE EXCEPTION 'incorrect grant placeholder'; END IF;
  SELECT state, winning_operation INTO STRICT current_state, current_winner
  FROM {schemaName}.recoverable_requests
  WHERE request_id = input_request AND generation = input_generation FOR UPDATE;
  SELECT * INTO original FROM {schemaName}.recoverable_grants
  WHERE request_id = input_request AND generation = input_generation AND operation = input_operation;
  IF FOUND THEN RETURN {classifyGrantReceipt "original" "input_claimant" "input_expected" "input_descriptor"}; END IF;
  IF current_state = 'pending' THEN
    SELECT assignment INTO current_assignment FROM {schemaName}.recoverable_grants
    WHERE request_id = input_request AND generation = input_generation AND operation = current_winner;
    IF current_assignment::text IS NOT DISTINCT FROM input_expected THEN recorded_assignment := COALESCE(current_assignment + 1, 0); END IF;
  END IF;
  INSERT INTO {schemaName}.recoverable_grants (request_id, generation, operation, claimant, expected, descriptor, assignment)
  VALUES (input_request, input_generation, input_operation, input_claimant, input_expected, input_descriptor, recorded_assignment);
  IF NOT FOUND THEN RAISE EXCEPTION 'missing grant receipt'; END IF;
  IF recorded_assignment IS NOT NULL THEN
    UPDATE {schemaName}.recoverable_requests SET winning_operation = input_operation
    WHERE request_id = input_request AND generation = input_generation;
  END IF;
  -- Verify the newly inserted receipt and companion winner together.
  -- Historical retries already returned above and cannot move the winner.
  PERFORM 1 FROM {schemaName}.recoverable_requests r JOIN {schemaName}.recoverable_grants g USING (request_id, generation)
    WHERE r.request_id = input_request AND r.generation = input_generation
      AND r.state = current_state AND r.winning_operation IS NOT DISTINCT FROM
        CASE WHEN recorded_assignment IS NULL THEN current_winner ELSE input_operation END
      AND g.operation = input_operation AND g.claimant = input_claimant
      AND g.expected IS NOT DISTINCT FROM input_expected AND g.descriptor = input_descriptor
      AND g.assignment IS NOT DISTINCT FROM recorded_assignment;
  IF NOT FOUND THEN RAISE EXCEPTION 'incorrect grant receipt or winner'; END IF;
  RETURN COALESCE(recorded_assignment::text, 'rejected');
END; $grant$;
CREATE OR REPLACE FUNCTION {schemaName}.resolve_recoverable_request(
  input_request numeric, input_generation numeric, input_claimant numeric,
  proposed_assignment text, proposed_state text{evidence ", proposed_reference bytea"}
) RETURNS text LANGUAGE plpgsql AS $resolve$
DECLARE
  current_state text;{evidence " current_reference bytea;"} current_winner numeric;
  winner {schemaName}.recoverable_grants%ROWTYPE; applied boolean;
BEGIN
  SELECT state, winning_operation{evidence ", success_reference"}
    INTO current_state, current_winner{evidence ", current_reference"}
  FROM {schemaName}.recoverable_requests WHERE request_id = input_request AND generation = input_generation FOR UPDATE;
  IF NOT FOUND OR current_state = 'unknown' THEN RETURN 'unknown'; END IF;
  SELECT * INTO winner FROM {schemaName}.recoverable_grants
  WHERE request_id = input_request AND generation = input_generation AND operation = current_winner;
  IF NOT FOUND OR proposed_assignment IS NULL OR winner.claimant IS DISTINCT FROM input_claimant
      OR winner.assignment::text IS DISTINCT FROM proposed_assignment THEN RETURN 'stale'; END IF;
  IF current_state = proposed_state{evidence " AND current_reference IS NOT DISTINCT FROM proposed_reference"} THEN RETURN 'already-committed'; END IF;
  IF current_state <> 'pending' THEN RETURN 'conflict'; END IF;
  UPDATE {schemaName}.recoverable_requests SET state = proposed_state{evidence ", success_reference = proposed_reference"}
  WHERE request_id = input_request AND generation = input_generation
  RETURNING request_id = input_request AND generation = input_generation
    AND state = proposed_state AND winning_operation = current_winner
    {evidence "AND success_reference IS NOT DISTINCT FROM proposed_reference"} INTO STRICT applied;
  IF applied IS NOT TRUE THEN RAISE EXCEPTION 'recoverable resolution returned a different decision'; END IF;
  RETURN 'committed';
END; $resolve$;
"

/-- Resolve the current writer before each operation and hold its admission
lock through the operation's commit. The locator supplies the explicit client
and last observed epoch. A pending route supplies no client. Even a read
uses a read-write transaction to acquire the share lock. The trusted adapter
supplies its SQL within that transaction and preserves the commit settings. -/
public def routedTransaction (scope : String)
    (locate : IO (Option (Promotion.Route × IO.Process.SpawnArgs))) : Transaction := fun statement _ => do
  let some (route, client) ← locate
    | throw (IO.userError "PostgreSQL authority has no active route")
  transactionOn client
    s!"SET LOCAL statement_timeout = '20s'; SET LOCAL lock_timeout = '10s';
    {Gate.admissionStatement scope route}
    {statement}" false

/-- Resolve the current writer transaction runner before each operation and
hold its admission lock through the operation's commit. The locator supplies
the explicit transaction runner (such as a pooled `libpq` service) and last
observed epoch. A pending route supplies no runner. Even a read uses a
read-write transaction to acquire the share lock. The trusted adapter supplies
its SQL within that transaction and preserves the commit settings. -/
public def routedTransactionWith (scope : String)
    (locate : IO (Option (Promotion.Route × Transaction))) : Transaction := fun statement _ => do
  let some (route, tx) ← locate
    | throw (IO.userError "PostgreSQL authority has no active route")
  tx
    s!"SET LOCAL statement_timeout = '20s'; SET LOCAL lock_timeout = '10s';
    {Gate.admissionStatement scope route}
    {statement}" false

private def defaultTransaction (executable : System.FilePath) : Transaction :=
  commandTransaction { cmd := executable.toString }

private def transaction (executable : System.FilePath) (command : String)
    (readOnly := false) : IO String :=
  defaultTransaction executable command readOnly

private def keyPredicate (key : Key) : String :=
  s!"request_id = {key.request} AND generation = {key.generation}"

private def reservation (table : String) (key : Key) : String :=
  s!"DO $$ DECLARE inserted boolean; BEGIN
    INSERT INTO {table} (request_id, generation, state)
    VALUES ({key.request}, {key.generation}, 'pending')
    ON CONFLICT (request_id, generation) DO NOTHING
    RETURNING ({keyPredicate key} AND state = 'pending') INTO inserted;
    IF inserted IS FALSE OR NOT EXISTS (SELECT 1 FROM {table} WHERE {keyPredicate key}) THEN
      RAISE EXCEPTION 'missing or incorrect completion reservation';
    END IF;
  END $$"

private def reserveIn (execute : String → IO String) (table : String) (key : Key) : IO Unit := do
  discard <| execute (reservation table key)

/-- Exact reservation for the basic generation table. -/
public def basicReservation (key : Key) : String :=
  reservation "hydra_completion.requests" key

/-- Exact basic comparison sent through the writer transaction. -/
public def basicResolution (key : Key) (outcome : Outcome) : String :=
  s!"SELECT hydra_completion.resolve_request(
    {key.request}, {key.generation}, '{Sql.outcomeName outcome}')"

private def resolve (execute : String → IO String) (key : Key) (outcome : Outcome) :
    IO ResolveResult := do
  let command := basicResolution key outcome
  let result ← execute command
  Sql.parseResolveResult result

private def readQuery (table : String) (key : Key) : String :=
  s!"SELECT COALESCE((
    SELECT state FROM {table} WHERE {keyPredicate key}
  ), 'unknown')"

/-- Scalar query for the basic completion API, including its generation.
Use the ordinary observation decoder after verifying read protection. -/
public def readStatement (key : Key) : String :=
  readQuery "hydra_completion.requests" key

public def readUsing (execute : String → IO String) (table : String) (key : Key) : IO Observation := do
  Sql.parseObservation (← execute (readQuery table key))

private def readFrom (executable : System.FilePath) (table : String) (key : Key) : IO Observation :=
  readUsing (transaction executable ·) table key

private def openStoreWith (execute : String → IO String) : IO Store := do
  let _ ← execute schema
  return {
    reserve := reserveIn execute "hydra_completion.requests"
    resolve := resolve execute
    read := readUsing execute "hydra_completion.requests"
  }

/-- Initialize the completion schema on the configured PostgreSQL writer and
open a store. A database error leaves the operation outcome unconfirmed. -/
public def openStore (executable : System.FilePath) : IO Store :=
  openStoreWith (transaction executable ·)

/-- Open a completion store behind a promotion gate. Each operation asks
the independent routing authority for the current route. The transaction also
checks that route in PostgreSQL, so a route observed before a concurrent
promotion cannot authorize a new operation after the former writer is fenced.
A pending route supplies no endpoint. -/
public def openRoutedStore (scope : String)
    (locate : IO (Option (Promotion.Route × Gate.Connection))) : IO Store :=
  openStoreWith fun statement => do
    let some (route, connection) ← locate
      | throw (IO.userError "PostgreSQL completion authority has no active route")
    Gate.transaction connection scope route statement

/-- Resolve the route per call and independently select its expected
installation. A missing pin never falls back to the ordinary gate. -/
public def pinnedCommand (scope : String)
    (locate : IO (Option (Promotion.Route × Gate.Connection)))
    (expected : Promotion.Route → Option Gate.WriterPin) (statement : String) : IO String := do
  let some (route, connection) ← locate
    | throw (IO.userError "PostgreSQL completion authority has no active route")
  let some pin := expected route
    | throw (IO.userError "missing PostgreSQL writer installation")
  Gate.pinnedTransaction connection scope route pin statement

/-- A basic completion store for a deployment with pinned local installations. -/
public def openPinnedRoutedStore (scope : String)
    (locate : IO (Option (Promotion.Route × Gate.Connection)))
    (expected : Promotion.Route → Option Gate.WriterPin) : IO Store :=
  openStoreWith (pinnedCommand scope locate expected)

private def assignGuarded (execute : String → IO String) (key : Key)
    (expected : Option Authorized.Assignment) : IO (Option Authorized.Assignment) := do
  -- The expectation is a canonical decimal or NULL. Text comparison avoids
  -- casting the caller's value to a bounded database number.
  let expectedSql := Sql.assignmentLiteral expected
  let result ← execute s!"WITH granted AS (
    UPDATE hydra_completion.authorized_requests SET assignment = COALESCE(assignment + 1, 0)
    WHERE {keyPredicate key} AND state = 'pending' AND assignment::text IS NOT DISTINCT FROM {expectedSql}
    RETURNING assignment) SELECT COALESCE((SELECT assignment::text FROM granted), 'not-granted')"
  if result == "not-granted" then return none
  return some (← Hydra.Sql.parseNatIO "unexpected assignment from PostgreSQL" result)

private def resolveGuarded (execute : String → IO String) (key : Key)
    (assignment : Authorized.Assignment) (outcome : Outcome) : IO Authorized.ResolveResult := do
  let command := s!"SELECT hydra_completion.resolve_authorized_request(
    {key.request}, {key.generation}, '{assignment}', '{Sql.outcomeName outcome}')"
  Sql.parseAuthorizedResolveResult (← execute command)

/-- Observe the exact guarded generation inside the caller's history checks. -/
public def readGuardedUsing (read : String → IO String) (key : Key) : IO Observation :=
  readUsing read "hydra_completion.authorized_requests" key

/-- Open the guarded schema on the configured PostgreSQL writer. Successful
operations are confirmed after commit. Trusted controllers hold the database
write role, and the calling protocol controls who may request assignment and
binds proposals to their assignments. Assignment allocation uses PostgreSQL's
integer-valued `numeric` range, with overflow reported as an I/O error. A
recovering coordinator must confirm ownership before acting on an uncertain
grant. -/
public def openGuardedWith (execute : Transaction) : IO GuardedStore := do
  let _ ← execute guardedSchema false
  let table := "hydra_completion.authorized_requests"
  return {
    reserve := reserveIn (execute · false) table
    assign := assignGuarded (execute · false)
    resolve := resolveGuarded (execute · false)
    read := readGuardedUsing (execute · true)
  }

/-- Use the PostgreSQL writer selected by libpq's ambient configuration. -/
public def openGuardedStore (executable : System.FilePath) : IO GuardedStore :=
  openGuardedWith (defaultTransaction executable)

public def reserveRecoverable (scope : RecoverableNamespace) (execute : Transaction)
    (key : Key) : IO Unit := do
  let command := s!"DO $$ DECLARE applied boolean; BEGIN
    INSERT INTO {scope.sqlName}.recoverable_requests (request_id, generation, state)
    VALUES ({key.request}, {key.generation}, 'pending')
    ON CONFLICT (request_id, generation) DO UPDATE SET state = 'pending' WHERE recoverable_requests.state = 'unknown'
    RETURNING ({keyPredicate key} AND state = 'pending' AND winning_operation IS NULL) INTO applied;
    IF applied IS FALSE OR NOT EXISTS (SELECT 1 FROM {scope.sqlName}.recoverable_requests
        WHERE {keyPredicate key} AND state <> 'unknown') THEN
      RAISE EXCEPTION 'missing or incorrect recoverable reservation';
    END IF; END $$"
  discard <| execute command false

/-- Call the ordinary grant function with a validated hexadecimal descriptor. -/
public def grantQuery (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) (descriptor : String) : String :=
  let expectedSql := Sql.assignmentLiteral request.expected
  s!"SELECT hydra_completion.record_grant_request(
    {key.request}, {key.generation}, {operation}, {request.claimant},
    {expectedSql}, decode('{descriptor}', 'hex'))"

private def grantRecoverable (executable : System.FilePath) (key : Key)
    (operation : UInt64) (request : GrantRecovery.Request UInt64 String) :
    IO GrantRecovery.Result := do
  let descriptor ← Sql.encodeDispatchDescriptor request.descriptor
  let command := grantQuery key operation request descriptor
  Sql.parseGrantResult (← transaction executable command)

public def winningGrantJoin (scope : RecoverableNamespace) : String := s!"
    JOIN {scope.sqlName}.recoverable_grants AS g
      ON (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)"

/-- Validate a 16-byte lowercase-hex UUID identity string or raise `message`. -/
public def requireHexIdentity (message identity : String) : IO Unit := do
  unless identity.length == 32 && (Sql.decodeBlob identity).isSome do
    throw (IO.userError message)

/-- Project `operation:claimant:assignment:hex(descriptor)` from a grant alias. -/
public def dispatchSelect (qualifier : String) : String :=
  s!"concat({qualifier}.operation, ':', {qualifier}.claimant, ':', {qualifier}.assignment, ':', encode({qualifier}.descriptor, 'hex'))"

private def dispatchRecoverable (executable : System.FilePath) (key : Key) :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) := do
  let command := s!"SELECT COALESCE((
    SELECT {dispatchSelect "g"}
    FROM hydra_completion.recoverable_requests AS r {winningGrantJoin .ordinary}
    WHERE r.request_id = {key.request} AND r.generation = {key.generation} AND r.state = 'pending'
  ), 'none')"
  Sql.parseDispatch (← transaction executable command)

public def resolveRecoverable (scope : RecoverableNamespace) (execute : Transaction)
    (key : Key) (claimant : UInt64)
    (assignment : Authorized.Assignment) (outcome : Outcome) : IO Authorized.ResolveResult := do
  let command := s!"SELECT {scope.sqlName}.resolve_recoverable_request(
    {key.request}, {key.generation}, {claimant}, '{assignment}', '{Sql.outcomeName outcome}')"
  Sql.parseAuthorizedResolveResult (← execute command false)

/-- Open a separate receipt history on the configured PostgreSQL writer. Trusted
controllers use the database role and bind the claimant before calling it.
Every successful response follows commit. A suppressed or mismatched resolution
update raises an error. The schema must still exclude later trigger effects that
change the decision. The writer retains grant receipts for this store's
lifetime, and its pending dispatch query takes a known key.
Descriptors can occupy up to 16384 UTF-8 bytes. Assignment allocation is limited
by PostgreSQL's numeric range. -/
public def openRecoverableStore (executable : System.FilePath) : IO RecoverableStore := do
  let _ ← transaction executable (recoverableSchema .ordinary)
  return {
    reserve := reserveRecoverable .ordinary (defaultTransaction executable)
    grant := grantRecoverable executable
    dispatch := dispatchRecoverable executable
    resolve := resolveRecoverable .ordinary (defaultTransaction executable)
    read := readFrom executable "hydra_completion.recoverable_requests"
  }

/-- Observe the initialized recoverable history on the configured PostgreSQL writer.
`none` selects the whole history. `some request` selects that request's generations. -/
public def openDispatchDiscovery (executable : System.FilePath) (request : Option UInt64) :
    IO DispatchDiscovery := do
  let requestFilter := request.elim "" fun id => s!" AND r.request_id = {id}"
  let command := s!"SELECT concat(r.request_id, ':', r.generation)
    FROM hydra_completion.recoverable_requests AS r {winningGrantJoin .ordinary}
    WHERE r.state = 'pending' AND g.assignment IS NOT NULL{requestFilter}"
  return ⟨do Sql.parseDispatchKeys (← transaction executable command (readOnly := true))⟩

end Hydra.Completion.Postgres
