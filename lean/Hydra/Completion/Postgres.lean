module

public import Hydra.Completion.Discovery
public import Hydra.Completion.Store
import Hydra.Completion.Sql

/-! A PostgreSQL completion store using a fresh `psql` connection per operation.
Connections inherit libpq's environment and service settings. The configured
writer and its storage must provide the commit durability promised to callers.
-/

namespace Hydra.Completion.Postgres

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

  IF NOT FOUND THEN
    RETURN 'unknown';
  END IF;
  IF current_state = proposed_state THEN
    RETURN 'already-committed';
  END IF;
  IF current_state <> 'pending' THEN
    RETURN 'conflict';
  END IF;

  UPDATE hydra_completion.requests
  SET state = proposed_state
  WHERE request_id = input_request AND generation = input_generation;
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

  IF NOT FOUND THEN
    RETURN 'unknown';
  END IF;
  IF proposed_assignment IS NULL OR current_assignment IS DISTINCT FROM proposed_assignment THEN
    RETURN 'stale';
  END IF;
  IF current_state = proposed_state THEN
    RETURN 'already-committed';
  END IF;
  IF current_state <> 'pending' THEN
    RETURN 'conflict';
  END IF;

  UPDATE hydra_completion.authorized_requests
  SET state = proposed_state
  WHERE request_id = input_request AND generation = input_generation;
  RETURN 'committed';
END;
$resolve$;
"#

private inductive RecoverableNamespace where
  | ordinary
  | reserved

private def RecoverableNamespace.sqlName : RecoverableNamespace → String
  | .ordinary => "hydra_completion"
  | .reserved => "hydra_reserved_completion"

private def classifyGrantReceipt (record claimant expected descriptor : String) : String := s!"CASE
  WHEN {record}.claimant IS DISTINCT FROM {claimant} THEN 'claimant-mismatch'
  WHEN {record}.expected IS DISTINCT FROM {expected}
    OR {record}.descriptor IS DISTINCT FROM {descriptor} THEN 'conflict'
  ELSE COALESCE({record}.assignment::text, 'rejected')
END"

private def recoverableSchema (scope : RecoverableNamespace) : String :=
  let schemaName := scope.sqlName
  s!"
SELECT pg_advisory_xact_lock(hashtext('{schemaName}.schema'));
CREATE SCHEMA IF NOT EXISTS {schemaName};
CREATE TABLE IF NOT EXISTS {schemaName}.recoverable_requests (
  request_id numeric(20, 0) NOT NULL CHECK (request_id BETWEEN 0 AND 18446744073709551615),
  generation numeric(20, 0) NOT NULL CHECK (generation BETWEEN 0 AND 18446744073709551615),
  state text NOT NULL CHECK (state IN ('unknown', 'pending', 'succeeded', 'failed', 'cancelled')),
  winning_operation numeric(20, 0),
  CHECK (state IN ('unknown', 'pending') OR winning_operation IS NOT NULL),
  CHECK (state <> 'unknown' OR winning_operation IS NULL),
  PRIMARY KEY (request_id, generation)
);
CREATE TABLE IF NOT EXISTS {schemaName}.recoverable_grants (
  request_id numeric(20, 0) NOT NULL,
  generation numeric(20, 0) NOT NULL,
  operation numeric(20, 0) NOT NULL CHECK (operation BETWEEN 0 AND 18446744073709551615),
  claimant numeric(20, 0) NOT NULL CHECK (claimant BETWEEN 0 AND 18446744073709551615),
  expected text,
  descriptor bytea NOT NULL CHECK (octet_length(descriptor) <= 16384),
  assignment numeric CHECK (
    assignment >= 0 AND assignment < 'Infinity'::numeric AND scale(assignment) = 0
  ),
  PRIMARY KEY (request_id, generation, operation),
  UNIQUE (request_id, generation, assignment),
  FOREIGN KEY (request_id, generation)
    REFERENCES {schemaName}.recoverable_requests (request_id, generation)
);

CREATE OR REPLACE FUNCTION {schemaName}.record_grant_request(
  input_request numeric, input_generation numeric, input_operation numeric,
  input_claimant numeric, input_expected text, input_descriptor bytea
) RETURNS text
LANGUAGE plpgsql
AS $grant$
DECLARE
  current_state text;
  current_winner numeric;
  current_assignment numeric;
  recorded_assignment numeric;
  original {schemaName}.recoverable_grants%ROWTYPE;
BEGIN
  -- An operation can be durably refused before reservation. The unknown row
  -- keeps that receipt and provides the same lock as later reservation.
  INSERT INTO {schemaName}.recoverable_requests (request_id, generation, state)
  VALUES (input_request, input_generation, 'unknown')
  ON CONFLICT (request_id, generation) DO NOTHING;

  SELECT state, winning_operation INTO current_state, current_winner
  FROM {schemaName}.recoverable_requests
  WHERE request_id = input_request AND generation = input_generation
  FOR UPDATE;

  SELECT * INTO original
  FROM {schemaName}.recoverable_grants
  WHERE request_id = input_request AND generation = input_generation AND operation = input_operation;

  IF FOUND THEN
    RETURN {classifyGrantReceipt "original" "input_claimant" "input_expected" "input_descriptor"};
  END IF;

  IF current_state = 'pending' THEN
    SELECT assignment INTO current_assignment
    FROM {schemaName}.recoverable_grants
    WHERE request_id = input_request AND generation = input_generation AND operation = current_winner;

    IF current_assignment::text IS NOT DISTINCT FROM input_expected THEN
      recorded_assignment := COALESCE(current_assignment + 1, 0);
    END IF;
  END IF;

  INSERT INTO {schemaName}.recoverable_grants
    (request_id, generation, operation, claimant, expected, descriptor, assignment)
  VALUES
    (input_request, input_generation, input_operation, input_claimant, input_expected, input_descriptor,
     recorded_assignment);

  IF recorded_assignment IS NOT NULL THEN
    UPDATE {schemaName}.recoverable_requests
    SET winning_operation = input_operation
    WHERE request_id = input_request AND generation = input_generation;
  END IF;

  RETURN COALESCE(recorded_assignment::text, 'rejected');
END;
$grant$;

CREATE OR REPLACE FUNCTION {schemaName}.resolve_recoverable_request(
  input_request numeric, input_generation numeric, input_claimant numeric,
  proposed_assignment text, proposed_state text
) RETURNS text
LANGUAGE plpgsql
AS $resolve$
DECLARE
  current_state text;
  current_winner numeric;
  winner {schemaName}.recoverable_grants%ROWTYPE;
BEGIN
  SELECT state, winning_operation INTO current_state, current_winner
  FROM {schemaName}.recoverable_requests
  WHERE request_id = input_request AND generation = input_generation
  FOR UPDATE;

  IF NOT FOUND OR current_state = 'unknown' THEN
    RETURN 'unknown';
  END IF;

  SELECT * INTO winner
  FROM {schemaName}.recoverable_grants
  WHERE request_id = input_request AND generation = input_generation AND operation = current_winner;

  IF NOT FOUND OR proposed_assignment IS NULL OR winner.claimant IS DISTINCT FROM input_claimant
      OR winner.assignment::text IS DISTINCT FROM proposed_assignment THEN
    RETURN 'stale';
  END IF;
  IF current_state = proposed_state THEN
    RETURN 'already-committed';
  END IF;
  IF current_state <> 'pending' THEN
    RETURN 'conflict';
  END IF;

  UPDATE {schemaName}.recoverable_requests
  SET state = proposed_state
  WHERE request_id = input_request AND generation = input_generation;
  RETURN 'committed';
END;
$resolve$;
"

private def transaction (executable : System.FilePath) (command : String)
    (readOnly := false) : IO String :=
  -- Report the result to Lean only after psql acknowledges COMMIT.
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  Sql.run executable #[
    "--no-psqlrc", "--no-password", "--quiet", "--no-align", "--tuples-only",
    "--set", "ON_ERROR_STOP=1",
    "--command", "SET client_min_messages = warning",
    "--command", s!"BEGIN ISOLATION LEVEL READ COMMITTED {access}",
    "--command", "SET LOCAL search_path = pg_catalog, pg_temp; SET LOCAL synchronous_commit = on",
    "--command", command,
    "--command", "COMMIT"
  ] (rejectStderr := true)

private def keyPredicate (key : Key) : String :=
  s!"request_id = {key.request} AND generation = {key.generation}"

private def reserveIn (executable : System.FilePath) (table : String) (key : Key) : IO Unit := do
  let command := s!"INSERT INTO {table} (request_id, generation, state)
    VALUES ({key.request}, {key.generation}, 'pending')
    ON CONFLICT (request_id, generation) DO NOTHING"
  discard <| transaction executable command

private def resolve (executable : System.FilePath) (key : Key) (outcome : Outcome) :
    IO ResolveResult := do
  let command := s!"SELECT hydra_completion.resolve_request(
    {key.request}, {key.generation}, '{Sql.outcomeName outcome}')"
  let result ← transaction executable command
  Sql.parseResolveResult result

private def readFrom (executable : System.FilePath) (table : String) (key : Key) : IO Observation := do
  let command := s!"SELECT COALESCE((
    SELECT state FROM {table} WHERE {keyPredicate key}
  ), 'unknown')"
  let result ← transaction executable command
  Sql.parseObservation result

/-- Initialize the completion schema on the configured PostgreSQL writer and
open a store. A database error leaves the operation outcome unconfirmed. -/
public def openStore (executable : System.FilePath) : IO Store := do
  let _ ← transaction executable schema
  let table := "hydra_completion.requests"
  return {
    reserve := reserveIn executable table
    resolve := resolve executable
    read := readFrom executable table
  }

private def assignGuarded (executable : System.FilePath) (key : Key)
    (expected : Option Authorized.Assignment) : IO (Option Authorized.Assignment) := do
  -- The expectation is a canonical decimal or NULL. Text comparison avoids
  -- casting the caller's value to a bounded database number.
  let expectedSql := Sql.assignmentLiteral expected
  let command := s!"WITH granted AS (
    UPDATE hydra_completion.authorized_requests
    SET assignment = COALESCE(assignment + 1, 0)
    WHERE {keyPredicate key} AND state = 'pending'
      AND assignment::text IS NOT DISTINCT FROM {expectedSql}
    RETURNING assignment
  ) SELECT COALESCE((SELECT assignment::text FROM granted), 'not-granted')"
  let result ← transaction executable command
  if result == "not-granted" then
    return none
  match result.toNat? with
  | some assignment => return some assignment
  | none => throw (IO.userError "unexpected assignment from PostgreSQL")

private def resolveGuarded (executable : System.FilePath) (key : Key)
    (assignment : Authorized.Assignment) (outcome : Outcome) : IO Authorized.ResolveResult := do
  let command := s!"SELECT hydra_completion.resolve_authorized_request(
    {key.request}, {key.generation}, '{assignment}', '{Sql.outcomeName outcome}')"
  Sql.parseAuthorizedResolveResult (← transaction executable command)

/-- Open the guarded schema on the configured PostgreSQL writer. Successful
operations are confirmed after commit. Trusted controllers hold the database
write role, and the calling protocol controls who may request assignment and
binds proposals to their assignments. Assignment allocation uses PostgreSQL's
integer-valued `numeric` range, with overflow reported as an I/O error. A
recovering coordinator must confirm ownership before acting on an uncertain
grant. -/
public def openGuardedStore (executable : System.FilePath) : IO GuardedStore := do
  let _ ← transaction executable guardedSchema
  let table := "hydra_completion.authorized_requests"
  return {
    reserve := reserveIn executable table
    assign := assignGuarded executable
    resolve := resolveGuarded executable
    read := readFrom executable table
  }

private def reserveRecoverable (scope : RecoverableNamespace) (executable : System.FilePath)
    (key : Key) : IO Unit := do
  let command := s!"INSERT INTO {scope.sqlName}.recoverable_requests
    (request_id, generation, state) VALUES ({key.request}, {key.generation}, 'pending')
    ON CONFLICT (request_id, generation) DO UPDATE SET state = 'pending'
    WHERE recoverable_requests.state = 'unknown'"
  discard <| transaction executable command

private def grantRecoverable (executable : System.FilePath) (key : Key)
    (operation : UInt64) (request : GrantRecovery.Request UInt64 String) :
    IO GrantRecovery.Result := do
  let descriptor ← Sql.encodeDispatchDescriptor request.descriptor
  let expectedSql := Sql.assignmentLiteral request.expected
  let command := s!"SELECT hydra_completion.record_grant_request(
    {key.request}, {key.generation}, {operation}, {request.claimant},
    {expectedSql}, decode('{descriptor}', 'hex'))"
  Sql.parseGrantResult (← transaction executable command)

private def winningGrantJoin (scope : RecoverableNamespace) : String := s!"
    JOIN {scope.sqlName}.recoverable_grants AS g
      ON (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)"

private def dispatchRecoverable (executable : System.FilePath) (key : Key) :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) := do
  let command := s!"SELECT COALESCE((
    SELECT concat(g.operation, ':', g.claimant, ':', g.assignment, ':', encode(g.descriptor, 'hex'))
    FROM hydra_completion.recoverable_requests AS r {winningGrantJoin .ordinary}
    WHERE r.request_id = {key.request} AND r.generation = {key.generation} AND r.state = 'pending'
  ), 'none')"
  Sql.parseDispatch (← transaction executable command)

private def resolveRecoverable (scope : RecoverableNamespace) (executable : System.FilePath)
    (key : Key) (claimant : UInt64)
    (assignment : Authorized.Assignment) (outcome : Outcome) : IO Authorized.ResolveResult := do
  let command := s!"SELECT {scope.sqlName}.resolve_recoverable_request(
    {key.request}, {key.generation}, {claimant}, '{assignment}', '{Sql.outcomeName outcome}')"
  Sql.parseAuthorizedResolveResult (← transaction executable command)

/-- Open a separate receipt history on the configured PostgreSQL writer. Trusted
controllers use the database role and bind the claimant before calling it.
Every successful response follows commit. The writer retains grant receipts
for this store's lifetime, and its pending dispatch query takes a known key.
Descriptors can occupy up to 16384 UTF-8 bytes. Assignment allocation is limited
by PostgreSQL's numeric range. -/
public def openRecoverableStore (executable : System.FilePath) : IO RecoverableStore := do
  let _ ← transaction executable (recoverableSchema .ordinary)
  return {
    reserve := reserveRecoverable .ordinary executable
    grant := grantRecoverable executable
    dispatch := dispatchRecoverable executable
    resolve := resolveRecoverable .ordinary executable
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
