module

public import HydraSqlPostgres.Transaction
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraEvaluationApi.Journal
import HydraRegistryStorage.RealizationRegistration

/-! A PostgreSQL registry for attributed realization intents. The database
retains one owned request interval and a durable origin-to-generation binding.
An allocator row serializes registration, and observers take one snapshot of
the bindings independently of assignment and completion. -/

namespace Hydra.Controller.PostgresRealizationRegistration

open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Sql.Postgres (Transaction)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Realization.Registration (Intent Result)

private def schema : String := r#"
SELECT pg_advisory_xact_lock(hashtext('hydra_realization_registration.schema'));
CREATE SCHEMA IF NOT EXISTS hydra_realization_registration;
CREATE TABLE IF NOT EXISTS hydra_realization_registration.allocator (
  singleton boolean PRIMARY KEY CHECK (singleton),
  first_request numeric(20, 0) NOT NULL CHECK (first_request >= 0),
  last_request numeric(20, 0) NOT NULL CHECK (last_request <= 18446744073709551615),
  next_request numeric(20, 0),
  CHECK (first_request <= last_request),
  CHECK (next_request BETWEEN first_request AND last_request)
);
CREATE TABLE IF NOT EXISTS hydra_realization_registration.bindings (
  request_id numeric(20, 0) PRIMARY KEY CHECK (request_id BETWEEN 0 AND 18446744073709551615),
  invocation numeric(20, 0) NOT NULL CHECK (invocation BETWEEN 0 AND 18446744073709551615),
  attempt numeric(20, 0) NOT NULL CHECK (attempt BETWEEN 0 AND 18446744073709551615),
  name bytea NOT NULL,
  selection bytea NOT NULL,
  ordinal text NOT NULL CHECK (ordinal ~ '^(0|[1-9][0-9]*)$'),
  evidence bytea NOT NULL
);
CREATE INDEX IF NOT EXISTS realization_bindings_by_name
  ON hydra_realization_registration.bindings (invocation, attempt, md5(name));

CREATE OR REPLACE FUNCTION hydra_realization_registration.register_intent(
  input_invocation numeric, input_attempt numeric, input_name bytea,
  input_selection bytea, input_ordinal text, input_evidence bytea
) RETURNS text
LANGUAGE plpgsql
SET search_path = pg_catalog, pg_temp
AS $registration$
DECLARE
  allocation hydra_realization_registration.allocator%ROWTYPE;
  binding hydra_realization_registration.bindings%ROWTYPE;
BEGIN
  SELECT * INTO STRICT allocation FROM hydra_realization_registration.allocator
    WHERE singleton FOR UPDATE;

  -- The index narrows candidates. Equality is checked against all origin bytes.
  SELECT * INTO binding FROM hydra_realization_registration.bindings
    WHERE invocation = input_invocation AND attempt = input_attempt
      AND md5(name) = md5(input_name) AND name = input_name AND selection = input_selection;
  IF FOUND THEN
    IF binding.ordinal = input_ordinal AND binding.evidence = input_evidence THEN
      RETURN 'registered:' || binding.request_id;
    END IF;
    RETURN 'conflict';
  END IF;
  IF allocation.next_request IS NULL THEN
    RETURN 'exhausted';
  END IF;

  INSERT INTO hydra_realization_registration.bindings
    (request_id, invocation, attempt, name, selection, ordinal, evidence)
  VALUES (allocation.next_request, input_invocation, input_attempt, input_name,
    input_selection, input_ordinal, input_evidence);
  UPDATE hydra_realization_registration.allocator SET next_request =
    CASE WHEN allocation.next_request < allocation.last_request THEN allocation.next_request + 1 END
    WHERE singleton;
  RETURN 'registered:' || allocation.next_request;
END;
$registration$;
"#

private def transaction (executable : System.FilePath) (command : String)
    (readOnly := false) : IO String := do
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  let input := s!"SET client_min_messages = warning;
BEGIN ISOLATION LEVEL READ COMMITTED {access};
SET LOCAL search_path = pg_catalog, pg_temp;
SET LOCAL synchronous_commit = on;
{command}
COMMIT;\n"
  let args := #["--no-psqlrc", "--no-password", "--quiet", "--no-align", "--tuples-only",
    "--set", "ON_ERROR_STOP=1", "--file", "-"]
  let result ← IO.Process.output {cmd := executable.toString, args} (some input)
  unless result.exitCode == 0 && result.stderr.trimAscii.isEmpty do
    throw (IO.userError s!"PostgreSQL realization registry operation uncertain (status {result.exitCode})\n{result.stderr}")
  return result.stdout.trimAscii.toString

/-- Register through an already initialized, guarded writer. The caller
must check its original source and allocator in this same transaction. -/
public def ensureUsing (execute : Transaction)
    (intent : Intent Attempt (List String) String ByteArray) : IO Result := do
  let origin := intent.origin
  let name := RegistrationSql.encodeName origin.name
  let selection := RegistrationSql.encodeHex origin.selection.toUTF8
  let evidence := RegistrationSql.encodeHex intent.evidence
  let command := s!"SELECT hydra_realization_registration.register_intent(
    {origin.attempt.invocation}, {origin.attempt.number}, decode('{name}', 'hex'),
    decode('{selection}', 'hex'), '{intent.ordinal}', decode('{evidence}', 'hex'));"
  RegistrationSql.decodeResult RegistrationSql.decodeUInt64 (← execute command false)

private def selections := "SELECT concat(invocation, ':', attempt, ':', encode(name, 'hex'), ':',
      encode(selection, 'hex'), ':', ordinal, ':', encode(evidence, 'hex'), ':', request_id)
    FROM hydra_realization_registration.bindings"

private def observe (execute : Transaction) :
    IO (Array (Intent Attempt (List String) String ByteArray × Hydra.Completion.Key)) := do
  RegistrationSql.decodeInventory RegistrationSql.decodeUInt64
    (← execute (selections ++ " ORDER BY request_id;") true)

/-- Recover one immutable selection by its assigned completion key under
the caller's transaction guard. This registry allocates generation zero. -/
public def byKeyUsing (read : String → IO String) (key : Hydra.Completion.Key) :
    IO (Option RealizationHandoff.SelectedIntent) := do
  if key.generation != 0 then return none
  let rows ← RegistrationSql.decodeInventory RegistrationSql.decodeUInt64
    (← read (selections ++ s!" WHERE request_id = {key.request};"))
  if rows.isEmpty then return none
  let #[(intent, found)] := rows | throw (IO.userError "ambiguous realization key")
  unless found == key do throw (IO.userError "unexpected realization key")
  return some intent

/-- Read one attempt in registration order in a single snapshot. The caller
supplies the same history guard as for the original registrations. -/
public def byAttemptUsing (read : String → IO String) (attempt : Attempt) :
    IO (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key)) := do
  RegistrationSql.decodeInventory RegistrationSql.decodeUInt64
    (← read (selections ++ s!" WHERE invocation = {attempt.invocation} AND attempt = {attempt.number}
      ORDER BY request_id;"))

/-- Bound a scan by the last committed request without reading evidence. -/
public def lastRequestUsing (read : String → IO String) : IO (Option UInt64) := do
  let row ← read "SELECT request_id FROM hydra_realization_registration.bindings
    ORDER BY request_id DESC LIMIT 1;"
  if row.isEmpty then return none
  some <$> RegistrationSql.decodeUInt64 row

/-- Read a bounded keyset page under the caller's history checks.
Request zero belongs to the first page. -/
public def pageUsing (read : String → IO String) (after : Option UInt64) (limit : Nat) :
    IO (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key)) := do
  let cursor := after.elim "" fun request => s!" WHERE request_id > {request}"
  RegistrationSql.decodeInventory RegistrationSql.decodeUInt64
    (← read (selections ++ cursor ++ s!" ORDER BY request_id LIMIT {min limit 256};"))

/-- Require the configured allocation interval even for an empty source.
The caller must check the original history in this transaction. -/
public def inRange (read : String → IO String) (first last : UInt64) (sql : String) : IO String :=
  read s!"DO $range$ BEGIN
    PERFORM FROM hydra_realization_registration.allocator
      WHERE singleton AND first_request = {first} AND last_request = {last};
    IF NOT FOUND THEN RAISE EXCEPTION 'changed realization request range'; END IF;
  END $range$; {sql}"

/-- Read the exact bounded suffix for a queue whose zero key is reserved
for the initial anchor. Later evidence is outside this query. -/
public def pageThroughUsing (read : String → IO String) (after through : UInt64) (limit : Nat) :
    IO (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key)) := do
  RegistrationSql.decodeInventory RegistrationSql.decodeUInt64
    (← read (selections ++ s!" WHERE request_id > {after} AND request_id <= {through}
      ORDER BY request_id LIMIT {min limit 256};"))

/-- Open a durable registry through the configured PostgreSQL transaction port. The
inclusive request interval is exclusively owned by this registry in the
associated completion authority and stays fixed when the registry reopens.
The caller supplies canonical selection identities within its policy. The
database writer must supply the promised commit durability. -/
public def openWith (execute : Transaction) (firstRequest lastRequest : UInt64) :
    IO (Registry Attempt (List String) String ByteArray) := do
  unless firstRequest ≤ lastRequest do
    throw (IO.userError "invalid PostgreSQL realization registration request interval")
  let initializeScope := s!"
    INSERT INTO hydra_realization_registration.allocator
      (singleton, first_request, last_request, next_request)
    VALUES (true, {firstRequest}, {lastRequest}, {firstRequest}) ON CONFLICT (singleton) DO NOTHING;
    SELECT concat(first_request, ':', last_request) FROM hydra_realization_registration.allocator
      WHERE singleton;"
  unless (← execute (schema ++ initializeScope) false) == s!"{firstRequest}:{lastRequest}" do
    throw (IO.userError "PostgreSQL realization registry already owns a different request interval")
  return { ensure := ensureUsing execute, observe := observe execute }

/-- Use the PostgreSQL writer selected by libpq's ambient configuration. -/
public def openRegistration (executable : System.FilePath) (firstRequest lastRequest : UInt64) :
    IO (Registry Attempt (List String) String ByteArray) :=
  openWith (fun sql readOnly => transaction executable sql readOnly) firstRequest lastRequest

end Hydra.Controller.PostgresRealizationRegistration
