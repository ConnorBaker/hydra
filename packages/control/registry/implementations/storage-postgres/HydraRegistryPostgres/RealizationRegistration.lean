module

public import HydraSqlPostgres.Transaction
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraEvaluationApi.Journal
import HydraRegistryStorage.RealizationRegistration
import HydraSqlApi.Reply

/-! A PostgreSQL registry for attributed realization intents. The database
retains one owned request interval and a durable origin-to-generation binding.
An allocator row serializes registration, and observers take one snapshot of
the bindings independently of assignment and completion. -/

namespace Hydra.Controller.PostgresRealizationRegistration

open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Sql.Postgres (Transaction transactionOn)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Realization.Registration (Intent Result)

private def schema : String := r#"
SELECT pg_advisory_xact_lock(hashtext('hydra_realization_registration.schema'));
CREATE SCHEMA IF NOT EXISTS hydra_realization_registration;
CREATE TABLE IF NOT EXISTS hydra_realization_registration.allocator (
  singleton boolean PRIMARY KEY CHECK (singleton),
  first_request numeric(20, 0) NOT NULL CHECK (first_request >= 0),
  last_request numeric(20, 0) NOT NULL CHECK (last_request <= 18446744073709551615),
  next_request numeric(20, 0), CHECK (first_request <= last_request), CHECK (next_request BETWEEN first_request AND last_request));
CREATE TABLE IF NOT EXISTS hydra_realization_registration.bindings (
  request_id numeric(20, 0) PRIMARY KEY CHECK (request_id BETWEEN 0 AND 18446744073709551615),
  invocation numeric(20, 0) NOT NULL CHECK (invocation BETWEEN 0 AND 18446744073709551615),
  attempt numeric(20, 0) NOT NULL CHECK (attempt BETWEEN 0 AND 18446744073709551615),
  name bytea NOT NULL, selection bytea NOT NULL,
  ordinal text NOT NULL CHECK (ordinal ~ '^(0|[1-9][0-9]*)$'), evidence bytea NOT NULL);
CREATE INDEX IF NOT EXISTS realization_bindings_by_name
  ON hydra_realization_registration.bindings (invocation, attempt, md5(name));

CREATE OR REPLACE FUNCTION hydra_realization_registration.register_intent(
  input_invocation numeric, input_attempt numeric, input_name bytea,
  input_selection bytea, input_ordinal text, input_evidence bytea
) RETURNS text LANGUAGE plpgsql SET search_path = pg_catalog, pg_temp AS $registration$
DECLARE
  allocation hydra_realization_registration.allocator%ROWTYPE; binding hydra_realization_registration.bindings%ROWTYPE;
BEGIN
  SELECT * INTO STRICT allocation FROM hydra_realization_registration.allocator WHERE singleton FOR UPDATE;
  -- The index narrows candidates. Equality is checked against all origin bytes.
  SELECT * INTO binding FROM hydra_realization_registration.bindings
    WHERE invocation = input_invocation AND attempt = input_attempt
      AND md5(name) = md5(input_name) AND name = input_name AND selection = input_selection;
  IF FOUND THEN
    IF binding.ordinal = input_ordinal AND binding.evidence = input_evidence THEN RETURN 'registered:' || binding.request_id; END IF;
    RETURN 'conflict';
  END IF;
  IF allocation.next_request IS NULL THEN RETURN 'exhausted'; END IF;
  INSERT INTO hydra_realization_registration.bindings (request_id, invocation, attempt, name, selection, ordinal, evidence)
  VALUES (allocation.next_request, input_invocation, input_attempt, input_name, input_selection, input_ordinal, input_evidence);
  UPDATE hydra_realization_registration.allocator SET next_request =
    CASE WHEN allocation.next_request < allocation.last_request THEN allocation.next_request + 1 END WHERE singleton;
  RETURN 'registered:' || allocation.next_request;
END; $registration$;

CREATE OR REPLACE FUNCTION hydra_realization_registration.register_intents_batch(
  input_invocations numeric[], input_attempts numeric[], input_names bytea[],
  input_selections bytea[], input_ordinals text[], input_evidences bytea[]
) RETURNS SETOF text LANGUAGE plpgsql SET search_path = pg_catalog, pg_temp AS $registration_batch$
DECLARE
  allocation hydra_realization_registration.allocator%ROWTYPE;
  binding hydra_realization_registration.bindings%ROWTYPE;
  n integer;
  i integer;
  assigned numeric;
BEGIN
  n := coalesce(array_length(input_invocations, 1), 0);
  IF n = 0 THEN RETURN; END IF;
  IF coalesce(array_length(input_attempts, 1), 0) <> n
     OR coalesce(array_length(input_names, 1), 0) <> n
     OR coalesce(array_length(input_selections, 1), 0) <> n
     OR coalesce(array_length(input_ordinals, 1), 0) <> n
     OR coalesce(array_length(input_evidences, 1), 0) <> n THEN
    RAISE EXCEPTION 'mismatched realization batch array lengths';
  END IF;
  -- Lock the allocator singleton once for the entire batch.
  SELECT * INTO STRICT allocation FROM hydra_realization_registration.allocator WHERE singleton FOR UPDATE;
  FOR i IN 1..n LOOP
    SELECT * INTO binding FROM hydra_realization_registration.bindings
      WHERE invocation = input_invocations[i] AND attempt = input_attempts[i]
        AND md5(name) = md5(input_names[i]) AND name = input_names[i]
        AND selection = input_selections[i];
    IF FOUND THEN
      IF binding.ordinal = input_ordinals[i] AND binding.evidence = input_evidences[i] THEN
        RETURN NEXT 'registered:' || binding.request_id;
      ELSE
        RETURN NEXT 'conflict';
      END IF;
    ELSIF allocation.next_request IS NULL THEN
      RETURN NEXT 'exhausted';
    ELSE
      assigned := allocation.next_request;
      INSERT INTO hydra_realization_registration.bindings
        (request_id, invocation, attempt, name, selection, ordinal, evidence)
      VALUES (assigned, input_invocations[i], input_attempts[i], input_names[i],
              input_selections[i], input_ordinals[i], input_evidences[i]);
      allocation.next_request :=
        CASE WHEN assigned < allocation.last_request THEN assigned + 1 ELSE NULL END;
      RETURN NEXT 'registered:' || assigned;
    END IF;
  END LOOP;
  UPDATE hydra_realization_registration.allocator SET next_request = allocation.next_request WHERE singleton;
END; $registration_batch$;"#

/-- Register through an already initialized, guarded writer. The caller
must check its original source and allocator in this same transaction. -/
public def ensureUsing (execute : Transaction)
    (intent : Intent Attempt (List String) String ByteArray) : IO Result := do
  let origin := intent.origin
  let command := s!"SELECT hydra_realization_registration.register_intent(
    {origin.attempt.invocation}, {origin.attempt.number}, decode('{RegistrationSql.encodeName origin.name}', 'hex'),
    decode('{RegistrationSql.encodeHex origin.selection.toUTF8}', 'hex'),
    '{intent.ordinal}', decode('{RegistrationSql.encodeHex intent.evidence}', 'hex'));"
  RegistrationSql.decodeResult RegistrationSql.decodeUInt64 (← execute command false)

/-- Register a batch of intents under a single transaction and allocator lock,
returning one `Result` per input intent in positional order. -/
public def ensureBatchUsing (execute : Transaction)
    (intents : Array (Intent Attempt (List String) String ByteArray)) : IO (Array Result) := do
  if intents.isEmpty then return #[]
  let invs := String.intercalate ", " (intents.toList.map fun i => toString i.origin.attempt.invocation)
  let nums := String.intercalate ", " (intents.toList.map fun i => toString i.origin.attempt.number)
  let names := String.intercalate ", " (intents.toList.map fun i =>
    s!"decode('{RegistrationSql.encodeName i.origin.name}', 'hex')")
  let sels := String.intercalate ", " (intents.toList.map fun i =>
    s!"decode('{RegistrationSql.encodeHex i.origin.selection.toUTF8}', 'hex')")
  let ords := String.intercalate ", " (intents.toList.map fun i => s!"'{i.ordinal}'")
  let evs := String.intercalate ", " (intents.toList.map fun i =>
    s!"decode('{RegistrationSql.encodeHex i.evidence}', 'hex')")
  let command := s!"SELECT hydra_realization_registration.register_intents_batch(
    ARRAY[{invs}]::numeric[], ARRAY[{nums}]::numeric[], ARRAY[{names}]::bytea[],
    ARRAY[{sels}]::bytea[], ARRAY[{ords}]::text[], ARRAY[{evs}]::bytea[]);"
  let lines := (← execute command false).splitOn "\n"
  unless lines.length == intents.size do
    throw (IO.userError "unexpected batch registration reply count from PostgreSQL")
  lines.toArray.mapM (RegistrationSql.decodeResult RegistrationSql.decodeUInt64)

private def selections := "SELECT concat(invocation, ':', attempt, ':', encode(name, 'hex'), ':',
      encode(selection, 'hex'), ':', ordinal, ':', encode(evidence, 'hex'), ':', request_id)
    FROM hydra_realization_registration.bindings"

private def observe (execute : Transaction) :
    IO (Array (Intent Attempt (List String) String ByteArray × Hydra.Completion.Key)) := do
  RegistrationSql.decodeInventory RegistrationSql.decodeUInt64
    (← execute (selections ++ " ORDER BY request_id;") true)

private def readSelections (read : String → IO String) (suffix : String) :
    IO (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key)) := do
  RegistrationSql.decodeInventory RegistrationSql.decodeUInt64 (← read (selections ++ suffix))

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
    IO (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key)) :=
  readSelections read s!" WHERE invocation = {attempt.invocation} AND attempt = {attempt.number} ORDER BY request_id;"

/-- Bound a scan by the last committed request without reading evidence. -/
public def lastRequestUsing (read : String → IO String) : IO (Option UInt64) := do
  Hydra.Sql.parseOptionalLine
    (← read "SELECT request_id FROM hydra_realization_registration.bindings ORDER BY request_id DESC LIMIT 1;")
    RegistrationSql.decodeUInt64

/-- Read a bounded keyset page under the caller's history checks.
Request zero belongs to the first page. -/
public def pageUsing (read : String → IO String) (after : Option UInt64) (limit : Nat) :
    IO (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key)) := do
  let cursor := after.elim "" fun request => s!" WHERE request_id > {request}"
  readSelections read (cursor ++ s!" ORDER BY request_id LIMIT {min limit 256};")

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
    IO (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key)) :=
  readSelections read s!" WHERE request_id > {after} AND request_id <= {through} ORDER BY request_id LIMIT {min limit 256};"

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
    SELECT concat(first_request, ':', last_request) FROM hydra_realization_registration.allocator WHERE singleton;"
  unless (← execute (schema ++ initializeScope) false) == s!"{firstRequest}:{lastRequest}" do
    throw (IO.userError "PostgreSQL realization registry already owns a different request interval")
  return {
    ensure := ensureUsing execute
    ensureBatch? := some (ensureBatchUsing execute)
    observe := observe execute
  }

/-- Use the PostgreSQL writer selected by libpq's ambient configuration. -/
public def openRegistration (executable : System.FilePath) (firstRequest lastRequest : UInt64) :
    IO (Registry Attempt (List String) String ByteArray) :=
  openWith (transactionOn { cmd := executable.toString }) firstRequest lastRequest

end Hydra.Controller.PostgresRealizationRegistration
