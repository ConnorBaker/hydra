module

public import Hydra.Completion.Postgres
public import Hydra.Controller.JobsetRunRegistry
import Hydra.Controller.JobsetRunRegistrySql
import Hydra.Controller.RegistrationSql

/-!
# Jobset run registration in PostgreSQL

Registration compares an existing trigger and inserts a fresh binding under
one transaction scoped to the jobset. A sequence gives fresh invocation
identities across scopes. Readers observe committed bindings in one snapshot.
-/

namespace Hydra.Controller.PostgresJobsetRunRegistry

open JobsetRunRegistry JobsetRunRegistrySql
open RegistrationSql (encodeHex)
open Hydra.Completion.Postgres (Transaction)

private def schema : String := r#"
SELECT pg_advisory_xact_lock(hashtext('hydra_jobset_run_registry.schema'));
CREATE SCHEMA IF NOT EXISTS hydra_jobset_run_registry;
CREATE SEQUENCE IF NOT EXISTS hydra_jobset_run_registry.invocations
  AS bigint MINVALUE 1 NO CYCLE CACHE 1;
CREATE TABLE IF NOT EXISTS hydra_jobset_run_registry.runs (
  invocation bigint PRIMARY KEY CHECK (invocation > 0),
  scope bytea NOT NULL,
  trigger_id bytea NOT NULL,
  submission bytea NOT NULL,
  binding bytea NOT NULL
);
CREATE INDEX IF NOT EXISTS jobset_runs_trigger
  ON hydra_jobset_run_registry.runs (md5(scope), md5(trigger_id));
CREATE INDEX IF NOT EXISTS jobset_runs_latest
  ON hydra_jobset_run_registry.runs (md5(scope), invocation);

CREATE OR REPLACE FUNCTION hydra_jobset_run_registry.register_run(
  input_scope bytea, input_trigger bytea, input_submission bytea, input_binding bytea
) RETURNS text LANGUAGE plpgsql VOLATILE SET search_path = pg_catalog, pg_temp AS $register$
DECLARE
  original hydra_jobset_run_registry.runs%ROWTYPE;
  next_run bigint;
BEGIN
  -- A collision only serializes independent jobsets. All comparisons use the original bytes.
  PERFORM pg_advisory_xact_lock(874258192, hashtext(encode(input_scope, 'hex')));
  SELECT * INTO original FROM hydra_jobset_run_registry.runs
  WHERE md5(scope) = md5(input_scope) AND scope = input_scope
    AND md5(trigger_id) = md5(input_trigger) AND trigger_id = input_trigger;
  IF FOUND THEN
    IF original.submission <> input_submission THEN RETURN 'conflict'; END IF;
    RETURN concat('replayed:', original.invocation, ':', encode(original.submission, 'hex'),
      ':', encode(original.binding, 'hex'));
  END IF;

  BEGIN
    next_run := nextval('hydra_jobset_run_registry.invocations'::regclass);
  EXCEPTION WHEN SQLSTATE '2200H' THEN
    RETURN 'exhausted';
  END;
  INSERT INTO hydra_jobset_run_registry.runs (invocation, scope, trigger_id, submission, binding)
  VALUES (next_run, input_scope, input_trigger, input_submission, input_binding);
  RETURN concat('accepted:', next_run, ':', encode(input_submission, 'hex'), ':', encode(input_binding, 'hex'));
END;
$register$;
"#

private def transaction (executable : System.FilePath) (sql : String) (readOnly := false) : IO String := do
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  let input := s!"SET client_min_messages = warning;
BEGIN ISOLATION LEVEL READ COMMITTED {access};
SET LOCAL search_path = pg_catalog, pg_temp;
SET LOCAL synchronous_commit = on;
{sql}
COMMIT;\n"
  let args := #["--no-psqlrc", "--no-password", "--quiet", "--no-align", "--tuples-only",
    "--set", "ON_ERROR_STOP=1", "--file", "-"]
  let result ← IO.Process.output { cmd := executable.toString, args } (some input)
  unless result.exitCode == 0 && result.stderr.trimAscii.isEmpty do
    throw (IO.userError s!"PostgreSQL jobset run registry operation uncertain (status {result.exitCode})\n{result.stderr}")
  return result.stdout.trimAscii.toString

private def blob (value : ByteArray) : String := s!"decode('{encodeHex value}', 'hex')"

private def equalBytes (column : String) (value : ByteArray) : String :=
  let literal := blob value
  s!"md5({column}) = md5({literal}) AND {column} = {literal}"

private def runColumns := "concat(invocation, ':', encode(submission, 'hex'), ':', encode(binding, 'hex'))"

private def entryColumns := "encode(trigger_id, 'hex') || ':' || " ++ runColumns

private def ensure (execute : Transaction) (scope trigger submission binding : ByteArray) :
    IO (Registration ByteArray ByteArray) := do
  let sql := s!"SELECT hydra_jobset_run_registry.register_run(
    {blob scope}, {blob trigger}, {blob submission}, {blob binding});"
  parseRegistration (← execute sql false)

private def lookup (execute : Transaction) (scope trigger : ByteArray) :
    IO (Option (Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {runColumns} FROM hydra_jobset_run_registry.runs
    WHERE {equalBytes "scope" scope} AND {equalBytes "trigger_id" trigger};"
  parseLookup (← execute sql true)

private def latest (execute : Transaction) (scope : ByteArray) :
    IO (Option (ByteArray × Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {entryColumns} FROM hydra_jobset_run_registry.runs
    WHERE {equalBytes "scope" scope} ORDER BY invocation DESC LIMIT 1;"
  parseLatest (← execute sql true)

private def inventory (execute : Transaction) (scope : ByteArray) :
    IO (Array (ByteArray × Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {entryColumns} FROM hydra_jobset_run_registry.runs
    WHERE {equalBytes "scope" scope} ORDER BY invocation;"
  parseInventory (← execute sql true)

private def page (execute : Transaction) (scope : ByteArray) (after : UInt64) (limit : Nat) :
    IO (Array (ByteArray × Run ByteArray ByteArray)) := do
  if limit == 0 || after ≥ 9223372036854775807 then return #[]
  let sql := s!"SELECT {entryColumns} FROM hydra_jobset_run_registry.runs
    WHERE {equalBytes "scope" scope} AND invocation > {after}
    ORDER BY invocation LIMIT {min limit maxPageSize};"
  parseInventory (← execute sql true)

/-- Open the registry through the configured PostgreSQL transaction port. Registration
returns the receipt after the transaction succeeds. Deployment supplies one
invocation namespace shared with the evaluator journal, appropriately fenced
writers, and the promised write durability and read visibility. The registry
role must be able to initialize and use its schema. -/
public def openWith (execute : Transaction) : IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  unless (← execute schema false).isEmpty do
    throw (IO.userError "invalid schema reply from PostgreSQL jobset run registry")
  return {
    ensure := ensure execute
    lookup := lookup execute
    latest := latest execute
    inventory := inventory execute
    page := page execute
  }

/-- Use the PostgreSQL writer selected by libpq's ambient configuration. -/
public def openRegistry (executable : System.FilePath) : IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openWith (fun sql readOnly => transaction executable sql readOnly)

end Hydra.Controller.PostgresJobsetRunRegistry
