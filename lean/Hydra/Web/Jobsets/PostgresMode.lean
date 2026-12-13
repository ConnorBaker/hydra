module

public import Hydra.Completion.Postgres
import Hydra.Controller.RegistrationSql

/-! Persist the gateway's admission and completion policy in its PostgreSQL registration
authority. Every gateway sharing the request allocator uses this binding
before interpreting registered work. -/

namespace Hydra.Web.Jobsets.PostgresMode

open Hydra.Completion.Postgres (Transaction)
open Lean (Json toJson)

/-- The same byte comparison guards provisioning and later catalog reads. -/
public def bindingHex (workerRoute : Option ByteArray) (scope : Option String)
    (evaluationPolicy : Option ByteArray) : String :=
  let encode := Hydra.Controller.RegistrationSql.encodeHex
  let binding := encode (workerRoute.getD .empty)
  let completionBinding := scope.elim binding fun name =>
    encode (Json.mkObj [
      ("scope", toJson name), ("workerBinding", toJson binding)]).compress.toUTF8
  evaluationPolicy.elim completionBinding fun policy =>
    encode (Json.mkObj [
      ("completion", toJson completionBinding), ("evaluation", toJson (encode policy))]).compress.toUTF8

/-- Bind the exact gateway policy inside the transaction that provisions its
admission authority. This statement returns no rows and raises on mismatch.
The gateway history tables and any native worker pool must already exist. -/
public def statement (workerRoute : Option ByteArray) (scope : Option String := none)
    (evaluationPolicy : Option ByteArray := none) : String :=
  let mode := if workerRoute.isSome then "native-worker" else "ordinary"
  let binding := bindingHex workerRoute scope evaluationPolicy
  let permitsHistory := if workerRoute.isNone && evaluationPolicy.isNone then "true" else "false"
  let unusedPool := if workerRoute.isSome then
    "AND NOT EXISTS (SELECT 1 FROM hydra_reserved_launch_completion.recoverable_requests)"
    else ""
  s!"
    DO $bind_gateway_mode$
    DECLARE verdict text;
    BEGIN
      PERFORM pg_advisory_xact_lock(hashtext('hydra_web_gateway.completion_mode'));
      CREATE SCHEMA IF NOT EXISTS hydra_web_gateway;
      CREATE TABLE IF NOT EXISTS hydra_web_gateway.completion_mode (
        singleton boolean PRIMARY KEY CHECK (singleton),
        mode text NOT NULL CHECK (mode IN ('ordinary', 'native-worker')),
        binding bytea NOT NULL
      );
      INSERT INTO hydra_web_gateway.completion_mode
      SELECT true, '{mode}', decode('{binding}', 'hex')
      WHERE {permitsHistory} OR (
        NOT EXISTS (SELECT 1 FROM hydra_jobset_run_registry.runs)
        AND NOT EXISTS (SELECT 1 FROM hydra_realization_registration.bindings)
        AND NOT EXISTS (SELECT 1 FROM hydra_completion.authorized_requests)
        {unusedPool})
      ON CONFLICT DO NOTHING;
      verdict := COALESCE((SELECT CASE WHEN mode = '{mode}' AND binding = decode('{binding}', 'hex')
        THEN 'ready' ELSE 'different' END FROM hydra_web_gateway.completion_mode WHERE singleton), 'used');
      IF verdict <> 'ready' THEN
        RAISE EXCEPTION 'the PostgreSQL jobset registry cannot use completion mode %: %', '{mode}', verdict;
      END IF;
    END;
    $bind_gateway_mode$;"

/-- Bind the completion policy of a gateway without a shared evaluation quota. -/
public def bind (execute : Transaction) (workerRoute : Option ByteArray)
    (scope : Option String := none) : IO Unit := do
  discard <| execute (statement workerRoute scope) false

end Hydra.Web.Jobsets.PostgresMode
