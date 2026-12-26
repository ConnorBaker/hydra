module

public import HydraCompletionPostgres.Store
public import HydraWorkerRecoveryPostgres.Routing
public import HydraSqlPostgres.Codec
public import HydraFoundation.Hex

/-! Persist the gateway's admission and completion policy in its PostgreSQL registration
authority. Every gateway sharing the request allocator uses this binding
before interpreting registered work. -/

namespace Hydra.Web.Jobsets.PostgresMode

open Hydra.Sql.Postgres (PgHex Transaction)
open Lean (Json toJson)

/-- The same byte comparison guards provisioning and later catalog reads. -/
public def bindingHex (workerRoute : Option ByteArray) (scope : Option String)
    (evaluationPolicy : Option ByteArray) : PgHex :=
  let encode := Hydra.Hex.encode
  let binding := encode (workerRoute.getD .empty)
  let completionBytes := match scope with
    | none => workerRoute.getD .empty
    | some name => (Json.mkObj [
        ("scope", toJson name), ("workerBinding", toJson binding)]).compress.toUTF8
  match evaluationPolicy with
  | none => PgHex.ofBytes completionBytes
  | some policy => PgHex.ofUtf8 (Json.mkObj [
      ("completion", toJson (encode completionBytes)), ("evaluation", toJson (encode policy))]).compress

/-- Validate a 16-byte lowercase hexadecimal ledger identity via `PgHex.parse`. -/
public def parseIdentity (raw : String) : Except String (Hydra.Hex.HexDigest 16) := do
  let parsed ← PgHex.parse raw (some 16)
  if h : Hydra.Hex.isLowerHex 32 parsed.raw = true then
    return ⟨parsed.raw, h⟩
  else
    throw "expected 32 lowercase hex digits (16 bytes)"

/-- The durable route authority identifies the external route database
independently of the current data writer and libpq service names. -/
public def authority (route : Option Hydra.Agent.RecoveryPostgres.Routing.Target) : Option String :=
  route.bind fun r => match r.provider with
    | .postgres _ id _ => some (toJson id).compress
    | .sqlite .. => none

/-- A managed ledger. The stored destination is the canonical policy
of the opened receiving adapter, including its retention directory. -/
public structure Evidence where
  pool : String
  slots : UInt64
  identity : Hydra.Hex.HexDigest 16
  destination : Option String
  scope : Option String
  authority : Option String

private def blob (value : String) : String :=
  Hydra.Sql.Postgres.sqlUtf8Bytes value

public def nullable (text : Option String) : String :=
  text.elim "NULL" Hydra.Sql.Postgres.sqlUtf8Text

-- NULL means publication is still unconfigured. Empty bytes cannot encode
-- a native destination object and permanently select no publication.
private def Evidence.publication (policy : Evidence) : String :=
  blob (policy.destination.getD "")

private def Evidence.ledger (policy : Evidence) : String :=
  s!"p.singleton AND p.name = pg_catalog.decode('ff', 'hex') || {blob policy.pool}
    AND p.slots = {policy.slots}
    AND p.route_scope IS NOT DISTINCT FROM {nullable policy.scope}
    AND p.route_authority IS NOT DISTINCT FROM {nullable policy.authority}
    AND convert_to(encode(uuid_send(p.lineage), 'hex'), 'UTF8') = {blob policy.identity.1}"

/-- Registration and evaluator operations must follow the original managed
history through promotion. The underlying transaction resolves and fences
the selected writer before this check. -/
public def Evidence.transaction (policy : Evidence) (execute : Transaction) : Transaction :=
  fun statement _ => execute s!"
    DO $pin_gateway$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM hydra_reserved_evidenced.slot_pool p WHERE {policy.ledger}) THEN
        RAISE EXCEPTION 'PostgreSQL evidenced gateway ledger changed';
      END IF;
    END $pin_gateway$;
    {statement}" false

/-- Catalog and bootstrap compare the activation against both the original
ledger and the full gateway policy in one snapshot. -/
private def Evidence.pinned (policy : Evidence) (binding : PgHex) : String :=
  s!"EXISTS (SELECT 1 FROM hydra_reserved_evidenced.slot_pool p
    JOIN hydra_reserved_evidenced.worker_scope w USING (singleton, lineage)
    JOIN hydra_reserved_evidenced.publication_policy d USING (singleton)
    WHERE {policy.ledger} AND w.binding = {binding.sqlBytea}
      AND d.binding = {policy.publication})"

/-- Check the exact worker and evaluator policy of the original service. -/
public def Evidence.pins (policy : Evidence) (worker : ByteArray) (evaluation : Option ByteArray) : String :=
  policy.pinned (bindingHex (some worker) policy.scope evaluation)

-- Only the transaction which inserted the gateway policy may create the
-- activation. An existing gateway with a missing scope must fail closed.
private def Evidence.activate (policy : Evidence) (binding : PgHex) : String :=
  s!"
      PERFORM pg_advisory_xact_lock(hashtext('hydra_reserved_evidenced.publications'));
      IF fresh THEN
        CREATE TABLE hydra_reserved_evidenced.worker_scope (
          singleton boolean PRIMARY KEY CHECK (singleton), lineage uuid NOT NULL,
          identity bytea NOT NULL CHECK (octet_length(identity) = 32), binding bytea NOT NULL
        );
        INSERT INTO hydra_reserved_evidenced.worker_scope
        SELECT true, p.lineage, uuid_send(gen_random_uuid()) || uuid_send(gen_random_uuid()),
          {binding.sqlBytea} FROM hydra_reserved_evidenced.slot_pool p WHERE {policy.ledger};
        UPDATE hydra_reserved_evidenced.publication_policy SET binding = {policy.publication}
          WHERE singleton AND binding IS NULL AND NOT EXISTS (SELECT 1 FROM hydra_reserved_evidenced.publications);
        IF NOT FOUND THEN
          RAISE EXCEPTION 'PostgreSQL worker activation requires an unused publication policy';
        END IF;
      END IF;
      IF NOT {policy.pinned binding} THEN
        RAISE EXCEPTION 'PostgreSQL evidenced worker activation differs';
      END IF;"

/-- Bind the exact gateway policy inside the transaction that provisions its
admission authority. This statement returns no rows and raises on mismatch.
The gateway history tables and any native worker pool must already exist. -/
public def statement (workerRoute : Option ByteArray) (scope : Option String := none)
    (evaluationPolicy : Option ByteArray := none) (evidence : Option Evidence := none) : String :=
  let mode := if workerRoute.isSome then "native-worker" else "ordinary"
  let binding := bindingHex workerRoute scope evaluationPolicy
  let permitsHistory := if workerRoute.isNone && evaluationPolicy.isNone then "true" else "false"
  let schema := if evidence.isSome then "hydra_reserved_evidenced" else "hydra_reserved_launch_completion"
  let unusedPool := if workerRoute.isSome then
    s!"AND NOT EXISTS (SELECT 1 FROM {schema}.recoverable_requests)"
    else ""
  s!"
    DO $bind_gateway_mode$
    DECLARE verdict text; fresh boolean;
    BEGIN
      PERFORM pg_advisory_xact_lock(hashtext('hydra_web_gateway.completion_mode'));
      CREATE SCHEMA IF NOT EXISTS hydra_web_gateway;
      CREATE TABLE IF NOT EXISTS hydra_web_gateway.completion_mode (
        singleton boolean PRIMARY KEY CHECK (singleton),
        mode text NOT NULL CHECK (mode IN ('ordinary', 'native-worker')),
        binding bytea NOT NULL
      );
      INSERT INTO hydra_web_gateway.completion_mode
      SELECT true, '{mode}', {binding.sqlBytea}
      WHERE {permitsHistory} OR (
        NOT EXISTS (SELECT 1 FROM hydra_jobset_run_registry.runs)
        AND NOT EXISTS (SELECT 1 FROM hydra_realization_registration.bindings)
        AND NOT EXISTS (SELECT 1 FROM hydra_completion.authorized_requests)
        {unusedPool})
      ON CONFLICT DO NOTHING;
      fresh := FOUND;
      IF fresh AND to_regclass('hydra_reserved_evidenced.worker_scope') IS NOT NULL THEN
        RAISE EXCEPTION 'PostgreSQL worker activation without its original gateway policy';
      END IF;
      verdict := COALESCE((SELECT CASE WHEN mode = '{mode}' AND binding = {binding.sqlBytea}
        THEN 'ready' ELSE 'different' END FROM hydra_web_gateway.completion_mode WHERE singleton), 'used');
      IF verdict <> 'ready' THEN
        RAISE EXCEPTION 'the PostgreSQL jobset registry cannot use completion mode %: %', '{mode}', verdict;
      END IF;
      {evidence.elim "" (·.activate binding)}
    END;
    $bind_gateway_mode$;"

/-- Bind the completion policy of a gateway without a shared evaluation quota. -/
public def bind (execute : Transaction) (workerRoute : Option ByteArray)
    (scope : Option String := none) : IO Unit := do
  discard <| execute (statement workerRoute scope) false

end Hydra.Web.Jobsets.PostgresMode
