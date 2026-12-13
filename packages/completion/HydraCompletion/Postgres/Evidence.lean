module

public import HydraCompletion.Postgres.Launch
public import HydraSql.ReservedEvidence
import all HydraCompletion.Postgres
import all HydraCompletion.Postgres.Launch
import all HydraCompletion.ReservedPostgres
import HydraSql.Sql

/-! A separate PostgreSQL reservation pool for evidence-bearing decisions.
Status-only grants and launch permissions do not belong to this history. -/

namespace Hydra.Completion.Postgres.Evidence

open Hydra.Agent.RecoveryPostgres

private def scope : RecoverableNamespace := .reservedEvidence
private def table := scope.sqlName

private structure Adapter where
  lineage : LedgerLineage
  execute : Transaction

private opaque representation : Σ carrier : Type, Adapter ≃ carrier := ⟨Adapter, Equiv.refl _⟩

/-- One pinned evidence authority. Its secondary journals use the same
transaction checks as its reservation and completion operations. -/
public def Pool := representation.1

private def Pool.adapter (pool : Pool) : Adapter := representation.2.symm pool

private def resolve (execute : Transaction) (key : Key) (claimant : UInt64)
    (assignment : Authorized.Assignment) (decision : Evidenced.Decision ByteArray) :
    IO Authorized.ResolveResult := do
  let reference ← match decision with
    | .succeeded bytes => do
      if bytes.size > 16384 then throw (IO.userError "PostgreSQL success reference exceeds 16384 bytes")
      pure s!"decode('{Sql.encodeBlob bytes}', 'hex')"
    | .failed | .cancelled => pure "NULL"
  Sql.parseAuthorizedResolveResult (← execute s!"
    SELECT {table}.resolve_recoverable_request({key.request}, {key.generation}, {claimant},
      '{assignment}', '{Sql.outcomeName decision.status}', {reference})" false)

private def read (execute : Transaction) (key : Key) : IO (Evidenced.Observation ByteArray) := do
  let answer ← execute s!"
    SELECT COALESCE((
      SELECT CASE WHEN state = 'succeeded' THEN state || ':' || encode(success_reference, 'hex')
        ELSE state END FROM {table}.recoverable_requests WHERE {keyPredicate key}
    ), 'unknown')" true
  match answer.splitOn ":" with
  | ["unknown"] => return .unknown
  | ["pending"] => return .pending
  | ["failed"] => return .terminal .failed
  | ["cancelled"] => return .terminal .cancelled
  | ["succeeded", hex] =>
    let some bytes := Sql.decodeBlob hex | throw (IO.userError "invalid PostgreSQL success reference")
    return .terminal (.succeeded bytes)
  | _ => throw (IO.userError "invalid evidenced PostgreSQL observation")

/-- Current assignment, slot and exact terminal reference on this authority.
The caller authenticates the claimant, validates success evidence and
supplies independent physical settlement evidence before releasing a slot. -/
public def Pool.store (pool : Pool) : ReservedEvidenceStore UInt64 UInt64 String ByteArray :=
  let execute := pool.adapter.execute
  {
    lineage := some pool.adapter.lineage
    reserve := reserveRecoverable scope execute
    grant := ReservedPostgres.grant table execute
    lookupGrantReceipt := ReservedPostgres.lookupGrantReceipt table execute
    dispatch := ReservedPostgres.dispatch scope execute
    discover := ReservedPostgres.discover scope execute
    authority := ReservedPostgres.authority table execute
    resolve := resolve execute
    read := read execute
    release := ReservedPostgres.release table execute
    held := ReservedPostgres.held table execute
  }

/-- Provision the immutable pool binding and return its identity in the
same transaction. Every subsequent operation requires a writable primary
and checks that binding and identity inside the selected transaction.
A fixed client must still exclude divergent writable copies of the history.
An explicitly routed client also checks its selected writer epoch. -/
public def openPool (authority : LaunchAuthority) (name : String) (slots : UInt64) : IO Pool := do
  let encoded ← Sql.encodeDispatchDescriptor name
  let (route, provider) ← modeLiterals authority.mode
  let binding := s!"singleton AND name = decode('{encoded}', 'hex') AND slots = {slots}
    AND route_scope IS NOT DISTINCT FROM {route} AND route_authority IS NOT DISTINCT FROM {provider}"
  -- Capture freshness under the schema lock before issuing any DDL. A
  -- partial restore must not rebind existing grants to a new authority.
  let provision := s!"
    DO $provision$ BEGIN
      PERFORM pg_advisory_xact_lock(hashtext('{table}.schema'));
      PERFORM set_config('hydra.new_evidence_pool', (to_regnamespace('{table}') IS NULL)::text, true);
    END $provision$;"
  let configure := s!"
    DO $configure$ BEGIN
      IF current_setting('hydra.new_evidence_pool')::boolean THEN
        ALTER TABLE {table}.slot_pool ADD COLUMN lineage uuid NOT NULL DEFAULT gen_random_uuid();
        ALTER TABLE {table}.slot_pool ADD COLUMN route_scope text;
        ALTER TABLE {table}.slot_pool ADD COLUMN route_authority text;
        INSERT INTO {table}.slot_pool (singleton, name, slots, route_scope, route_authority)
        VALUES (true, decode('{encoded}', 'hex'), {slots}, {route}, {provider});
      END IF;
    END $configure$;
    SELECT encode(uuid_send(lineage), 'hex') FROM {table}.slot_pool WHERE {binding}"
  let identity ← authority.transaction
    (provision ++ recoverableSchema scope ++ ReservedPostgres.schema table ++ configure) false
  unless identity.length == 32 && (Sql.decodeBlob identity).isSome do
    throw (IO.userError "PostgreSQL evidenced pool has a different pool or routing authority")
  let execute : Transaction := fun sql _ => authority.transaction s!"
    DO $pin$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM {table}.slot_pool
        WHERE {binding} AND uuid_send(lineage) = decode('{identity}', 'hex')) THEN
        RAISE EXCEPTION 'PostgreSQL evidenced ledger changed';
      END IF;
    END $pin$;
    {sql}" false
  let lineage : LedgerLineage := ⟨table, identity, discard (execute "SELECT 1" true)⟩
  return representation.2 ⟨lineage, execute⟩

end Hydra.Completion.Postgres.Evidence
