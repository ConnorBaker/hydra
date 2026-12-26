module

public import HydraSqlPostgres.Transaction
public import HydraRegistryApi.JobsetRunRegistry
public import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryStorage.JobsetRunRegistry
import HydraSqlApi.Batch
import HydraSqlApi.Identifier
import HydraSqlApi.Reply
import HydraSqlPostgres.Codec

/-! Jobset run registration in PostgreSQL. -/

namespace Hydra.Controller.PostgresJobsetRunRegistry

open JobsetRunRegistry JobsetRunRegistrySql
open Hydra.Sql.Postgres (Transaction)

private def schema : String := r#"
SELECT pg_advisory_xact_lock(hashtext('hydra_jobset_run_registry.schema'));
CREATE SCHEMA IF NOT EXISTS hydra_jobset_run_registry;
CREATE SEQUENCE IF NOT EXISTS hydra_jobset_run_registry.invocations AS bigint MINVALUE 1 NO CYCLE CACHE 1;
CREATE TABLE IF NOT EXISTS hydra_jobset_run_registry.runs (
  invocation bigint PRIMARY KEY CHECK (invocation > 0),
  scope bytea NOT NULL, trigger_id bytea NOT NULL, submission bytea NOT NULL, binding bytea NOT NULL);
CREATE INDEX IF NOT EXISTS jobset_runs_trigger ON hydra_jobset_run_registry.runs (md5(scope), md5(trigger_id));
CREATE INDEX IF NOT EXISTS jobset_runs_latest ON hydra_jobset_run_registry.runs (md5(scope), invocation);
CREATE TABLE IF NOT EXISTS hydra_jobset_run_registry.allocation (
  singleton boolean PRIMARY KEY CHECK (singleton), manifest bytea NOT NULL,
  lower_bound bigint NOT NULL CHECK (lower_bound > 0), upper_bound bigint NOT NULL CHECK (upper_bound >= lower_bound));

CREATE OR REPLACE FUNCTION hydra_jobset_run_registry.check_allocation(expected bytea)
RETURNS void LANGUAGE plpgsql VOLATILE SET search_path = pg_catalog, pg_temp AS $guard$
BEGIN
  -- A previously opened dedicated handle cannot race the first range pin.
  PERFORM pg_advisory_xact_lock_shared(hashtext('hydra_jobset_run_registry.schema'));
  IF (SELECT manifest FROM hydra_jobset_run_registry.allocation) IS DISTINCT FROM expected THEN
    RAISE EXCEPTION 'Jobset registry invocation assignment differs';
  END IF;
END; $guard$;

CREATE OR REPLACE FUNCTION hydra_jobset_run_registry.register_run(
  input_scope bytea, input_trigger bytea, input_submission bytea, input_binding bytea, expected bytea
) RETURNS text LANGUAGE plpgsql VOLATILE SET search_path = pg_catalog, pg_temp AS $register$
DECLARE
  original hydra_jobset_run_registry.runs%ROWTYPE; next_run bigint; assigned hydra_jobset_run_registry.allocation%ROWTYPE;
BEGIN
  PERFORM hydra_jobset_run_registry.check_allocation(expected);
  PERFORM pg_advisory_xact_lock(874258192, hashtext(encode(input_scope, 'hex')));
  SELECT * INTO original FROM hydra_jobset_run_registry.runs
  WHERE md5(scope) = md5(input_scope) AND scope = input_scope
    AND md5(trigger_id) = md5(input_trigger) AND trigger_id = input_trigger;
  IF FOUND THEN
    IF original.submission <> input_submission THEN RETURN 'conflict'; END IF;
    RETURN concat('replayed:', original.invocation, ':', encode(original.submission, 'hex'), ':', encode(original.binding, 'hex'));
  END IF;
  IF expected IS NULL THEN
    BEGIN next_run := nextval('hydra_jobset_run_registry.invocations'::regclass);
    EXCEPTION WHEN SQLSTATE '2200H' THEN RETURN 'exhausted'; END;
    INSERT INTO hydra_jobset_run_registry.runs (invocation, scope, trigger_id, submission, binding)
    VALUES (next_run, input_scope, input_trigger, input_submission, input_binding);
  ELSE
    SELECT * INTO STRICT assigned FROM hydra_jobset_run_registry.allocation FOR UPDATE;
    SELECT max(invocation) INTO next_run FROM hydra_jobset_run_registry.runs;
    IF next_run >= assigned.upper_bound THEN RETURN 'exhausted'; END IF;
    next_run := COALESCE(next_run + 1, assigned.lower_bound);
    INSERT INTO hydra_jobset_run_registry.runs (invocation, scope, trigger_id, submission, binding, allocated)
    VALUES (next_run, input_scope, input_trigger, input_submission, input_binding, true);
  END IF;
  RETURN concat('accepted:', next_run, ':', encode(input_submission, 'hex'), ':', encode(input_binding, 'hex'));
END; $register$;

CREATE OR REPLACE FUNCTION hydra_jobset_run_registry.register_run(
  input_scope bytea, input_trigger bytea, input_submission bytea, input_binding bytea
) RETURNS text LANGUAGE sql VOLATILE AS $legacy$
  SELECT hydra_jobset_run_registry.register_run($1, $2, $3, $4, NULL);
$legacy$;
"#

private def blob (value : ByteArray) : String := Hydra.Sql.Postgres.sqlBytes value

private def equalBytes (column : String) (value : ByteArray) : String :=
  let literal := blob value
  s!"md5({column}) = md5({literal}) AND {column} = {literal}"

private def runColumns := "concat(invocation, ':', encode(submission, 'hex'), ':', encode(binding, 'hex'))"
private def entryColumns := "encode(trigger_id, 'hex') || ':' || " ++ runColumns

private def dialect : RegistrySqlDialect where
  engine := "PostgreSQL"
  table := "hydra_jobset_run_registry.runs"
  triggerCol := "trigger_id"
  blob := blob
  equalBytes := equalBytes
  runColumns := runColumns
  entryColumns := entryColumns
  scopeHexExpr := "encode(scope, 'hex')"
  unionAlias := "batch"
  unionScopeOrder := "scope"
  unionScopeSelect := fun scope => s!"{blob scope} AS scope"

private def ensure (execute : Transaction) (expected : String) (scope trigger submission binding : ByteArray) :
    IO (Registration ByteArray ByteArray) := do
  let sql := s!"SELECT hydra_jobset_run_registry.register_run(
    {blob scope}, {blob trigger}, {blob submission}, {blob binding}, {expected});"
  parseRegistration (← execute sql false)

private def pin (assignment : Assignment) : String := s!"
DO $pin$ BEGIN
  IF NOT EXISTS (SELECT FROM hydra_jobset_run_registry.allocation) THEN
    LOCK TABLE hydra_jobset_run_registry.runs IN ACCESS EXCLUSIVE MODE;
    IF EXISTS (SELECT FROM hydra_jobset_run_registry.runs) OR (SELECT is_called FROM hydra_jobset_run_registry.invocations) THEN
      RAISE EXCEPTION 'Cannot assign an invocation range to a used registry';
    END IF;
    INSERT INTO hydra_jobset_run_registry.allocation VALUES
      (true, {blob assignment.binding}, {assignment.allocation.first}, {assignment.allocation.last});
    ALTER TABLE hydra_jobset_run_registry.runs
      ADD COLUMN allocated boolean NOT NULL REFERENCES hydra_jobset_run_registry.allocation (singleton),
      ADD CHECK (invocation BETWEEN {assignment.allocation.first} AND {assignment.allocation.last});
  END IF;
END; $pin$;"

private def checkAllocation (expected : String) : String :=
  s!"DO $$ BEGIN PERFORM hydra_jobset_run_registry.check_allocation({expected}); END $$;"

private def expectedAllocation (allocation : Option Assignment) : String :=
  (allocation.map fun a => blob a.binding).getD "NULL"

private def readGuarded (read : String → IO String) (allocation : Option Assignment) : String → IO String :=
  fun sql => read (checkAllocation (expectedAllocation allocation) ++ sql)

/-- Read only the high water mark of a dedicated scope. -/
public def latestInvocationUsing (read : String → IO String) (scope : ByteArray)
    (allocation : Option Assignment := none) : IO (Option UInt64) :=
  dialect.latestInvocationUsing (readGuarded read allocation) scope

/-- Read the bounded suffix of one dedicated scope without decoding registrations above `through`. -/
public def pageThroughUsing (read : String → IO String) (scope : ByteArray)
    (after through : UInt64) (limit : Nat) (allocation : Option Assignment := none) :
    IO (Array (ByteArray × Run ByteArray ByteArray)) :=
  dialect.pageThroughUsing (readGuarded read allocation) scope after through limit

/-- Observe a candidate and the least eligible invocation independently in one statement. -/
public def firstThroughUsing (read : String → IO String) (scope : ByteArray)
    (after through : UInt64) (allocation : Option Assignment := none) :
    IO (UInt64 × Array (ByteArray × Run ByteArray ByteArray)) := do
  let table := "hydra_jobset_run_registry.runs"
  let exactScope := equalBytes "scope" scope
  let eligible := s!"{exactScope} AND invocation > {after} AND invocation <= {through}"
  let sql := s!"SELECT (SELECT min(invocation) FROM {table} WHERE {eligible})::text || '|' || candidate.payload
    FROM (SELECT {entryColumns} AS payload FROM {table} WHERE {eligible} ORDER BY invocation LIMIT 1) candidate
    WHERE EXISTS (SELECT FROM {table} WHERE {exactScope} AND invocation = {through})
      AND ({after} = 0 OR EXISTS (SELECT FROM {table} WHERE {exactScope} AND invocation = {after}));"
  let [least, payload] := (← readGuarded read allocation sql).splitOn "|"
    | throw (IO.userError "missing scheduled registration witness")
  return (← Hydra.Sql.decodeUInt64 least, ← parseInventory payload)

/-- Recover the exact scope and original launch in a dedicated invocation namespace. -/
public def byInvocationUsing (read : String → IO String) (invocation : UInt64)
    (allocation : Option Assignment := none) :
    IO (Option (ByteArray × Run ByteArray ByteArray)) :=
  dialect.byInvocationUsing (readGuarded read allocation) invocation

private def lookup (execute : Transaction) (scope trigger : ByteArray) : IO (Option (Run ByteArray ByteArray)) := do
  parseLookup (← execute (dialect.lookupSql scope trigger) true)
private def latest (execute : Transaction) (scope : ByteArray) :=
  dialect.scopeReadUsing (execute · true) parseLatest scope "ORDER BY invocation DESC LIMIT 1"
private def inventory (execute : Transaction) (scope : ByteArray) :=
  dialect.scopeReadUsing (execute · true) parseInventory scope "ORDER BY invocation"
private def inventoryScopes (execute : Transaction) (scopes : Array ByteArray) :=
  dialect.inventoryScopesUsing (execute · true) scopes
private def page (execute : Transaction) (scope : ByteArray) (after : UInt64) (limit : Nat) :=
  if limit == 0 || after ≥ JobsetRunRegistrySql.maxSignedInvocation then return #[]
  else dialect.scopeReadUsing (execute · true) parseInventory scope
    s!"AND invocation > {after} ORDER BY invocation LIMIT {min limit maxPageSize}"

private def openConfigured (execute : Transaction) (allocation : Option Assignment) (bootstrap := true) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  let expected := expectedAllocation allocation
  let verify := checkAllocation expected
  let setup := if bootstrap then schema ++ (allocation.map pin).getD "" else ""
  unless (← execute (setup ++ verify) (!bootstrap)).isEmpty do
    throw (IO.userError "invalid schema reply from PostgreSQL jobset run registry")
  let checked : Transaction := fun sql readOnly => execute (verify ++ sql) readOnly
  return {
    ensure := ensure execute expected
    lookup := lookup checked
    latest := latest checked
    inventory := inventory checked
    inventoryScopes? := some (inventoryScopes checked)
    pageCeiling := some ⟨maxPageSize, by decide⟩
    page := page checked
  }

/-- Open a dedicated invocation namespace through the PostgreSQL transaction port. -/
public def openWith (execute : Transaction) : IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openConfigured execute none

/-- Serve a previously installed dedicated namespace without installing tables. -/
public def recoverWith (execute : Transaction) : IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openConfigured execute none false

/-- Pin a checked invocation assignment on an empty registry with an unused sequence. -/
public def openAssigned (execute : Transaction) (assignment : Assignment) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openConfigured execute (some assignment)

/-- Verify the installed assignment without provisioning an empty history. -/
public def recoverAssigned (execute : Transaction) (assignment : Assignment) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openConfigured execute (some assignment) false

/-- An ordinary range has no independent admission policy. -/
public def openWithRange (execute : Transaction) (allocation : Allocation) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openAssigned execute ⟨allocation, none⟩

end Hydra.Controller.PostgresJobsetRunRegistry
