module

public import HydraSqlPostgres.Transaction
public import HydraRegistryApi.JobsetRunRegistry
public import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryStorage.JobsetRunRegistry
import HydraSqlApi.Batch
import HydraSqlApi.Identifier
import HydraSqlApi.Reply

/-!
# Jobset run registration in PostgreSQL

Registration compares an existing trigger and inserts a fresh binding under
one transaction scoped to the jobset. A dedicated registry uses a sequence.
A partitioned registry locks its allocation for fresh identities across scopes.
Readers observe committed bindings in one snapshot.
-/

namespace Hydra.Controller.PostgresJobsetRunRegistry

open JobsetRunRegistry JobsetRunRegistrySql
open Hydra.Sql.Postgres (Transaction transactionOn)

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
  -- A collision only serializes independent jobsets. All comparisons use the original bytes.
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
    -- Only fresh registrations need the allocation lock. The following
    -- statement sees the preceding holder's commit at READ COMMITTED.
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

private def blob (value : ByteArray) : String := s!"decode('{Hydra.Sql.encodeBlob value}', 'hex')"

private def equalBytes (column : String) (value : ByteArray) : String :=
  let literal := blob value
  s!"md5({column}) = md5({literal}) AND {column} = {literal}"

private def runColumns := "concat(invocation, ':', encode(submission, 'hex'), ':', encode(binding, 'hex'))"
private def entryColumns := "encode(trigger_id, 'hex') || ':' || " ++ runColumns

private def ensure (execute : Transaction) (expected : String) (scope trigger submission binding : ByteArray) :
    IO (Registration ByteArray ByteArray) := do
  let sql := s!"SELECT hydra_jobset_run_registry.register_run(
    {blob scope}, {blob trigger}, {blob submission}, {blob binding}, {expected});"
  parseRegistration (← execute sql false)

private def lookup (execute : Transaction) (scope trigger : ByteArray) : IO (Option (Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {runColumns} FROM hydra_jobset_run_registry.runs
    WHERE {equalBytes "scope" scope} AND {equalBytes "trigger_id" trigger};"
  parseLookup (← execute sql true)

private def latest (execute : Transaction) (scope : ByteArray) : IO (Option (ByteArray × Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {entryColumns} FROM hydra_jobset_run_registry.runs
    WHERE {equalBytes "scope" scope} ORDER BY invocation DESC LIMIT 1;"
  parseLatest (← execute sql true)

private def inventory (execute : Transaction) (scope : ByteArray) : IO (Array (ByteArray × Run ByteArray ByteArray)) := do
  let sql := s!"SELECT {entryColumns} FROM hydra_jobset_run_registry.runs
    WHERE {equalBytes "scope" scope} ORDER BY invocation;"
  parseInventory (← execute sql true)

private def inventoryScopes (execute : Transaction) (scopes : Array ByteArray) :
    IO (Array (ByteArray × Array (ByteArray × Run ByteArray ByteArray))) := do
  if scopes.isEmpty then return #[]
  let unique := scopes.foldl (init := (#[] : Array ByteArray)) fun acc s =>
    if acc.contains s then acc else acc.push s
  let parts := unique.toList.map fun scope =>
    s!"SELECT {blob scope} AS scope, invocation, {entryColumns} AS entry FROM hydra_jobset_run_registry.runs WHERE {equalBytes "scope" scope}"
  let unionSql := String.intercalate " UNION ALL " parts
  let sql := s!"SELECT encode(scope, 'hex') || ' ' || entry FROM ({unionSql}) batch ORDER BY scope, invocation;"
  let raw ← execute sql true
  let mut grouped : Std.HashMap ByteArray (Array (ByteArray × Run ByteArray ByteArray)) := {}
  if !raw.isEmpty then
    for line in raw.splitOn "\n" do
      let [scopeHex, payload] := line.splitOn " "
        | throw (IO.userError "invalid multi-scope inventory row from PostgreSQL")
      let scope ← Hydra.Sql.decodeBlobIO "invalid scope hex from PostgreSQL" scopeHex
      let parsed ← parseInventory payload
      grouped := grouped.insert scope (grouped.getD scope #[] ++ parsed)
  return scopes.map fun scope => (scope, grouped.getD scope #[])

private def page (execute : Transaction) (scope : ByteArray) (after : UInt64) (limit : Nat) :
    IO (Array (ByteArray × Run ByteArray ByteArray)) := do
  if limit == 0 || after ≥ 9223372036854775807 then return #[]
  let sql := s!"SELECT {entryColumns} FROM hydra_jobset_run_registry.runs
    WHERE {equalBytes "scope" scope} AND invocation > {after}
    ORDER BY invocation LIMIT {min limit maxPageSize};"
  parseInventory (← execute sql true)

-- The schema lock serializes initializers. The table lock also orders the
-- migration against an older writer that does not yet take the shared lock.
private def pin (assignment : Assignment) : String := s!"
DO $pin$ BEGIN
  IF NOT EXISTS (SELECT FROM hydra_jobset_run_registry.allocation) THEN
    LOCK TABLE hydra_jobset_run_registry.runs IN ACCESS EXCLUSIVE MODE;
    IF EXISTS (SELECT FROM hydra_jobset_run_registry.runs) OR (SELECT is_called FROM hydra_jobset_run_registry.invocations) THEN
      RAISE EXCEPTION 'Cannot assign an invocation range to a used registry';
    END IF;
    INSERT INTO hydra_jobset_run_registry.allocation VALUES
      (true, {blob assignment.binding}, {assignment.allocation.first}, {assignment.allocation.last});
    -- No default: a legacy INSERT omitting the allocation cannot bypass the pin.
    ALTER TABLE hydra_jobset_run_registry.runs
      ADD COLUMN allocated boolean NOT NULL REFERENCES hydra_jobset_run_registry.allocation (singleton),
      ADD CHECK (invocation BETWEEN {assignment.allocation.first} AND {assignment.allocation.last});
  END IF;
END; $pin$;"

private def checkAllocation (expected : String) : String :=
  s!"DO $$ BEGIN PERFORM hydra_jobset_run_registry.check_allocation({expected}); END $$;"

private def expectedAllocation (allocation : Option Assignment) : String :=
  (allocation.map fun a => blob a.binding).getD "NULL"

private def readGuarded (read : String → IO String) (allocation : Option Assignment) (sql : String) : IO String :=
  read (checkAllocation (expectedAllocation allocation) ++ sql)

/-- Read only the high water mark of a dedicated scope. The caller
guards the original registration history in each read transaction. -/
public def latestInvocationUsing (read : String → IO String) (scope : ByteArray)
    (allocation : Option Assignment := none) : IO (Option UInt64) := do
  let reply ← readGuarded read allocation
    s!"SELECT invocation FROM hydra_jobset_run_registry.runs WHERE {equalBytes "scope" scope} ORDER BY invocation DESC LIMIT 1;"
  Hydra.Sql.parseOptionalLine reply Hydra.Sql.decodeUInt64

/-- Read the bounded suffix of one dedicated scope without decoding
registrations made above the retained cut. -/
public def pageThroughUsing (read : String → IO String) (scope : ByteArray)
    (after through : UInt64) (limit : Nat) (allocation : Option Assignment := none) :
    IO (Array (ByteArray × Run ByteArray ByteArray)) := do
  parseInventory (← readGuarded read allocation
    s!"SELECT {entryColumns} FROM hydra_jobset_run_registry.runs
      WHERE {equalBytes "scope" scope} AND invocation > {after} AND invocation <= {through}
      ORDER BY invocation LIMIT {min limit maxPageSize};")

/-- Observe a candidate and the least eligible invocation independently
in one statement on a dedicated scope. The inclusive cut must still
exist, so a missing row cannot stand for exhaustion. The caller pins
the original history and compares the witness with the decoded row. -/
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

/-- Recover the exact scope and original launch in a dedicated invocation
namespace. The caller checks the source history in this transaction. -/
public def byInvocationUsing (read : String → IO String) (invocation : UInt64)
    (allocation : Option Assignment := none) :
    IO (Option (ByteArray × Run ByteArray ByteArray)) := do
  let sql := s!"SELECT encode(scope, 'hex') || ':' || {runColumns}
    FROM hydra_jobset_run_registry.runs WHERE invocation = {invocation};"
  parseLatest (← read (checkAllocation (expectedAllocation allocation) ++ sql))

private def openConfigured (execute : Transaction) (allocation : Option Assignment) (bootstrap := true) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) := do
  let expected := (allocation.map fun a => blob a.binding).getD "NULL"
  let verify := checkAllocation expected
  let setup := if bootstrap then schema ++ (allocation.map pin).getD "" else ""
  -- Recovery takes only the shared advisory lock in check_allocation.
  -- Bootstrap installs the schema and any range pin in a writable transaction.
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

/-- Open a dedicated invocation namespace through the PostgreSQL transaction
port. The registry role initializes its schema. Deployment supplies fenced
writers, durable commits, and one retained append-only history. -/
public def openWith (execute : Transaction) : IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openConfigured execute none

/-- Serve a previously installed dedicated namespace. Verify the allocation
without installing tables or substituting a fresh registration history.
The transaction port must authenticate the original writer. -/
public def recoverWith (execute : Transaction) : IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openConfigured execute none false

/-- Pin a checked invocation assignment on an empty registry with an unused
sequence. Reopening requires the original owner and manifest. Independent
registries sharing a journal must use the same assignment with one retained,
append-only history per owner. The transaction port must supply READ COMMITTED
on the fenced writer and acknowledge only after commit. -/
public def openAssigned (execute : Transaction) (assignment : Assignment) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openConfigured execute (some assignment)

/-- A serving listener verifies the installed assignment without
provisioning an empty history on the selected writer. -/
public def recoverAssigned (execute : Transaction) (assignment : Assignment) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openConfigured execute (some assignment) false

/-- An ordinary range has no independent admission policy. -/
public def openWithRange (execute : Transaction) (allocation : Allocation) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openAssigned execute ⟨allocation, none⟩

/-- Use the PostgreSQL writer selected by libpq's ambient configuration. -/
public def openRegistry (executable : System.FilePath) : IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openWith (transactionOn { cmd := executable.toString })

/-- Open a partitioned namespace on the writer selected by libpq. -/
public def openRegistryWithRange (executable : System.FilePath) (allocation : Allocation) :
    IO (Registry ByteArray ByteArray ByteArray ByteArray) :=
  openWithRange (transactionOn { cmd := executable.toString }) allocation

end Hydra.Controller.PostgresJobsetRunRegistry
