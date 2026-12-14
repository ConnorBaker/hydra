module

public import HydraCompletionPromotion.Coordinator
import HydraCompletionSql.PromotionJson
import HydraSql.Batch

/-!
# PostgreSQL authority gate

Every authoritative transaction takes a shared row lock on its current writer
incarnation before executing any application SQL. Closing the same gate takes
the conflicting update lock and persists the exact promotion request. The
application transaction only returns output after PostgreSQL confirms commit.
-/

namespace Hydra.Completion.Postgres.Gate

open Lean (FromJson ToJson toJson fromJson? Json)
open Hydra.Completion.Promotion

/-- An explicit libpq target. Credentials and transport policy come from the
deployment's libpq configuration. -/
public structure Connection where
  /-- The pinned PostgreSQL CLI executable. -/
  psql : System.FilePath
  /-- A database name or libpq connection string, preferably a service name. -/
  database : String

/-- Execute one batch in one session and expose its result only after psql
confirms every command. Connection, statement and lock failures are uncertain. -/
public def Connection.batch (connection : Connection) (commands : Array String) : IO String := do
  let args := #["--no-psqlrc", "--no-password", "--quiet", "--no-align", "--tuples-only",
    "--set=ON_ERROR_STOP=1", "--dbname", connection.database, "--command",
    "SET client_min_messages = warning; SET statement_timeout = '20s'; SET lock_timeout = '10s'"]
  let args := commands.foldl (fun args command => args.push "--command" |>.push command) args
  let output ← IO.Process.output {
    cmd := connection.psql.toString, args, env := #[("PGCONNECT_TIMEOUT", some "5")] }
  if output.exitCode != 0 || !output.stderr.trimAscii.isEmpty then
    throw (IO.userError s!"PostgreSQL authority operation unobserved: {output.stderr}")
  return output.stdout.trimAscii.toString

private def textLiteral (value : String) : String :=
  s!"pg_catalog.convert_from(pg_catalog.decode('{Hydra.Sql.encodeBlob value.toUTF8}', 'hex'), 'UTF8')"

private def routePredicate (route : Route) : String :=
  s!"writer = {textLiteral route.writer} AND epoch = {route.epoch}"

private def fingerprint (request : Request) : String :=
  textLiteral (toJson request).compress

private def schema : String := r#"
CREATE SCHEMA IF NOT EXISTS hydra_authority_gate;
CREATE TABLE IF NOT EXISTS hydra_authority_gate.routes (
  scope text PRIMARY KEY,
  writer text NOT NULL,
  epoch numeric NOT NULL,
  accepting boolean NOT NULL DEFAULT true,
  fenced_by text,
  cutoff pg_lsn,
  activated_by text,
  activated_cutoff pg_lsn,
  CHECK (fenced_by IS NOT NULL OR cutoff IS NULL)
);
CREATE OR REPLACE FUNCTION hydra_authority_gate.admit(
  wanted_scope text, wanted_writer text, wanted_epoch numeric
) RETURNS void
LANGUAGE plpgsql SECURITY DEFINER
SET search_path = pg_catalog, pg_temp
AS $gate$
BEGIN
  PERFORM 1 FROM hydra_authority_gate.routes
    WHERE scope = wanted_scope AND writer = wanted_writer AND epoch = wanted_epoch
      AND accepting AND fenced_by IS NULL
    FOR SHARE;
  IF NOT FOUND THEN
    RAISE EXCEPTION 'Hydra writer incarnation is closed or stale';
  END IF;
END;
$gate$;
REVOKE ALL ON SCHEMA hydra_authority_gate FROM PUBLIC;
REVOKE ALL ON FUNCTION hydra_authority_gate.admit(text, text, numeric) FROM PUBLIC;
"#

private def beginTxn :=
  "BEGIN ISOLATION LEVEL READ COMMITTED READ WRITE; SET LOCAL search_path = pg_catalog, pg_temp; SET LOCAL synchronous_commit = on"

/-- Install a scope's initial gate. The administrator is responsible for
granting only `USAGE` on its schema and `EXECUTE` on `admit` to applications.
Reprovisioning an advanced or fenced scope is refused. -/
public def provision (connection : Connection) (scope : String) (route : Route)
    (verifyWriter : String) : IO Bool := do
  let scope := textLiteral scope
  let output ← connection.batch #[
    beginTxn, verifyWriter,
    "DO $$ BEGIN PERFORM pg_catalog.pg_advisory_xact_lock(1650657654, 45754901); END $$",
    schema,
    s!"INSERT INTO hydra_authority_gate.routes (scope, writer, epoch)
       VALUES ({scope}, {textLiteral route.writer}, {route.epoch}) ON CONFLICT (scope) DO NOTHING",
    s!"SELECT EXISTS (SELECT 1 FROM hydra_authority_gate.routes
       WHERE scope = {scope} AND {routePredicate route} AND accepting AND fenced_by IS NULL)", "COMMIT"]
  return output == "t"

/-- Acquire the scoped writer fence inside the application transaction.
The transaction holds the share lock until it commits or aborts. -/
public def admissionStatement (scope : String) (route : Route) : String :=
  s!"DO $$ BEGIN PERFORM hydra_authority_gate.admit(
    {textLiteral scope}, {textLiteral route.writer}, {route.epoch}); END $$;"

/-- Execute trusted application SQL for a route observed from the routing
authority. This operation participates in the gate even for reads. The batch
must contain only application statements in this transaction and cannot
commit, change isolation or durability, or bypass admission. -/
public def transaction (connection : Connection) (scope : String) (route : Route)
    (statement : String) : IO String :=
  connection.batch #[beginTxn, admissionStatement scope route, statement, "COMMIT"]

/-- Record and recover the first cutoff after closing this exact incarnation.
The close commits before the cutoff is measured. Later unrelated WAL does not
move an existing cutoff. A different request cannot recast a closed gate. -/
public def close (connection : Connection) (request : Request) (verifyWriter : String) : IO (Option String) := do
  let scope := textLiteral request.scope
  let expected := routePredicate request.expected
  let operation := fingerprint request
  let output ← connection.batch #[
    beginTxn, verifyWriter,
    s!"UPDATE hydra_authority_gate.routes SET accepting = false, fenced_by = {operation}
       WHERE scope = {scope} AND {expected} AND fenced_by IS NULL",
    "COMMIT",
    beginTxn, verifyWriter,
    s!"UPDATE hydra_authority_gate.routes SET cutoff = pg_current_wal_flush_lsn()
       WHERE scope = {scope} AND {expected} AND fenced_by = {operation} AND cutoff IS NULL",
    s!"SELECT cutoff::text FROM hydra_authority_gate.routes
       WHERE scope = {scope} AND {expected} AND fenced_by = {operation}",
    "COMMIT"]
  return if output.isEmpty then none else some output

/-- The locally applied gate state for one exact request. -/
public inductive Applied where
  /-- The old incarnation and its exact durable close have replayed. -/
  | closed
  /-- The exact candidate gate is staged on the new writer. Routing does not
  expose this route until the promotion receipt commits. -/
  | activated
  deriving DecidableEq, Repr

private def stateSQL (request : Request) : String :=
  let operation := fingerprint request
  s!"CASE
       WHEN {routePredicate request.expected} AND fenced_by = {operation} THEN 'closed'
       WHEN {routePredicate request.candidate} AND fenced_by IS NULL
         AND activated_by = {operation} THEN 'activated'
       ELSE 'unrelated' END"

/-- A scalar query for the local marker of the precise request. Use this in
the same server statement as the physical PostgreSQL observation. -/
public def stateQuery (request : Request) : String :=
  s!"(SELECT {stateSQL request} FROM hydra_authority_gate.routes
    WHERE scope = {textLiteral request.scope})"

/-- Observe the cutoff for the exact old close or its staged successor.
The row projection reads an older staged schema without the cutoff column
as an unavailable observation. -/
public def cutoffQuery (request : Request) : String :=
  s!"(SELECT CASE ({stateSQL request})
        WHEN 'closed' THEN cutoff::text
        WHEN 'activated' THEN pg_catalog.to_jsonb(gate) ->> 'activated_cutoff'
        ELSE NULL END
      FROM hydra_authority_gate.routes AS gate
      WHERE scope = {textLiteral request.scope})"

/-- Decode an exact applied marker. Other scope states supply no evidence. -/
public def parseState (output : String) : Option Applied :=
  match output with
  | "closed" => some .closed
  | "activated" => some .activated
  | _ => none

/-- Stage the candidate gate and retain the exact fenced cutoff after applied
coverage has been verified. Admission stays closed until route publication. -/
public def stageCandidate (connection : Connection) (ready : Ready) (verifyWriter : String) : IO Bool := do
  let request := ready.request
  let scope := textLiteral request.scope
  let operation := fingerprint request
  let cut := s!"('0/0'::pg_lsn + {ready.fence.watermark.offset}::numeric)"
  let output ← connection.batch #[
    beginTxn, verifyWriter,
    "ALTER TABLE hydra_authority_gate.routes ADD COLUMN IF NOT EXISTS activated_cutoff pg_lsn",
    s!"UPDATE hydra_authority_gate.routes SET writer = {textLiteral request.candidate.writer},
        epoch = {request.candidate.epoch}, accepting = false,
        fenced_by = NULL, cutoff = NULL, activated_by = {operation}, activated_cutoff = {cut}
       WHERE scope = {scope} AND {routePredicate request.expected} AND fenced_by = {operation}
         AND cutoff = {cut}",
    s!"UPDATE hydra_authority_gate.routes SET activated_cutoff = {cut}
       WHERE scope = {scope} AND {stateSQL request} = 'activated' AND activated_cutoff IS NULL",
    s!"SELECT EXISTS (SELECT 1 FROM hydra_authority_gate.routes WHERE scope = {scope}
       AND {stateSQL request} = 'activated' AND activated_cutoff = {cut})",
    "COMMIT"]
  return output == "t"

/-- Allow application admission after the routing authority has committed
this receipt. A delayed release cannot open an incarnation closed by a
subsequent promotion. Only the promotion administrator calls this operation. -/
public def release (connection : Connection) (promotion : VerifiedPromotion)
    (verifyWriter : String) : IO Bool := do
  let request := promotion.receipt.request
  let cut := s!"('0/0'::pg_lsn + {promotion.ready.fence.watermark.offset}::numeric)"
  let stagedCut := "(pg_catalog.to_jsonb(gate) ->> 'activated_cutoff')::pg_lsn"
  let current := s!"scope = {textLiteral request.scope} AND {routePredicate request.candidate}
    AND fenced_by IS NULL AND activated_by = {fingerprint request}
    AND ({stagedCut} IS NULL OR {stagedCut} = {cut})"
  let output ← connection.batch #[
    beginTxn, verifyWriter,
    s!"UPDATE hydra_authority_gate.routes AS gate SET accepting = true
       WHERE {current} AND NOT accepting",
    s!"SELECT EXISTS (SELECT 1 FROM hydra_authority_gate.routes AS gate WHERE {current} AND accepting)",
    "COMMIT"]
  return output == "t"

end Hydra.Completion.Postgres.Gate
