module

public import HydraEvaluationApi.Journal
import HydraSql.Batch
import HydraSqlApi.Batch

/-! An evaluator journal on a PostgreSQL writer. Each mutation locks the
attempt it updates. A page reads the source, report prefix, and terminal marker
from a repeatable-read snapshot. Connections use the configured libpq settings. -/

namespace Hydra.Evaluator.PostgresJournal

open Journal

private def schema : String := r#"
CREATE SCHEMA IF NOT EXISTS hydra_evaluation_journal;
CREATE TABLE IF NOT EXISTS hydra_evaluation_journal.attempts (
  invocation numeric(20, 0) NOT NULL CHECK (invocation BETWEEN 0 AND 18446744073709551615),
  number numeric(20, 0) NOT NULL CHECK (number BETWEEN 0 AND 18446744073709551615),
  source bytea NOT NULL,
  next_ordinal numeric NOT NULL DEFAULT 0
    CHECK (next_ordinal >= 0 AND next_ordinal < 'Infinity'::numeric AND scale(next_ordinal) = 0),
  outcome bytea,
  PRIMARY KEY (invocation, number)
);
-- Only the migration needs an exclusive table lock. Initializers already
-- hold the schema advisory lock. Legacy seals represent ordinary begins.
DO $migration$ BEGIN
  IF NOT EXISTS (
    SELECT FROM pg_attribute WHERE attrelid = 'hydra_evaluation_journal.attempts'::regclass
      AND attname = 'prelaunch' AND NOT attisdropped
  ) THEN
    ALTER TABLE hydra_evaluation_journal.attempts
      ADD COLUMN prelaunch boolean NOT NULL DEFAULT false
      CHECK (NOT prelaunch OR (next_ordinal = 0 AND outcome IS NOT NULL));
  END IF;
END; $migration$;
CREATE TABLE IF NOT EXISTS hydra_evaluation_journal.reports (
  invocation numeric(20, 0) NOT NULL,
  number numeric(20, 0) NOT NULL,
  ordinal numeric NOT NULL CHECK (ordinal >= 0 AND ordinal < 'Infinity'::numeric AND scale(ordinal) = 0),
  report bytea NOT NULL,
  PRIMARY KEY (invocation, number, ordinal),
  FOREIGN KEY (invocation, number) REFERENCES hydra_evaluation_journal.attempts (invocation, number)
);
CREATE OR REPLACE FUNCTION hydra_evaluation_journal.begin_attempt(
  input_invocation numeric, input_number numeric, input_source bytea
) RETURNS text LANGUAGE plpgsql VOLATILE AS $begin$
DECLARE bound_source bytea;
BEGIN
  INSERT INTO hydra_evaluation_journal.attempts (invocation, number, source)
  VALUES (input_invocation, input_number, input_source) ON CONFLICT (invocation, number) DO NOTHING;
  IF FOUND THEN RETURN 'created'; END IF;
  SELECT source INTO STRICT bound_source FROM hydra_evaluation_journal.attempts
  WHERE invocation = input_invocation AND number = input_number FOR UPDATE;
  RETURN CASE WHEN bound_source = input_source THEN 'replayed' ELSE 'conflict' END;
END; $begin$;
CREATE OR REPLACE FUNCTION hydra_evaluation_journal.prelaunch_attempt(
  input_invocation numeric, input_number numeric, input_source bytea, input_outcome bytea
) RETURNS text LANGUAGE plpgsql VOLATILE AS $prelaunch$
DECLARE bound hydra_evaluation_journal.attempts%ROWTYPE;
BEGIN
  -- Compete on the same unique key as begin_attempt. Only a fresh insert
  -- can establish prelaunch provenance.
  INSERT INTO hydra_evaluation_journal.attempts (invocation, number, source, outcome, prelaunch)
  VALUES (input_invocation, input_number, input_source, input_outcome, true)
  ON CONFLICT (invocation, number) DO NOTHING;
  IF FOUND THEN RETURN 'created'; END IF;
  -- A separate READ COMMITTED statement sees a concurrent winner even
  -- if it committed after our INSERT acquired its snapshot.
  SELECT * INTO STRICT bound FROM hydra_evaluation_journal.attempts
  WHERE invocation = input_invocation AND number = input_number FOR UPDATE;
  RETURN CASE
    WHEN bound.source <> input_source THEN 'conflict'
    WHEN NOT bound.prelaunch THEN 'occupied'
    WHEN bound.outcome = input_outcome THEN 'replayed'
    ELSE 'conflict' END;
END; $prelaunch$;
CREATE OR REPLACE FUNCTION hydra_evaluation_journal.append_report(
  input_invocation numeric, input_number numeric, input_ordinal numeric, input_report bytea
) RETURNS text LANGUAGE plpgsql VOLATILE AS $append$
DECLARE current_next numeric; current_outcome bytea; original bytea;
BEGIN
  SELECT next_ordinal, outcome INTO current_next, current_outcome FROM hydra_evaluation_journal.attempts
  WHERE invocation = input_invocation AND number = input_number FOR UPDATE;
  IF NOT FOUND THEN RETURN 'unknown'; END IF;
  IF input_ordinal < current_next THEN
    SELECT report INTO STRICT original FROM hydra_evaluation_journal.reports
    WHERE invocation = input_invocation AND number = input_number AND ordinal = input_ordinal;
    RETURN CASE WHEN original = input_report THEN 'replayed' ELSE 'conflict' END;
  END IF;
  IF current_outcome IS NOT NULL THEN RETURN 'closed'; END IF;
  IF input_ordinal > current_next THEN RETURN 'ahead:' || current_next; END IF;
  INSERT INTO hydra_evaluation_journal.reports (invocation, number, ordinal, report)
  VALUES (input_invocation, input_number, input_ordinal, input_report);
  UPDATE hydra_evaluation_journal.attempts SET next_ordinal = current_next + 1
  WHERE invocation = input_invocation AND number = input_number;
  RETURN 'appended';
END; $append$;
CREATE OR REPLACE FUNCTION hydra_evaluation_journal.append_reports_batch(
  input_invocation numeric, input_number numeric, input_start numeric, input_reports bytea[]
) RETURNS text LANGUAGE plpgsql VOLATILE AS $append_batch$
DECLARE
  current_next numeric;
  current_outcome bytea;
  batch_len integer;
  has_conflict boolean;
BEGIN
  batch_len := coalesce(array_length(input_reports, 1), 0);
  SELECT next_ordinal, outcome INTO current_next, current_outcome FROM hydra_evaluation_journal.attempts
  WHERE invocation = input_invocation AND number = input_number FOR UPDATE;
  IF NOT FOUND THEN RETURN 'unknown'; END IF;
  IF batch_len = 0 THEN
    IF input_start < current_next THEN RETURN 'replayed'; END IF;
    IF current_outcome IS NOT NULL THEN RETURN 'closed'; END IF;
    IF input_start > current_next THEN RETURN 'ahead:' || current_next; END IF;
    RETURN 'appended';
  END IF;
  SELECT EXISTS (
    SELECT 1
    FROM UNNEST(input_reports) WITH ORDINALITY AS u(rep, idx)
    LEFT JOIN hydra_evaluation_journal.reports AS r
      ON r.invocation = input_invocation AND r.number = input_number AND r.ordinal = input_start + u.idx - 1
    WHERE input_start + u.idx - 1 < current_next AND r.report IS DISTINCT FROM u.rep
  ) INTO has_conflict;
  IF has_conflict THEN RETURN 'conflict'; END IF;
  IF input_start + batch_len <= current_next THEN RETURN 'replayed'; END IF;
  IF current_outcome IS NOT NULL THEN RETURN 'closed'; END IF;
  IF input_start > current_next THEN RETURN 'ahead:' || current_next; END IF;
  INSERT INTO hydra_evaluation_journal.reports (invocation, number, ordinal, report)
  SELECT input_invocation, input_number, input_start + u.idx - 1, u.rep
  FROM UNNEST(input_reports) WITH ORDINALITY AS u(rep, idx)
  WHERE input_start + u.idx - 1 >= current_next
  ORDER BY u.idx;
  UPDATE hydra_evaluation_journal.attempts SET next_ordinal = input_start + batch_len
  WHERE invocation = input_invocation AND number = input_number;
  RETURN 'appended';
END; $append_batch$;
CREATE OR REPLACE FUNCTION hydra_evaluation_journal.seal_attempt(
  input_invocation numeric, input_number numeric, input_count numeric, input_outcome bytea
) RETURNS text LANGUAGE plpgsql VOLATILE AS $seal$
DECLARE current_next numeric; current_outcome bytea;
BEGIN
  SELECT next_ordinal, outcome INTO current_next, current_outcome FROM hydra_evaluation_journal.attempts
  WHERE invocation = input_invocation AND number = input_number FOR UPDATE;
  IF NOT FOUND THEN RETURN 'unknown'; END IF;
  IF current_outcome IS NOT NULL THEN
    RETURN CASE WHEN current_next = input_count AND current_outcome = input_outcome
      THEN 'replayed' ELSE 'conflict' END;
  END IF;
  IF input_count <> current_next THEN RETURN 'count-mismatch:' || current_next; END IF;
  UPDATE hydra_evaluation_journal.attempts SET outcome = input_outcome
  WHERE invocation = input_invocation AND number = input_number;
  RETURN 'sealed';
END; $seal$;
"#

private abbrev Execute := String → Bool → IO String

-- Require a reply from *after* COMMIT. A client can exit successfully
-- after premature EOF while the server rolls back the open transaction.
private def execute (client : IO.Process.SpawnArgs) : Execute := fun sql readOnly => do
  let mode := if readOnly then "REPEATABLE READ READ ONLY" else "READ COMMITTED READ WRITE"
  let input := s!"SET client_min_messages = warning; BEGIN ISOLATION LEVEL {mode};
    SET LOCAL search_path = pg_catalog, pg_temp; SET LOCAL synchronous_commit = on;
    {sql}; COMMIT; SELECT 'hydra-journal-committed';\n"
  let args := client.args ++ #["--no-psqlrc", "--no-password", "--quiet", "--no-align",
    "--tuples-only", "--set", "ON_ERROR_STOP=1", "--file", "-"]
  let answer ← Sql.runConfiguredInput {client with args} input (rejectStderr := true)
  let "hydra-journal-committed" :: rows := (answer.splitOn "\n").reverse
    | throw (IO.userError "unconfirmed PostgreSQL evaluation journal transaction")
  return (String.intercalate "\n" rows.reverse).trimAscii.toString

-- Legacy entry points receive only a `psql` path and rely on ambient libpq
-- connection settings. `Hydra.Sql.PostgresFfi.Pool.pooledTransaction` requires
-- an explicit `(serviceFile, service)` and `postgres_ffi.c` scrubs ambient
-- `PGSERVICE`/`PGSERVICEFILE` at load time, so `legacy` remains on `execute`.
-- Protected journals (`Protected.lean`) route through `pooledTransaction`.
private def legacy (executable : System.FilePath) (install := false) : Execute := fun sql ro =>
  let lock := if install then "pg_advisory_xact_lock" else "pg_advisory_xact_lock_shared"
  let missing := if install then "false" else
    "to_regclass('hydra_evaluation_journal.attempts') IS NULL OR to_regclass('hydra_evaluation_journal.reports') IS NULL"
  execute {cmd := executable.toString} s!"
    DO $lock$ BEGIN PERFORM {lock}(hashtext('hydra_evaluation_journal.schema')); END $lock$;
    DO $legacy$ BEGIN
      IF {missing} OR to_regclass('hydra_evaluation_journal.authority') IS NOT NULL THEN
        RAISE EXCEPTION 'protected journal requires an explicit authority';
      END IF;
    END $legacy$;
    {sql}" ro

private def bytea (bytes : ByteArray) : String :=
  s!"decode('{Hydra.Sql.encodeBlob bytes}', 'hex')"

private def parseHex (encoded : String) : IO ByteArray :=
  Hydra.Sql.decodeBlobIO "invalid bytea from PostgreSQL evaluation journal" encoded

private def parseOrdinal (decimal : String) : IO Nat := do
  let some ordinal := decimal.toNat? | throw (IO.userError "invalid PostgreSQL journal ordinal")
  return ordinal

private def attemptWhere (attempt : Attempt) : String :=
  s!"invocation = {attempt.invocation} AND number = {attempt.number}"

private def callAttempt (tx : Execute) (fn : String) (attempt : Attempt) (extra : String) : IO String :=
  tx s!"SELECT hydra_evaluation_journal.{fn}({attempt.invocation}, {attempt.number}, {extra});" false

private def boundedLimit (maxCount : Nat) : IO Nat := do
  if maxCount == 0 then throw (IO.userError "PostgreSQL evaluation page size must be positive")
  return min maxCount 9223372036854775807

private def beginAttempt (tx : Execute) (attempt : Attempt) (source : ByteArray) :
    IO BeginResult := do
  match ← callAttempt tx "begin_attempt" attempt (bytea source) with
  | "created" => return .created | "replayed" => return .replayed | "conflict" => return .conflict
  | _ => throw (IO.userError "invalid begin receipt from PostgreSQL evaluation journal")

private def prelaunchAt (tx : Execute) : Prelaunch ByteArray ByteArray :=
  fun attempt source outcome => do
    match ← callAttempt tx "prelaunch_attempt" attempt s!"{bytea source}, {bytea outcome}" with
    | "created" => return .created | "replayed" => return .replayed
    | "occupied" => return .occupied | "conflict" => return .conflict
    | _ => throw (IO.userError "invalid prelaunch receipt from PostgreSQL evaluation journal")

private def parseAppendReceipt (reply : String) : IO AppendResult := do
  match reply.splitOn ":" with
  | ["appended"] => return .appended | ["replayed"] => return .replayed
  | ["conflict"] => return .conflict | ["unknown"] => return .unknown
  | ["closed"] => return .closed | ["ahead", next] => return .offsetAhead (← parseOrdinal next)
  | _ => throw (IO.userError "invalid append receipt from PostgreSQL evaluation journal")

private def appendReport (tx : Execute) (attempt : Attempt)
    (ordinal : Nat) (report : ByteArray) : IO AppendResult := do
  parseAppendReceipt (← callAttempt tx "append_report" attempt s!"{ordinal}, {bytea report}")

private def appendReportsBatch (tx : Execute) (attempt : Attempt)
    (start : Nat) (reports : Array ByteArray) : IO AppendResult := do
  let elems := String.intercalate ", " (reports.toList.map bytea)
  let arr := if reports.isEmpty then "ARRAY[]::bytea[]" else s!"ARRAY[{elems}]::bytea[]"
  parseAppendReceipt (← callAttempt tx "append_reports_batch" attempt s!"{start}, {arr}")

private def sealAttempt (tx : Execute) (attempt : Attempt)
    (terminal : Terminal ByteArray) : IO SealResult := do
  match (← callAttempt tx "seal_attempt" attempt s!"{terminal.reportCount}, {bytea terminal.outcome}").splitOn ":" with
  | ["sealed"] => return .sealed | ["replayed"] => return .replayed
  | ["conflict"] => return .conflict | ["unknown"] => return .unknown
  | ["count-mismatch", next] => return .countMismatch (← parseOrdinal next)
  | _ => throw (IO.userError "invalid seal receipt from PostgreSQL evaluation journal")

private def parsePageRows (rows : List String) (start expectedCount : Nat) :
    IO (Array (ReportAt ByteArray)) := do
  let invalid := IO.userError "incomplete or invalid report page from PostgreSQL evaluation journal"
  unless rows.length == expectedCount do throw invalid
  let mut reports := #[]
  for row in rows do
    let [ordinal, report] := row.splitOn ":" | throw invalid
    let ordinal ← parseOrdinal ordinal
    unless ordinal == start + reports.size do throw invalid
    reports := reports.push ⟨ordinal, ← parseHex report⟩
  return reports

private def readPage (tx : Execute) (attempt : Attempt) (start maxCount : Nat) :
    IO (ReadResult ByteArray ByteArray ByteArray) := do
  let limit ← boundedLimit maxCount
  let predicate := attemptWhere attempt
  let command := s!"
    SELECT COALESCE((SELECT CASE WHEN {start} > next_ordinal THEN 'ahead:' || next_ordinal
        WHEN outcome IS NULL THEN 'running:' || next_ordinal || ':' || encode(source, 'hex')
        ELSE 'sealed:' || next_ordinal || ':' || encode(source, 'hex') || ':' || encode(outcome, 'hex') END
      FROM hydra_evaluation_journal.attempts WHERE {predicate}), 'unknown');
    SELECT ordinal::text || ':' || encode(report, 'hex') FROM hydra_evaluation_journal.reports
    WHERE {predicate} AND ordinal >= {start} ORDER BY ordinal LIMIT {limit};"
  let invalid := IO.userError "invalid snapshot from PostgreSQL evaluation journal"
  let header :: rows := (← tx command true).splitOn "\n" | throw invalid
  let page (source next : String) (outcome : Option String) := do
    let next ← parseOrdinal next
    unless start ≤ next do throw invalid
    let source ← parseHex source
    let reports ← parsePageRows rows start (min limit (next - start))
    return ReadResult.page ⟨attempt, source, start, reports, ← outcome.mapM fun enc => return ⟨next, ← parseHex enc⟩⟩
  match header.splitOn ":", rows with
  | ["unknown"], [] => return .unknown
  | ["ahead", next], [] => return .offsetAhead (← parseOrdinal next)
  | ["running", next, source], _ => page source next none
  | ["sealed", next, source, outcome], _ => page source next (some outcome)
  | _, _ => throw invalid

private def store (tx : Execute) : Store ByteArray ByteArray ByteArray :=
  ⟨beginAttempt tx, appendReport tx, some (appendReportsBatch tx), sealAttempt tx, ⟨readPage tx⟩⟩

/-- Bind and seal an unused attempt on the same initialized writer as
`openJournal`. An ordinary begin, even followed by an identical zero-report
seal, never grants this receipt. Retry the exact request after an I/O error. -/
public def prelaunch (executable : System.FilePath) : Prelaunch ByteArray ByteArray :=
  prelaunchAt (legacy executable)

/-- Read an initialized journal through the configured authoritative connection. -/
public def reader (executable : System.FilePath) : Reader ByteArray ByteArray ByteArray :=
  ⟨readPage (legacy executable)⟩

/-- Initialize and open the journal on the configured PostgreSQL writer. The
caller authenticates writes and configures durable database storage. Reports
and markers are retained for the lifetime of this journal. A successful write
receipt follows synchronous commit, and a client failure can leave its effect
uncertain. -/
public def openJournal (executable : System.FilePath) : IO (Store ByteArray ByteArray ByteArray) := do
  discard <| legacy executable true schema false
  return store (legacy executable)

end Hydra.Evaluator.PostgresJournal
