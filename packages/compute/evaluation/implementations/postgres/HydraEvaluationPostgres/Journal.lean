module

public import HydraEvaluationApi.Journal
public import HydraSqlApi.Session
public import HydraSqlPostgres.Codec
public import HydraSqlPostgres.Transaction
import HydraSqlApi.Batch

/-! An evaluator journal on a PostgreSQL writer. Each mutation locks the
attempt it updates. A page reads the source, report prefix, and terminal marker
from a repeatable-read snapshot.

`Protected` uses the pure Lean interactive `Hydra.Sql.Session` mutation helpers
(`beginAttemptConn`, `prelaunchAttemptConn`, `appendReportConn`,
`appendReportsBatchConn`, `sealAttemptConn`) under `SELECT ... FOR UPDATE` with
binary `bytea` bind parameters when connected via the persistent `libpq` pool.
The five PL/pgSQL functions in `schema` remain only as a thin fallback for
raw-`Transaction` callers without a `pg_service.conf` (`openWith`,
`prelaunchWith` — e.g. `nixos-tests/CompletionHistory.lean`,
`lean-tests/compute/PostgresPrelaunch.lean`, and
`lean-tests/gateways/SealedMultiPageRecovery.lean`) and custom `psql` wrapper scripts. -/

namespace Hydra.Evaluator.PostgresJournal

open Journal
open Hydra.Sql (ConnTx SqlParam)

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
  INSERT INTO hydra_evaluation_journal.attempts (invocation, number, source, outcome, prelaunch)
  VALUES (input_invocation, input_number, input_source, input_outcome, true)
  ON CONFLICT (invocation, number) DO NOTHING;
  IF FOUND THEN RETURN 'created'; END IF;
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

private abbrev Execute := Hydra.Sql.Postgres.Transaction

private def requireInitialized (install : Bool) : String :=
  if install then
    Hydra.Sql.Postgres.withSchemaLockSql "hydra_evaluation_journal.schema" s!"
      IF to_regclass('hydra_evaluation_journal.authority') IS NOT NULL THEN
        RAISE EXCEPTION 'protected journal requires an explicit authority';
      END IF;"
  else
    "DO $lock$ BEGIN PERFORM pg_advisory_xact_lock_shared(pg_catalog.hashtext('hydra_evaluation_journal.schema')); END $lock$;
    DO $legacy$ BEGIN
      IF to_regclass('hydra_evaluation_journal.attempts') IS NULL
          OR to_regclass('hydra_evaluation_journal.reports') IS NULL
          OR to_regclass('hydra_evaluation_journal.authority') IS NOT NULL THEN
        RAISE EXCEPTION 'protected journal requires an explicit authority';
      END IF;
    END $legacy$;"

private def guardedTx (tx : Execute) (install := false) : Execute := fun sql ro =>
  tx s!"{requireInitialized install}\n{sql}" ro

private def bytea (bytes : ByteArray) : String :=
  Hydra.Sql.Postgres.sqlBytes bytes

private def parseHexPure (encoded : String) : Except String ByteArray :=
  Hydra.Sql.decodeBlobPure "invalid bytea from PostgreSQL evaluation journal" encoded

private def parseHex (encoded : String) : IO ByteArray :=
  IO.ofExcept (parseHexPure encoded)

private def parseOrdinalPure (decimal : String) : Except String Nat :=
  Hydra.Sql.parseNat "invalid PostgreSQL journal ordinal" decimal

private def parseOrdinal (decimal : String) : IO Nat :=
  IO.ofExcept (parseOrdinalPure decimal)

private def attemptWhere (attempt : Attempt) : String :=
  s!"invocation = {attempt.invocation} AND number = {attempt.number}"

private def attemptParams (attempt : Attempt) : Array SqlParam :=
  #[.text (toString attempt.invocation), .text (toString attempt.number)]

private def lockAttemptRow (tx : ConnTx) (attempt : Attempt) :
    IO (Option (Nat × Option ByteArray)) := do
  let some row ← tx.queryOneRow?
    "SELECT next_ordinal::text, encode(outcome, 'hex')
     FROM hydra_evaluation_journal.attempts
     WHERE invocation = $1::numeric AND number = $2::numeric FOR UPDATE"
    (attemptParams attempt) | return none
  let some (some nextStr) := row[0]?
    | throw (IO.userError "missing next_ordinal in PostgreSQL evaluation journal")
  let next ← parseOrdinal nextStr
  let outcome ← match row[1]? with
    | some (some hex) => some <$> parseHex hex
    | _ => pure none
  return some (next, outcome)

/-- Pure Lean `begin_attempt` executed interactively inside `tx` with binary
`bytea` parameter binding. -/
private def beginAttemptConn (tx : ConnTx) (attempt : Attempt) (source : ByteArray) :
    IO BeginResult := do
  let inserted ← tx.queryOneRow?
    "INSERT INTO hydra_evaluation_journal.attempts (invocation, number, source)
     VALUES ($1::numeric, $2::numeric, $3)
     ON CONFLICT (invocation, number) DO NOTHING RETURNING 1"
    (attemptParams attempt ++ #[.bytes source])
  if inserted.isSome then return .created
  let some row ← tx.queryOneRow?
    "SELECT encode(source, 'hex') FROM hydra_evaluation_journal.attempts
     WHERE invocation = $1::numeric AND number = $2::numeric FOR UPDATE"
    (attemptParams attempt)
    | throw (IO.userError "missing attempt row after conflict in PostgreSQL evaluation journal")
  let some (some hex) := row[0]?
    | throw (IO.userError "missing source in PostgreSQL evaluation journal")
  return if (← parseHex hex) == source then .replayed else .conflict

/-- Pure Lean `prelaunch_attempt` executed interactively inside `tx` with binary
`bytea` parameter binding. -/
private def prelaunchAttemptConn (tx : ConnTx) (attempt : Attempt)
    (source outcome : ByteArray) : IO PrelaunchResult := do
  let inserted ← tx.queryOneRow?
    "INSERT INTO hydra_evaluation_journal.attempts (invocation, number, source, outcome, prelaunch)
     VALUES ($1::numeric, $2::numeric, $3, $4, true)
     ON CONFLICT (invocation, number) DO NOTHING RETURNING 1"
    (attemptParams attempt ++ #[.bytes source, .bytes outcome])
  if inserted.isSome then return .created
  let some row ← tx.queryOneRow?
    "SELECT encode(source, 'hex'), prelaunch, encode(outcome, 'hex')
     FROM hydra_evaluation_journal.attempts
     WHERE invocation = $1::numeric AND number = $2::numeric FOR UPDATE"
    (attemptParams attempt)
    | throw (IO.userError "missing attempt row after prelaunch conflict")
  let (some (some srcHex), some (some preStr)) := (row[0]?, row[1]?)
    | throw (IO.userError "invalid prelaunch row in PostgreSQL evaluation journal")
  if (← parseHex srcHex) != source then return .conflict
  if preStr != "t" && preStr != "true" then return .occupied
  match row[2]? with
  | some (some outHex) => return if (← parseHex outHex) == outcome then .replayed else .conflict
  | _ => return .conflict

/-- Pure Lean `append_report` executed interactively inside `tx` under
`SELECT ... FOR UPDATE` with binary `bytea` parameter binding. -/
private def appendReportConn (tx : ConnTx) (attempt : Attempt)
    (ordinal : Nat) (report : ByteArray) : IO AppendResult := do
  let some (currentNext, currentOutcome) ← lockAttemptRow tx attempt | return .unknown
  if ordinal < currentNext then
    let some row ← tx.queryOneRow?
      "SELECT encode(report, 'hex') FROM hydra_evaluation_journal.reports
       WHERE invocation = $1::numeric AND number = $2::numeric AND ordinal = $3::numeric"
      (attemptParams attempt ++ #[.text (toString ordinal)])
      | throw (IO.userError "missing committed report in PostgreSQL evaluation journal")
    let some (some hex) := row[0]?
      | throw (IO.userError "invalid committed report in PostgreSQL evaluation journal")
    return if (← parseHex hex) == report then .replayed else .conflict
  if currentOutcome.isSome then return .closed
  if ordinal > currentNext then return .offsetAhead currentNext
  tx.execParams
    "INSERT INTO hydra_evaluation_journal.reports (invocation, number, ordinal, report)
     VALUES ($1::numeric, $2::numeric, $3::numeric, $4)"
    (attemptParams attempt ++ #[.text (toString ordinal), .bytes report])
  tx.execParams
    "UPDATE hydra_evaluation_journal.attempts SET next_ordinal = $3::numeric
     WHERE invocation = $1::numeric AND number = $2::numeric"
    (attemptParams attempt ++ #[.text (toString (currentNext + 1))])
  return .appended

/-- Pure Lean `append_reports_batch` executed interactively inside `tx` under
`SELECT ... FOR UPDATE` with binary `bytea` parameter binding. -/
private def appendReportsBatchConn (tx : ConnTx) (attempt : Attempt)
    (start : Nat) (reports : Array ByteArray) : IO AppendResult := do
  let some (currentNext, currentOutcome) ← lockAttemptRow tx attempt | return .unknown
  if reports.isEmpty then
    if start < currentNext then return .replayed
    if currentOutcome.isSome then return .closed
    if start > currentNext then return .offsetAhead currentNext
    return .appended
  let endOrd := start + reports.size
  if start < currentNext then
    let overlapEnd := min endOrd currentNext
    let rows ← tx.queryCells
      "SELECT ordinal::text, encode(report, 'hex') FROM hydra_evaluation_journal.reports
       WHERE invocation = $1::numeric AND number = $2::numeric
         AND ordinal >= $3::numeric AND ordinal < $4::numeric
       ORDER BY ordinal"
      (attemptParams attempt ++ #[.text (toString start), .text (toString overlapEnd)])
    if rows.size != overlapEnd - start then return .conflict
    for idx in [:rows.size] do
      let some row := rows[idx]? | return .conflict
      let (some (some ordStr), some (some hex)) := (row[0]?, row[1]?)
        | return .conflict
      let ord ← parseOrdinal ordStr
      if ord != start + idx then return .conflict
      let some expected := reports[idx]? | return .conflict
      if (← parseHex hex) != expected then return .conflict
  if endOrd ≤ currentNext then return .replayed
  if currentOutcome.isSome then return .closed
  if start > currentNext then return .offsetAhead currentNext
  for idx in [currentNext - start : reports.size] do
    let some rep := reports[idx]? | continue
    tx.execParams
      "INSERT INTO hydra_evaluation_journal.reports (invocation, number, ordinal, report)
       VALUES ($1::numeric, $2::numeric, $3::numeric, $4)"
      (attemptParams attempt ++ #[.text (toString (start + idx)), .bytes rep])
  tx.execParams
    "UPDATE hydra_evaluation_journal.attempts SET next_ordinal = $3::numeric
     WHERE invocation = $1::numeric AND number = $2::numeric"
    (attemptParams attempt ++ #[.text (toString endOrd)])
  return .appended

/-- Pure Lean `seal_attempt` executed interactively inside `tx` under
`SELECT ... FOR UPDATE` with binary `bytea` parameter binding. -/
private def sealAttemptConn (tx : ConnTx) (attempt : Attempt)
    (terminal : Terminal ByteArray) : IO SealResult := do
  let some (currentNext, currentOutcome) ← lockAttemptRow tx attempt | return .unknown
  if let some existing := currentOutcome then
    return if currentNext == terminal.reportCount && existing == terminal.outcome
      then .replayed else .conflict
  if terminal.reportCount != currentNext then return .countMismatch currentNext
  tx.execParams
    "UPDATE hydra_evaluation_journal.attempts SET outcome = $3
     WHERE invocation = $1::numeric AND number = $2::numeric"
    (attemptParams attempt ++ #[.bytes terminal.outcome])
  return .sealed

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

private def parseAppendReceipt (reply : String) : IO AppendResult :=
  IO.ofExcept <| (Journal.parseAppendReceipt parseOrdinalPure reply).mapError fun _ =>
    "invalid append receipt from PostgreSQL evaluation journal"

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
  let reply ← callAttempt tx "seal_attempt" attempt s!"{terminal.reportCount}, {bytea terminal.outcome}"
  IO.ofExcept <| (Journal.parseSealReceipt parseOrdinalPure reply).mapError fun _ =>
    "invalid seal receipt from PostgreSQL evaluation journal"

private def parsePageRows (rows : List String) (start expectedCount : Nat) :
    IO (Array (ReportAt ByteArray)) := do
  let invalid := "incomplete or invalid report page from PostgreSQL evaluation journal"
  unless rows.length == expectedCount do throw (IO.userError invalid)
  IO.ofExcept <| Journal.parsePageRows parseOrdinalPure
    (Hydra.Sql.decodeBlobPure "invalid bytea from PostgreSQL evaluation journal")
    rows start invalid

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
`openWith`. An ordinary begin, even followed by an identical zero-report
seal, never grants this receipt. Retry the exact request after an I/O error. -/
public def prelaunchWith (tx : Hydra.Sql.Postgres.Transaction) : Prelaunch ByteArray ByteArray :=
  prelaunchAt (guardedTx tx)

/-- Read an initialized journal through the configured authoritative transaction runner.
Callers must ensure `tx` executes read-only calls (`ro = true`) at
`REPEATABLE READ READ ONLY` so multi-statement page reads observe one snapshot. -/
public def readerWith (tx : Hydra.Sql.Postgres.Transaction) : Reader ByteArray ByteArray ByteArray :=
  ⟨readPage (guardedTx tx)⟩

/-- Initialize and open the journal on the configured PostgreSQL transaction runner.
Callers must ensure `tx` executes read-only calls (`ro = true`) at
`REPEATABLE READ READ ONLY` so multi-statement page reads observe one snapshot.
The caller authenticates writes and configures durable database storage. Reports
and markers are retained for the lifetime of this journal. A successful write
receipt follows synchronous commit, and a client failure can leave its effect
uncertain. -/
public def openWith (tx : Hydra.Sql.Postgres.Transaction) : IO (Store ByteArray ByteArray ByteArray) := do
  discard <| guardedTx tx true schema false
  return store (guardedTx tx)

end Hydra.Evaluator.PostgresJournal
