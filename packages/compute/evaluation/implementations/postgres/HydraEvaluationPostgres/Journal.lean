module

public import HydraEvaluationApi.Journal
public import HydraSqlApi.Session
public import HydraSqlPostgres.Transaction
import HydraSqlApi.Batch

/-! An evaluator journal on a PostgreSQL writer. Each mutation runs inside an
interactive `Hydra.Sql.Session` transaction using `SELECT ... FOR UPDATE` with
binary `bytea` bind parameters. A page reads the source, report prefix, and
terminal marker from a single `REPEATABLE READ READ ONLY` snapshot. -/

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
"#

private def requireInitializedConn (tx : ConnTx) (install : Bool) : IO Unit :=
  if install then
    tx.execSql <| Hydra.Sql.Postgres.withSchemaLockSql "hydra_evaluation_journal.schema" s!"
      IF to_regclass('hydra_evaluation_journal.authority') IS NOT NULL THEN
        RAISE EXCEPTION 'protected journal requires an explicit authority';
      END IF;"
  else
    tx.execSql "DO $lock$ BEGIN PERFORM pg_advisory_xact_lock_shared(pg_catalog.hashtext('hydra_evaluation_journal.schema')); END $lock$;
    DO $legacy$ BEGIN
      IF to_regclass('hydra_evaluation_journal.attempts') IS NULL
          OR to_regclass('hydra_evaluation_journal.reports') IS NULL
          OR to_regclass('hydra_evaluation_journal.authority') IS NOT NULL THEN
        RAISE EXCEPTION 'protected journal requires an explicit authority';
      END IF;
    END $legacy$;"

private def parseHexPure (encoded : String) : Except String ByteArray :=
  Hydra.Sql.decodeBlobPure "invalid bytea from PostgreSQL evaluation journal" encoded

private def parseHex (encoded : String) : IO ByteArray :=
  IO.ofExcept (parseHexPure encoded)

private def parseOrdinalPure (decimal : String) : Except String Nat :=
  Hydra.Sql.parseNat "invalid PostgreSQL journal ordinal" decimal

private def parseOrdinal (decimal : String) : IO Nat :=
  IO.ofExcept (parseOrdinalPure decimal)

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
    | some none => pure none
    | none => throw (IO.userError "missing outcome column in PostgreSQL evaluation journal")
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
      "SELECT r.ordinal::text, encode(r.report, 'hex') FROM hydra_evaluation_journal.reports r
       WHERE r.invocation = $1::numeric AND r.number = $2::numeric
         AND r.ordinal >= $3::numeric AND r.ordinal < $4::numeric
       ORDER BY r.ordinal"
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

/-- Pure Lean `readPage` executed interactively inside `tx` under a
`REPEATABLE READ READ ONLY` snapshot so the source, report prefix, and terminal
marker come from one consistent view. -/
private def readPageConn (tx : ConnTx) (attempt : Attempt) (start maxCount : Nat) :
    IO (ReadResult ByteArray ByteArray ByteArray) := do
  let limit ← Journal.boundedLimit "PostgreSQL" maxCount
  let some row ← tx.queryOneRow?
    "SELECT next_ordinal::text, encode(source, 'hex'), encode(outcome, 'hex')
     FROM hydra_evaluation_journal.attempts
     WHERE invocation = $1::numeric AND number = $2::numeric"
    (attemptParams attempt) | return .unknown
  let (some (some nextStr), some (some srcHex)) := (row[0]?, row[1]?)
    | throw (IO.userError "invalid attempt row in PostgreSQL evaluation journal")
  let next ← parseOrdinal nextStr
  if start > next then return .offsetAhead next
  let source ← parseHex srcHex
  let terminal ← match row[2]? with
    | some (some outHex) => pure (some (⟨next, ← parseHex outHex⟩ : Terminal ByteArray))
    | some none => pure none
    | none => throw (IO.userError "missing outcome column in PostgreSQL evaluation journal")
  let rows ← tx.queryCells
    "SELECT r.ordinal::text, encode(r.report, 'hex')
     FROM hydra_evaluation_journal.reports r
     WHERE r.invocation = $1::numeric AND r.number = $2::numeric AND r.ordinal >= $3::numeric
     ORDER BY r.ordinal LIMIT $4::bigint"
    (attemptParams attempt ++ #[.text (toString start), .int64 limit.toInt64])
  let invalid := "incomplete or invalid report page from PostgreSQL evaluation journal"
  unless rows.size == min limit (next - start) do throw (IO.userError invalid)
  let mut reports : Array (ReportAt ByteArray) := Array.mkEmpty rows.size
  for idx in [:rows.size] do
    let some r := rows[idx]? | throw (IO.userError invalid)
    let (some (some ordStr), some (some repHex)) := (r[0]?, r[1]?)
      | throw (IO.userError invalid)
    let ord ← parseOrdinal ordStr
    unless ord == start + idx do throw (IO.userError invalid)
    reports := reports.push ⟨ord, ← parseHex repHex⟩
  return .page ⟨attempt, source, start, reports, terminal⟩

private def withGuardedWrite {α : Type} (session : Hydra.Sql.Session)
    (act : ConnTx → IO α) : IO α :=
  session.withWrite fun tx => do
    requireInitializedConn tx false
    act tx

/-- Read an initialized journal through the configured interactive `Session`.
Reads run at `REPEATABLE READ READ ONLY` so multi-statement page reads observe
one consistent snapshot. -/
public def readerSession (session : Hydra.Sql.Session) : Reader ByteArray ByteArray ByteArray :=
  ⟨fun attempt start maxCount => session.withRead (repeatableRead := true) fun tx => do
    requireInitializedConn tx false
    readPageConn tx attempt start maxCount⟩

/-- Bind and seal an unused attempt on the same initialized writer as
`openSession`. An ordinary begin, even followed by an identical zero-report
seal, never grants this receipt. Retry the exact request after an I/O error. -/
public def prelaunchSession (session : Hydra.Sql.Session) : Prelaunch ByteArray ByteArray :=
  fun attempt source outcome => withGuardedWrite session (prelaunchAttemptConn · attempt source outcome)

/-- Initialize and open the journal on the configured interactive PostgreSQL
`Session`. The caller authenticates writes and configures durable database
storage. Reports and markers are retained for the lifetime of this journal. A
successful write receipt follows synchronous commit, and a client failure can
leave its effect uncertain. -/
public def openSession (session : Hydra.Sql.Session) : IO (Store ByteArray ByteArray ByteArray) := do
  session.withWrite fun tx => do
    requireInitializedConn tx true
    tx.execSql schema
  return {
    «begin» := fun attempt source => withGuardedWrite session (beginAttemptConn · attempt source)
    append := fun attempt ordinal report => withGuardedWrite session (appendReportConn · attempt ordinal report)
    appendBatch? := some fun attempt start reports =>
      withGuardedWrite session (appendReportsBatchConn · attempt start reports)
    «seal» := fun attempt terminal => withGuardedWrite session (sealAttemptConn · attempt terminal)
    reader := readerSession session
  }

end Hydra.Evaluator.PostgresJournal
