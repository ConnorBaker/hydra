module

public import Hydra.Evaluator.Journal

/-! Store attributed evaluator reports and the terminal marker in a local
SQLite file. Report positions are contiguous within each attempt. A page's
source, reports, and terminal observation come from one read transaction. -/

namespace Hydra.Evaluator.SQLiteJournal

open Journal

private def schema : String := r#"
PRAGMA journal_mode = DELETE;
BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS hydra_eval_attempts (
  invocation TEXT NOT NULL,
  number TEXT NOT NULL,
  source BLOB NOT NULL,
  next_ordinal TEXT NOT NULL DEFAULT '0',
  outcome BLOB,
  PRIMARY KEY (invocation, number)
) STRICT;
CREATE TABLE IF NOT EXISTS hydra_eval_reports (
  invocation TEXT NOT NULL,
  number TEXT NOT NULL,
  ordinal TEXT NOT NULL,
  report BLOB NOT NULL,
  PRIMARY KEY (invocation, number, ordinal),
  FOREIGN KEY (invocation, number) REFERENCES hydra_eval_attempts (invocation, number)
) STRICT;
CREATE INDEX IF NOT EXISTS hydra_eval_reports_page
  ON hydra_eval_reports (invocation, number, length(ordinal), ordinal);
COMMIT;
"#

private def query (executable database : System.FilePath) (sql : String)
    (create := false) : IO String := do
  let args := #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
    "-cmd", ".timeout 5000"]
  let args := if create then args else args.push "-ifexists"
  let args := args ++ #["--", database.toString]
  let input := "PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;\n" ++ sql ++ "\n"
  let result ← IO.Process.output { cmd := executable.toString, args } (some input)
  unless result.exitCode == 0 && result.stderr.trimAscii.isEmpty do
    throw (IO.userError s!"SQLite evaluation journal command failed (status {result.exitCode})\n{result.stderr}")
  return result.stdout.trimAscii.toString

private def attemptCondition (attempt : Attempt) (qualifier := "") : String :=
  s!"{qualifier}invocation = '{attempt.invocation}' AND {qualifier}number = '{attempt.number}'"

private def hexDigit (digit : Nat) : Char :=
  if digit < 10 then Char.ofNat ('0'.toNat + digit) else Char.ofNat ('a'.toNat + (digit - 10))

private def hexLiteral (bytes : ByteArray) : String :=
  let hex := bytes.foldl (init := "") fun text byte =>
    (text.push (hexDigit (byte.toNat / 16))).push (hexDigit (byte.toNat % 16))
  s!"X'{hex}'"

private def unhex (digit : UInt8) : Option Nat :=
  let n := digit.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 97 + 10)
  else none

private def parseHex (encoded : String) : IO ByteArray := do
  let bytes := encoded.toUTF8
  let size := bytes.size / 2
  let error := IO.userError "invalid blob from SQLite evaluation journal"
  unless bytes.size % 2 == 0 do throw error
  let mut result := ByteArray.emptyWithCapacity size
  for i in [:size] do
    let some high := unhex bytes[i * 2]! | throw error
    let some low := unhex bytes[i * 2 + 1]! | throw error
    result := result.push (Nat.toUInt8 (16 * high + low))
  return result

private def parseOrdinal (digits : String) : IO Nat :=
  match digits.toNat? with
  | some ordinal => pure ordinal
  | none => throw (IO.userError "invalid ordinal from SQLite evaluation journal")

private def beginAttempt (executable database : System.FilePath) (attempt : Attempt)
    (source : ByteArray) : IO BeginResult := do
  let source := hexLiteral source
  let sql := s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_eval_attempts (invocation, number, source)
    VALUES ('{attempt.invocation}', '{attempt.number}', {source})
    ON CONFLICT (invocation, number) DO NOTHING;
    SELECT CASE WHEN changes() = 1 THEN 'created' WHEN source = {source}
      THEN 'replayed' ELSE 'conflict' END
    FROM hydra_eval_attempts WHERE {attemptCondition attempt};
    COMMIT;"
  match ← query executable database sql with
  | "created" => return .created
  | "replayed" => return .replayed
  | "conflict" => return .conflict
  | _ => throw (IO.userError "invalid begin receipt from SQLite evaluation journal")

private def appendReport (executable database : System.FilePath) (attempt : Attempt)
    (ordinal : Nat) (report : ByteArray) : IO AppendResult := do
  let report := hexLiteral report
  let sql := s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_eval_reports (invocation, number, ordinal, report)
    SELECT invocation, number, '{ordinal}', {report}
    FROM hydra_eval_attempts
    WHERE {attemptCondition attempt} AND outcome IS NULL AND next_ordinal = '{ordinal}'
    ON CONFLICT (invocation, number, ordinal) DO NOTHING;
    UPDATE hydra_eval_attempts SET next_ordinal = '{ordinal + 1}'
    WHERE {attemptCondition attempt} AND changes() = 1;
    SELECT CASE WHEN changes() = 1 THEN 'appended' ELSE COALESCE((
      SELECT CASE WHEN r.report IS NOT NULL THEN
          CASE WHEN r.report = {report} THEN 'replayed' ELSE 'conflict' END
        WHEN a.outcome IS NOT NULL THEN 'closed'
        WHEN (length(a.next_ordinal), a.next_ordinal) < (length('{ordinal}'), '{ordinal}')
          THEN 'ahead:' || a.next_ordinal
        ELSE 'invalid' END
      FROM hydra_eval_attempts AS a
      LEFT JOIN hydra_eval_reports AS r
        ON (r.invocation, r.number, r.ordinal) = (a.invocation, a.number, '{ordinal}')
      WHERE {attemptCondition attempt "a."}
    ), 'unknown') END;
    COMMIT;"
  match (← query executable database sql).splitOn ":" with
  | ["appended"] => return .appended
  | ["replayed"] => return .replayed
  | ["conflict"] => return .conflict
  | ["unknown"] => return .unknown
  | ["closed"] => return .closed
  | ["ahead", next] => return .offsetAhead (← parseOrdinal next)
  | _ => throw (IO.userError "invalid append receipt from SQLite evaluation journal")

private def sealAttempt (executable database : System.FilePath) (attempt : Attempt)
    (terminal : Terminal ByteArray) : IO SealResult := do
  let outcome := hexLiteral terminal.outcome
  let count := terminal.reportCount
  let sql := s!"
    BEGIN IMMEDIATE;
    UPDATE hydra_eval_attempts SET outcome = {outcome}
    WHERE {attemptCondition attempt} AND outcome IS NULL AND next_ordinal = '{count}';
    SELECT CASE WHEN changes() = 1 THEN 'sealed' ELSE COALESCE((
      SELECT CASE WHEN outcome IS NOT NULL THEN
          CASE WHEN outcome = {outcome} AND next_ordinal = '{count}'
            THEN 'replayed' ELSE 'conflict' END
        ELSE 'count-mismatch:' || next_ordinal END
      FROM hydra_eval_attempts WHERE {attemptCondition attempt}
    ), 'unknown') END;
    COMMIT;"
  match (← query executable database sql).splitOn ":" with
  | ["sealed"] => return .sealed
  | ["replayed"] => return .replayed
  | ["conflict"] => return .conflict
  | ["unknown"] => return .unknown
  | ["count-mismatch", next] => return .countMismatch (← parseOrdinal next)
  | _ => throw (IO.userError "invalid seal receipt from SQLite evaluation journal")

private def parsePageRows (rows : List String) (start maxCount : Nat) :
    IO (Array (ReportAt ByteArray)) := do
  let error := IO.userError "invalid report page from SQLite evaluation journal"
  unless rows.length ≤ maxCount do throw error
  let mut reports := #[]
  for row in rows do
    let [digits, encoded] := row.splitOn ":" | throw error
    let ordinal ← parseOrdinal digits
    unless ordinal == start + reports.size do throw error
    reports := reports.push ⟨ordinal, ← parseHex encoded⟩
  return reports

private def readPage (executable database : System.FilePath) (attempt : Attempt)
    (start maxCount : Nat) : IO (ReadResult ByteArray ByteArray ByteArray) := do
  if maxCount == 0 then
    throw (IO.userError "SQLite evaluation page size must be positive")
  -- A SQLite LIMIT is a signed integer, and the journal cannot contain more
  -- rows than its database can address.
  let limit := min maxCount 9223372036854775807
  let sql := s!"
    BEGIN;
    SELECT COALESCE((
      SELECT CASE WHEN (length(next_ordinal), next_ordinal) < (length('{start}'), '{start}')
          THEN 'ahead:' || next_ordinal
        WHEN outcome IS NULL THEN 'running:' || lower(hex(source))
        ELSE 'sealed:' || lower(hex(source)) || ':' || next_ordinal || ':' || lower(hex(outcome))
        END
      FROM hydra_eval_attempts WHERE {attemptCondition attempt}
    ), 'unknown');
    SELECT ordinal || ':' || lower(hex(report))
    FROM hydra_eval_reports
    WHERE {attemptCondition attempt} AND (length(ordinal), ordinal) >= (length('{start}'), '{start}')
    ORDER BY length(ordinal), ordinal LIMIT {limit};
    COMMIT;"
  let invalid := IO.userError "invalid snapshot from SQLite evaluation journal"
  let header :: rows := (← query executable database sql).splitOn "\n" | throw invalid
  match header.splitOn ":", rows with
  | ["unknown"], [] => return .unknown
  | ["ahead", next], [] => return .offsetAhead (← parseOrdinal next)
  | ["running", source], rows =>
    return .page ⟨attempt, ← parseHex source, start, ← parsePageRows rows start maxCount, none⟩
  | ["sealed", source, count, outcome], rows =>
    let terminal := some ⟨← parseOrdinal count, ← parseHex outcome⟩
    return .page ⟨attempt, ← parseHex source, start, ← parsePageRows rows start maxCount, terminal⟩
  | _, _ => throw invalid

/-- Read one immutable report range and its metadata from a single SQLite
statement. Slice the BLOB before encoding it for the process boundary. -/
public def reportChunks (executable database : System.FilePath) :
    ReportChunks ByteArray ByteArray := fun attempt ordinal offset limit metadataLimit => do
  let invalid := IO.userError "invalid report chunk from SQLite evaluation journal"
  unless 0 < limit && offset + limit < 9223372036854775807 do throw invalid
  let sql := s!"
    SELECT COALESCE((
      SELECT CASE WHEN length(a.source) + COALESCE(length(a.outcome), 0) > {metadataLimit}
          THEN 'metadata-too-large'
        ELSE lower(hex(a.source)) || ':' || length(r.report) || ':' ||
          lower(hex(substr(r.report, {offset + 1}, {limit}))) || ':' ||
          CASE WHEN a.outcome IS NULL THEN 'running'
            ELSE 'sealed:' || a.next_ordinal || ':' || lower(hex(a.outcome)) END
        END
      FROM hydra_eval_attempts AS a
      INNER JOIN hydra_eval_reports AS r ON (r.invocation, r.number) = (a.invocation, a.number)
      WHERE {attemptCondition attempt "a."} AND r.ordinal = '{ordinal}'
        AND {offset} <= length(r.report)
    ), 'absent');"
  let makeChunk := fun (source digits encoded : String) terminal => do
    let size ← parseOrdinal digits
    let bytes ← parseHex encoded
    unless offset ≤ size && bytes.size == min limit (size - offset) do throw invalid
    return .chunk ⟨attempt, ordinal, offset, size, ← parseHex source, terminal, bytes⟩
  match (← query executable database sql).splitOn ":" with
  | ["absent"] => return .absent
  | ["metadata-too-large"] => return .metadataTooLarge
  | [source, size, bytes, "running"] => makeChunk source size bytes none
  | [source, size, bytes, "sealed", count, outcome] =>
    makeChunk source size bytes (some ⟨← parseOrdinal count, ← parseHex outcome⟩)
  | _ => throw invalid

/-- Open the local journal on storage that supports SQLite's rollback journal
and EXTRA synchronization. Reports and markers are retained for the database's
lifetime. Trusted callers supply the original source and authenticate attempts
before writing. Each successful receipt follows commit. -/
public def openJournal (executable database : System.FilePath) :
    IO (Journal.Store ByteArray ByteArray ByteArray) := do
  let database ← if database.isAbsolute then pure database else
    pure ((← IO.currentDir) / database)
  unless (← query executable database schema (create := true)) == "delete" do
    throw (IO.userError "SQLite evaluation journal requires DELETE journal mode")
  return {
    «begin» := beginAttempt executable database
    append := appendReport executable database
    «seal» := sealAttempt executable database
    reader := ⟨readPage executable database⟩
  }

end Hydra.Evaluator.SQLiteJournal
