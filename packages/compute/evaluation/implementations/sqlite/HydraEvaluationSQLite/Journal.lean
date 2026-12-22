module

public import HydraEvaluationApi.Journal
public import HydraEvaluationApi.JournalAuthority
public import HydraEvaluationApi.Prelaunch
import HydraEvaluationSQLite.JournalAuthority
import HydraSqlSQLite.Client

/-! Store attributed evaluator reports and the terminal marker in a local
SQLite file. Report positions are contiguous within each attempt. A page's
source, reports, and terminal observation come from one read transaction. -/

namespace Hydra.Evaluator.SQLiteJournal

open Journal
open JournalAuthority.SQLite (transaction)

private def attemptCondition (attempt : Attempt) (qualifier := "") : String :=
  s!"{qualifier}invocation = '{attempt.invocation}' AND {qualifier}number = '{attempt.number}'"

private def hexLiteral (bytes : ByteArray) : String := s!"X'{Hydra.Sql.encodeBlob bytes}'"

private def parseHex (encoded : String) : IO ByteArray :=
  Hydra.Sql.decodeBlobIO "invalid blob from SQLite evaluation journal" encoded

private def parseOrdinal (digits : String) : IO Nat :=
  match digits.toNat? with
  | some ordinal => pure ordinal
  | none => throw (IO.userError "invalid ordinal from SQLite evaluation journal")

/-- Optional contract of a producer serving range-capable readers. The
server and every promised reader must support at least this many bytes.
Other local stores and read-only endpoints have no such restriction. -/
public def admit {α : Type} (cap bytes : Nat) (action : IO α) : IO α :=
  if bytes ≤ cap then action
  else throw (IO.userError "evaluation record exceeds the configured admission budget")

/-- Check the current authority before exposing a new promise. Changing
the promise requires fencing previous producers, including detached ones. -/
public def checkAdmission (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (server cap : Nat) : IO Unit := do
  if cap > server then throw (IO.userError "evaluation admission exceeds the server reconstruction budget")
  let sql := s!"SELECT NOT EXISTS (SELECT 1 FROM hydra_eval_attempts WHERE length(source) + coalesce(length(outcome), 0) > {cap})
    AND NOT EXISTS (SELECT 1 FROM hydra_eval_reports WHERE length(report) > {cap});"
  unless (← transaction executable database authority sql) == "1" do
    throw (IO.userError "retained evaluation history exceeds the configured admission budget")

/-- Source is immutable after begin. Inspect only the byte length before
sealing, under the same journal authority. Append and begin check before
invoking the underlying operation, including any publication callback. -/
public def withAdmission (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (limit : Option Nat) (store : Store ByteArray ByteArray ByteArray) : Store ByteArray ByteArray ByteArray :=
  match limit with
  | none => store
  | some cap => { store with
      «begin» := fun attempt source => admit cap source.size (store.begin attempt source)
      append := fun attempt ordinal report => admit cap report.size (store.append attempt ordinal report)
      appendBatch? := some fun attempt start reports => do
        for report in reports do
          admit cap report.size (pure ())
        store.appendBatch attempt start reports
      «seal» := fun attempt terminal => do
        let sql := s!"SELECT coalesce((SELECT length(source) FROM hydra_eval_attempts WHERE {attemptCondition attempt}), 'unknown');"
        let result ← transaction executable database authority sql
        if result == "unknown" then return .unknown
        admit cap ((← parseOrdinal result) + terminal.outcome.size) (store.seal attempt terminal) }

public def prelaunchWithAdmission (limit : Option Nat) (reject : Prelaunch ByteArray ByteArray) :
    Prelaunch ByteArray ByteArray :=
  match limit with
  | none => reject
  | some cap => fun attempt source outcome => admit cap (source.size + outcome.size) (reject attempt source outcome)

private def beginSql (attempt : Attempt) (source : ByteArray) : String :=
  let source := hexLiteral source
  s!"
    INSERT INTO hydra_eval_attempts (invocation, number, source)
    VALUES ('{attempt.invocation}', '{attempt.number}', {source}) ON CONFLICT (invocation, number) DO NOTHING;
    SELECT CASE WHEN changes() = 1 THEN 'created' WHEN source = {source} THEN 'replayed' ELSE 'conflict' END
    FROM hydra_eval_attempts WHERE {attemptCondition attempt};"

private def beginAttempt (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (attempt : Attempt) (source : ByteArray) : IO BeginResult := do
  let sql := beginSql attempt source
  match ← JournalAuthority.SQLite.transaction executable database authority sql (write := true) with
  | "created" => return .created
  | "replayed" => return .replayed
  | "conflict" => return .conflict
  | _ => throw (IO.userError "invalid begin receipt from SQLite evaluation journal")

/-- On an initialized journal, compete with ordinary begin for the unused
attempt. Bind the source, seal at zero and record prelaunch provenance in a
single writer transaction. An ordinary begin always occupies the attempt,
even if it later seals with exactly the same bytes. Existing journals need
no backfill because every attempt without provenance is ordinary. -/
private def prelaunchAt (executable database : System.FilePath) (authority : Option JournalAuthority.Id) :
    Prelaunch ByteArray ByteArray := fun attempt source outcome => do
  let source := hexLiteral source
  let outcome := hexLiteral outcome
  -- The second insert runs only when this transaction created the attempt.
  -- Its change count then distinguishes creation from an exact retry.
  let sql := s!"
    INSERT INTO hydra_eval_attempts (invocation, number, source, outcome)
    VALUES ('{attempt.invocation}', '{attempt.number}', {source}, {outcome}) ON CONFLICT (invocation, number) DO NOTHING;
    INSERT INTO hydra_eval_prelaunch (invocation, number) SELECT '{attempt.invocation}', '{attempt.number}' WHERE changes() = 1;
    SELECT CASE WHEN source <> {source} THEN 'conflict'
      WHEN NOT EXISTS (SELECT 1 FROM hydra_eval_prelaunch WHERE {attemptCondition attempt}) THEN 'occupied'
      WHEN next_ordinal <> '0' OR outcome IS NOT {outcome} THEN 'conflict'
      WHEN changes() = 1 THEN 'created' ELSE 'replayed' END
    FROM hydra_eval_attempts WHERE {attemptCondition attempt};"
  match ← transaction executable database authority sql (write := true) with
  | "created" => return .created | "replayed" => return .replayed
  | "occupied" => return .occupied | "conflict" => return .conflict
  | _ => throw (IO.userError "invalid prelaunch receipt from SQLite evaluation journal")

/-- Prelaunch for a local journal without a provisioned wire authority. -/
public def prelaunch (executable database : System.FilePath) : Prelaunch ByteArray ByteArray :=
  prelaunchAt executable database none

/-- Recover a committed refusal without competing with Start. A matching
ordinary marker cannot supply provenance. Missing evidence or an unavailable
file leaves the protected service responsible for arbitration. A conflicting
retained receipt stops this observation. -/
public def readPrelaunch? (executable database : System.FilePath) (id : JournalAuthority.Id)
    (request : Prelaunch.Request) : IO (Option (JournalAuthority.Receipt id PrelaunchResult)) := do
  IO.ofExcept request.validate
  let key := attemptCondition request.attempt
  let sql := s!"CASE WHEN NOT EXISTS (SELECT 1 FROM hydra_eval_prelaunch WHERE {key}) THEN 'absent'
    WHEN EXISTS (SELECT 1 FROM hydra_eval_attempts WHERE {key}
      AND source = {hexLiteral request.source} AND next_ordinal = '0' AND outcome = {hexLiteral Prelaunch.encodedOutcome})
      AND NOT EXISTS (SELECT 1 FROM hydra_eval_reports WHERE {key}) THEN 'replayed'
    ELSE 'conflict' END"
  match ← JournalAuthority.SQLite.observe? executable database id sql with
  | none | some "absent" => return none
  | some "replayed" => return some ((JournalAuthority.box id PrelaunchResult).wrap .replayed)
  | _ => throw (IO.userError "conflicting retained evaluator prelaunch receipt")

private def parseAppendReceipt (reply : String) : IO AppendResult := do
  match reply.splitOn ":" with
  | ["appended"] => return .appended | ["replayed"] => return .replayed | ["conflict"] => return .conflict
  | ["unknown"] => return .unknown | ["closed"] => return .closed
  | ["ahead", next] => return .offsetAhead (← parseOrdinal next)
  | _ => throw (IO.userError "invalid append receipt from SQLite evaluation journal")

private def appendReport (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (attempt : Attempt) (ordinal : Nat) (report : ByteArray) : IO AppendResult := do
  let report := hexLiteral report
  let sql := s!"
    INSERT INTO hydra_eval_reports (invocation, number, ordinal, report)
    SELECT invocation, number, '{ordinal}', {report} FROM hydra_eval_attempts
    WHERE {attemptCondition attempt} AND outcome IS NULL AND next_ordinal = '{ordinal}'
    ON CONFLICT (invocation, number, ordinal) DO NOTHING;
    UPDATE hydra_eval_attempts SET next_ordinal = '{ordinal + 1}' WHERE {attemptCondition attempt} AND changes() = 1;
    SELECT CASE WHEN changes() = 1 THEN 'appended' ELSE COALESCE((
      SELECT CASE WHEN r.report IS NOT NULL THEN CASE WHEN r.report = {report} THEN 'replayed' ELSE 'conflict' END
        WHEN a.outcome IS NOT NULL THEN 'closed'
        WHEN (length(a.next_ordinal), a.next_ordinal) < (length('{ordinal}'), '{ordinal}') THEN 'ahead:' || a.next_ordinal
        ELSE 'invalid' END
      FROM hydra_eval_attempts AS a LEFT JOIN hydra_eval_reports AS r
        ON (r.invocation, r.number, r.ordinal) = (a.invocation, a.number, '{ordinal}')
      WHERE {attemptCondition attempt "a."}
    ), 'unknown') END;"
  parseAppendReceipt (← transaction executable database authority sql (write := true))

private def appendReportsBatch (executable database : System.FilePath)
    (authority : Option JournalAuthority.Id) (attempt : Attempt) (start : Nat)
    (reports : Array ByteArray) : IO AppendResult := do
  if reports.isEmpty then
    let sql := s!"
      SELECT COALESCE((
        SELECT CASE
          WHEN (length('{start}'), '{start}') < (length(next_ordinal), next_ordinal) THEN 'replayed'
          WHEN outcome IS NOT NULL THEN 'closed'
          WHEN (length(next_ordinal), next_ordinal) < (length('{start}'), '{start}') THEN 'ahead:' || next_ordinal
          ELSE 'appended' END
        FROM hydra_eval_attempts
        WHERE {attemptCondition attempt}
      ), 'unknown');"
    return ← parseAppendReceipt (← transaction executable database authority sql (write := true))
  let endOrd := start + reports.size
  let mut values : Array String := #[]
  for i in [:reports.size] do
    values := values.push s!"({i}, '{start + i}', {hexLiteral reports[i]!})"
  let valueList := String.intercalate ", " values.toList
  let sql := s!"
    CREATE TEMP TABLE batch_reports (idx INTEGER PRIMARY KEY, ordinal TEXT NOT NULL, report BLOB NOT NULL) STRICT;
    INSERT INTO batch_reports (idx, ordinal, report) VALUES {valueList};
    INSERT INTO hydra_eval_reports (invocation, number, ordinal, report)
    SELECT a.invocation, a.number, b.ordinal, b.report
    FROM hydra_eval_attempts AS a JOIN batch_reports AS b
    WHERE {attemptCondition attempt "a."}
      AND a.outcome IS NULL
      AND (length('{start}'), '{start}') <= (length(a.next_ordinal), a.next_ordinal)
      AND (length(b.ordinal), b.ordinal) >= (length(a.next_ordinal), a.next_ordinal)
      AND NOT EXISTS (
        SELECT 1 FROM batch_reports AS p
        LEFT JOIN hydra_eval_reports AS r
          ON (r.invocation, r.number, r.ordinal) = (a.invocation, a.number, p.ordinal)
        WHERE (length(p.ordinal), p.ordinal) < (length(a.next_ordinal), a.next_ordinal)
          AND (r.report IS NULL OR r.report <> p.report)
      )
    ORDER BY b.idx
    ON CONFLICT (invocation, number, ordinal) DO NOTHING;
    CREATE TEMP TABLE batch_written (cnt INTEGER NOT NULL) STRICT;
    INSERT INTO batch_written VALUES (changes());
    UPDATE hydra_eval_attempts SET next_ordinal = '{endOrd}'
    WHERE {attemptCondition attempt}
      AND (SELECT cnt FROM batch_written) > 0
      AND (length(next_ordinal), next_ordinal) < (length('{endOrd}'), '{endOrd}');
    SELECT COALESCE((
      SELECT CASE
        WHEN EXISTS (
          SELECT 1 FROM batch_reports AS p
          LEFT JOIN hydra_eval_reports AS r
            ON (r.invocation, r.number, r.ordinal) = (a.invocation, a.number, p.ordinal)
          WHERE (length(p.ordinal), p.ordinal) < (length(a.next_ordinal), a.next_ordinal)
            AND (r.report IS NULL OR r.report <> p.report)
        ) THEN 'conflict'
        WHEN (SELECT cnt FROM batch_written) > 0 THEN 'appended'
        WHEN (length('{endOrd}'), '{endOrd}') <= (length(a.next_ordinal), a.next_ordinal) THEN 'replayed'
        WHEN a.outcome IS NOT NULL THEN 'closed'
        WHEN (length(a.next_ordinal), a.next_ordinal) < (length('{start}'), '{start}') THEN 'ahead:' || a.next_ordinal
        ELSE 'invalid' END
      FROM hydra_eval_attempts AS a
      WHERE {attemptCondition attempt "a."}
    ), 'unknown');"
  parseAppendReceipt (← transaction executable database authority sql (write := true))

private def sealAttempt (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (attempt : Attempt) (terminal : Terminal ByteArray) : IO SealResult := do
  let outcome := hexLiteral terminal.outcome
  let count := terminal.reportCount
  let sql := s!"
    UPDATE hydra_eval_attempts SET outcome = {outcome}
    WHERE {attemptCondition attempt} AND outcome IS NULL AND next_ordinal = '{count}';
    SELECT CASE WHEN changes() = 1 THEN 'sealed' ELSE COALESCE((
      SELECT CASE WHEN outcome IS NOT NULL THEN
        CASE WHEN outcome = {outcome} AND next_ordinal = '{count}' THEN 'replayed' ELSE 'conflict' END
        ELSE 'count-mismatch:' || next_ordinal END
      FROM hydra_eval_attempts WHERE {attemptCondition attempt}
    ), 'unknown') END;"
  match (← transaction executable database authority sql (write := true)).splitOn ":" with
  | ["sealed"] => return .sealed | ["replayed"] => return .replayed | ["conflict"] => return .conflict
  | ["unknown"] => return .unknown
  | ["count-mismatch", next] => return .countMismatch (← parseOrdinal next)
  | _ => throw (IO.userError "invalid seal receipt from SQLite evaluation journal")

private def parsePageRows (rows : List String) (start maxCount : Nat) : IO (Array (ReportAt ByteArray)) := do
  let error := IO.userError "invalid report page from SQLite evaluation journal"
  unless rows.length ≤ maxCount do throw error
  let mut reports := #[]
  for row in rows do
    let [digits, encoded] := row.splitOn ":" | throw error
    let ordinal ← parseOrdinal digits
    unless ordinal == start + reports.size do throw error
    reports := reports.push ⟨ordinal, ← parseHex encoded⟩
  return reports

private def runPage (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (maxCount : Nat) (readOnly : Bool) (invalid : IO.Error) (build : Nat → String) :
    IO (String × List String) := do
  if maxCount == 0 then throw (IO.userError "SQLite evaluation page size must be positive")
  let result ← transaction executable database authority (build (min maxCount 9223372036854775807))
    (readOnly := readOnly)
  let header :: rows := result.splitOn "\n" | throw invalid
  return (header, rows)

private def readPage (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (readOnly : Bool) (attempt : Attempt) (start maxCount : Nat) :
    IO (ReadResult ByteArray ByteArray ByteArray) := do
  let invalid := IO.userError "invalid snapshot from SQLite evaluation journal"
  let (header, rows) ← runPage executable database authority maxCount readOnly invalid fun limit => s!"
    SELECT COALESCE((SELECT CASE WHEN (length(next_ordinal), next_ordinal) < (length('{start}'), '{start}') THEN 'ahead:' || next_ordinal
        WHEN outcome IS NULL THEN 'running:' || lower(hex(source))
        ELSE 'sealed:' || lower(hex(source)) || ':' || next_ordinal || ':' || lower(hex(outcome)) END
      FROM hydra_eval_attempts WHERE {attemptCondition attempt}), 'unknown');
    SELECT ordinal || ':' || lower(hex(report)) FROM hydra_eval_reports
    WHERE {attemptCondition attempt} AND (length(ordinal), ordinal) >= (length('{start}'), '{start}')
    ORDER BY length(ordinal), ordinal LIMIT {limit};"
  match header.splitOn ":", rows with
  | ["unknown"], [] => return .unknown
  | ["ahead", next], [] => return .offsetAhead (← parseOrdinal next)
  | ["running", source], rows =>
    return .page ⟨attempt, ← parseHex source, start, ← parsePageRows rows start maxCount, none⟩
  | ["sealed", source, count, outcome], rows =>
    return .page ⟨attempt, ← parseHex source, start, ← parsePageRows rows start maxCount,
      some ⟨← parseOrdinal count, ← parseHex outcome⟩⟩
  | _, _ => throw invalid

/-- Inspect a prior begin without admitting a producer. Check the requested
authority (or absence of enrollment) in the same transaction as the page.
Only a missing attempt permits proceeding to a separate, competing begin. -/
public def readBeginSource (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (attempt : Attempt) : IO (Option ByteArray) := do
  match ← readPage executable database authority false attempt 0 1 with
  | .page page => return some page.source
  | .unknown => return none
  | .offsetAhead _ | .expired _ => throw (IO.userError "cannot inspect the original managed capture")

-- Keep payloads out of the window. SQLite needs only lengths and row IDs to
-- choose a prefix. Emit every ordinal so omissions cannot hide a gap.
private def boundedQuery (attempt : Attempt) (start limit budget : Nat) : String :=
  let metadata := "length(source) + coalesce(length(outcome), 0)"
  let key := attemptCondition attempt
  s!"
    SELECT coalesce((SELECT next_ordinal || ':' || CASE
        WHEN (length(next_ordinal), next_ordinal) < (length('{start}'), '{start}') THEN 'ahead'
        WHEN {metadata} + coalesce((SELECT length(report) FROM hydra_eval_reports WHERE {key} AND ordinal = '{start}'), 0) > {budget} THEN 'large'
        WHEN outcome IS NULL THEN 'running:' || lower(hex(source))
        ELSE 'sealed:' || lower(hex(source)) || ':' || lower(hex(outcome)) END
      FROM hydra_eval_attempts WHERE {key}), 'unknown');
    WITH current_width AS MATERIALIZED (
      SELECT rowid AS k, ordinal, length(report) AS bytes FROM hydra_eval_reports
      WHERE {key} AND length(ordinal) = length('{start}') AND ordinal >= '{start}' ORDER BY ordinal LIMIT {limit}),
    longer AS (
      SELECT rowid AS k, ordinal, length(report) AS bytes FROM hydra_eval_reports
      WHERE {key} AND length(ordinal) > length('{start}')
      ORDER BY length(ordinal), ordinal LIMIT ({limit} - (SELECT count(*) FROM current_width))),
    sized AS (SELECT k, ordinal, sum(bytes) OVER (ORDER BY length(ordinal), ordinal) AS used
      FROM (SELECT * FROM current_width UNION ALL SELECT * FROM longer))
    SELECT ordinal || CASE WHEN used + (SELECT {metadata} FROM hydra_eval_attempts WHERE {key}) <= {budget}
      THEN ':' || lower(hex((SELECT report FROM hydra_eval_reports WHERE rowid = k))) ELSE ':!' END
    FROM sized ORDER BY length(ordinal), ordinal;"

/-- Read the longest whole prefix within a raw byte budget, counting the
source and outcome once. Return none only when metadata or the first report
cannot fit. One guarded transaction covers lengths, payloads and the seal. -/
public def readBounded (executable database : System.FilePath) (authority : Option JournalAuthority.Id)
    (maxBytes : Nat) (attempt : Attempt) (start maxCount : Nat) :
    IO (Option (ReadResult ByteArray ByteArray ByteArray)) := do
  let invalid := IO.userError "invalid bounded snapshot from SQLite evaluation journal"
  let (header, rows) ← runPage executable database authority maxCount false invalid (boundedQuery attempt start · maxBytes)
  if header == "unknown" && rows.isEmpty then return some .unknown
  let count :: fields := header.splitOn ":" | throw invalid
  let next ← parseOrdinal count
  if next < start then
    unless fields == ["ahead"] && rows.isEmpty do throw invalid
    return some (.offsetAhead next)
  let limit := min maxCount 9223372036854775807
  unless rows.length == min limit (next - start) do throw invalid
  let (kept, omitted) := rows.span (!·.endsWith ":!")
  for row in omitted, i in [start + kept.length : next] do
    unless row == s!"{i}:!" do throw invalid
  let reports ← parsePageRows kept start limit
  let (source, terminal) ← match fields with
    | ["large"] =>
      unless kept.isEmpty do throw invalid
      return none
    | ["running", source] => pure (source, none)
    | ["sealed", source, outcome] => pure (source, some (⟨next, ← parseHex outcome⟩ : Terminal ByteArray))
    | _ => throw invalid
  if kept.isEmpty && !omitted.isEmpty then throw invalid
  let binding ← parseHex source
  let metadata := binding.size + terminal.elim 0 (·.outcome.size)
  if reports.foldl (fun total row => total + row.report.size) metadata > maxBytes then throw invalid
  return some (.page ⟨attempt, binding, start, reports, terminal⟩)

private def runRangeQuery {Header Seal : Type} (executable database : System.FilePath)
    (authority : Option JournalAuthority.Id) (offset limit : Nat)
    (query : String) (invalid : IO.Error)
    (decode : List String → IO (BlobChunkResult Header Seal)) : IO (BlobChunkResult Header Seal) := do
  unless 0 < limit && offset + limit < 9223372036854775807 do throw invalid
  let row ← JournalAuthority.SQLite.transaction executable database authority query
  match row.splitOn ":" with
  | ["absent"] => return .absent
  | ["large"] | ["metadata-too-large"] => return .tooLarge
  | fields => decode fields

private def rangeQuery (attempt : Attempt) (ordinal offset limit metadataLimit : Nat) : String :=
  s!"
    SELECT COALESCE((
      SELECT CASE WHEN length(a.source) + COALESCE(length(a.outcome), 0) > {metadataLimit} THEN 'metadata-too-large'
        ELSE lower(hex(a.source)) || ':' || length(r.report) || ':' || lower(hex(substr(r.report, {offset + 1}, {limit}))) || ':' ||
          CASE WHEN a.outcome IS NULL THEN 'running' ELSE 'sealed:' || a.next_ordinal || ':' || lower(hex(a.outcome)) END END
      FROM hydra_eval_attempts AS a INNER JOIN hydra_eval_reports AS r ON (r.invocation, r.number) = (a.invocation, a.number)
      WHERE {attemptCondition attempt "a."} AND r.ordinal = '{ordinal}' AND {offset} <= length(r.report)), 'absent');"

private def rangeReply (attempt : Attempt) (ordinal offset limit : Nat) (fields : List String) :
    IO (BlobChunkResult (ReportHeader ByteArray) (Terminal ByteArray)) := do
  let invalid := IO.userError "invalid report chunk from SQLite evaluation journal"
  let makeChunk := fun (source digits encoded : String) terminal => do
    let size ← parseOrdinal digits
    let bytes ← parseHex encoded
    unless offset ≤ size && bytes.size == min limit (size - offset) do throw invalid
    return .chunk ⟨attempt, ordinal, offset, ⟨size, ← parseHex source⟩, terminal, bytes⟩
  match fields with
  | [source, size, bytes, "running"] => makeChunk source size bytes none
  | [source, size, bytes, "sealed", count, outcome] =>
    makeChunk source size bytes (some ⟨← parseOrdinal count, ← parseHex outcome⟩)
  | _ => throw invalid

/-- Read one immutable report range and its metadata from a single SQLite
statement. Slice the BLOB before encoding it for the process boundary. -/
private def reportChunksAt (executable database : System.FilePath) (authority : Option JournalAuthority.Id) :
    BlobChunks (ReportHeader ByteArray) (Terminal ByteArray) := fun attempt ordinal offset limit metadataLimit =>
  runRangeQuery executable database authority offset limit (rangeQuery attempt ordinal offset limit metadataLimit)
    (IO.userError "invalid report chunk from SQLite evaluation journal") (rangeReply attempt ordinal offset limit)

/-- Report ranges for an unqualified local journal. -/
public def reportChunks (executable database : System.FilePath) :
    BlobChunks (ReportHeader ByteArray) (Terminal ByteArray) :=
  reportChunksAt executable database none

/-- Read both lengths, a stable fingerprint and the requested slice in one
guarded statement. SHA3-256 of each BLOB identifies the pair under collision
resistance. The configured journal remains trusted for the bytes it returns.
Hex-encode each slice before concatenation to preserve arbitrary BLOBs. -/
public def terminalChunks (executable database : System.FilePath)
    (authority : Option JournalAuthority.Id) : BlobChunks TerminalHeader Empty :=
    fun attempt count offset limit budget =>
  let invalid := IO.userError "invalid terminal range from SQLite evaluation journal"
  runRangeQuery executable database authority offset limit s!"
    SELECT coalesce((SELECT CASE
        WHEN length(source) + length(outcome) > {budget} THEN 'large'
        WHEN length(source) + length(outcome) < {offset} THEN 'absent'
        ELSE length(source) || ':' || length(outcome) || ':' ||
          lower(hex(sha3(source,256)) || hex(sha3(outcome,256))) || ':' ||
          lower(hex(substr(source, {offset + 1}, {limit})) ||
            hex(substr(outcome, max(0, {offset} - length(source)) + 1, min({limit}, max(0, {offset + limit} - length(source)))))) END
      FROM hydra_eval_attempts WHERE {attemptCondition attempt} AND next_ordinal = '{count}' AND outcome IS NOT NULL), 'absent');"
    invalid fun
  | [s, o, token, payload] => do
    let sourceSize ← parseOrdinal s
    let outcomeSize ← parseOrdinal o
    let snapshot ← parseHex token
    let bytes ← parseHex payload
    let total := sourceSize + outcomeSize
    unless snapshot.size == 64 && total ≤ budget && offset ≤ total && bytes.size == min limit (total - offset) do throw invalid
    return .chunk ⟨attempt, count, offset, ⟨sourceSize, outcomeSize, snapshot⟩, none, bytes⟩
  | _ => throw invalid

private def recordQuery (attempt : Attempt) (ordinal : Nat) (field : RecordField)
    (offset limit budget : Nat) : String :=
  let column := match field with | .source => "a.source" | .report => "r.report" | .outcome => "a.outcome"
  s!"
    SELECT coalesce((SELECT CASE
        WHEN length(a.source) + coalesce(length(a.outcome),0) > {budget} OR length(r.report) > {budget} THEN 'large'
        ELSE length(a.source) || ':' || length(r.report) || ':' ||
          lower(hex(sha3(a.source,256)) || hex(sha3(r.report,256))) || ':' || lower(hex(substr({column}, {offset + 1}, {limit}))) || ':' ||
          CASE WHEN a.outcome IS NULL THEN 'open' ELSE a.next_ordinal || ':' || length(a.outcome) || ':' || lower(hex(sha3(a.outcome,256))) END END
      FROM hydra_eval_attempts AS a INNER JOIN hydra_eval_reports AS r ON (r.invocation, r.number) = (a.invocation, a.number)
      WHERE {attemptCondition attempt "a."} AND r.ordinal = '{ordinal}' AND {offset} <= length({column})), 'absent');"

/-- Slice one BLOB per statement. Identify the immutable source and report
independently of a later seal. As for terminal ranges, comparison relies on
trusted queries and collision resistance of each SHA3-256 fingerprint. -/
public def recordChunks (executable database : System.FilePath)
    (authority : Option JournalAuthority.Id) :
    Attempt → Nat → RecordField → Nat → Nat → Nat → IO (BlobChunkResult RecordBlobHeader RecordSeal) :=
    fun attempt ordinal field offset limit budget =>
  let invalid := IO.userError "invalid record range from SQLite evaluation journal"
  runRangeQuery executable database authority offset limit
    (recordQuery attempt ordinal field offset limit budget) invalid fun
  | s :: r :: token :: payload :: rest => do
    let terminal ← match rest with
      | ["open"] => pure none
      | [count, size, digest] => do
        let n ← parseOrdinal count
        let hash ← parseHex digest
        unless ordinal < n && hash.size == 32 do throw invalid
        pure (some (⟨n, ← parseOrdinal size, hash⟩ : RecordSeal))
      | _ => throw invalid
    let c : RecordChunk := ⟨attempt, ordinal, offset,
      ⟨field, ← parseOrdinal s, ← parseOrdinal r, ← parseHex token⟩, terminal, ← parseHex payload⟩
    let some size := c.size? | throw invalid
    unless c.header.snapshot.size == 64 && c.header.reportSize ≤ budget &&
        c.header.sourceSize + terminal.elim 0 (·.outcomeSize) ≤ budget &&
        offset ≤ size && c.bytes.size == min limit (size - offset) do throw invalid
    return .chunk c
  | _ => throw invalid

/-- Check the open frontier, size, source fingerprint and slice in one
authority-guarded statement. As for a sealed page, consistency relies
on a trusted journal and collision resistance of the fingerprint. -/
public def openSourceChunks (executable database : System.FilePath)
    (authority : Option JournalAuthority.Id) : BlobChunks OpenSourceHeader Empty :=
    fun attempt next offset limit budget =>
  let invalid := IO.userError "invalid source range from open SQLite evaluation journal"
  runRangeQuery executable database authority offset limit s!"
    SELECT coalesce((
      SELECT CASE WHEN length(source) > {budget} THEN 'large'
        ELSE length(source) || ':' || lower(hex(sha3(source,256))) || ':' ||
          lower(hex(substr(source, {offset + 1}, {limit})))
        END
      FROM hydra_eval_attempts WHERE {attemptCondition attempt}
        AND next_ordinal = '{next}' AND outcome IS NULL AND {offset} <= length(source)
    ), 'absent');" invalid fun
  | [s, token, payload] => do
    let size ← parseOrdinal s
    let snapshot ← parseHex token
    let bytes ← parseHex payload
    unless snapshot.size == 32 && size ≤ budget && offset ≤ size &&
        bytes.size == min limit (size - offset) do throw invalid
    return .chunk ⟨attempt, next, offset, ⟨size, snapshot⟩, none, bytes⟩
  | _ => throw invalid

/-- Reopen a protected evaluator history for observation only. Both the
initial check and each subsequent page use a read-only SQLite connection. -/
public def openReader (executable database : System.FilePath) (id : JournalAuthority.Id) :
    IO (JournalAuthority.Reader id) := do
  JournalAuthority.SQLite.openDatabase executable database (some id) (readOnly := true)
  return JournalAuthority.Reader.mk ⟨readPage executable database (some id) true⟩

/-- Reread just the attributed zero-report refusal. A changed journal
cannot redirect receipt recovery into ordinary producer settlement. -/
public def openPrelaunchReader (executable database : System.FilePath) (id : JournalAuthority.Id)
    (request : Prelaunch.Request) : IO (JournalAuthority.Reader id) := do
  let reader ← openReader executable database id
  return JournalAuthority.Reader.mk ⟨fun attempt start limit => do
    unless attempt == request.attempt && start == 0 do
      throw (IO.userError "expected the original prelaunch attempt at ordinal zero")
    let .page page ← reader.reader.readPage attempt start limit
      | throw (IO.userError "missing retained prelaunch seal")
    unless page.source == request.source && page.reports.isEmpty &&
        page.terminal == some ⟨0, Prelaunch.encodedOutcome⟩ do
      throw (IO.userError "changed retained prelaunch seal")
    return .page page⟩

private def openAt (executable database : System.FilePath) (authority : Option JournalAuthority.Id) :
    IO (Journal.Store ByteArray ByteArray ByteArray) := do
  JournalAuthority.SQLite.openDatabase executable database authority
  return {
    «begin» := beginAttempt executable database authority
    append := appendReport executable database authority
    appendBatch? := some (appendReportsBatch executable database authority)
    «seal» := sealAttempt executable database authority
    reader := ⟨readPage executable database authority false⟩
  }

/-- Open an ordinary local journal. This mode creates missing databases
but refuses a journal provisioned for a named authority. -/
public def openJournal (executable database : System.FilePath) :
    IO (Journal.Store ByteArray ByteArray ByteArray) := do
  openAt executable (← Hydra.Sql.SQLite.absoluteDatabasePath database) none

private structure Operations where
  journal : Store ByteArray ByteArray ByteArray
  reject : Prelaunch ByteArray ByteArray
  chunks : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray)

-- Keep the representation private while exposing the adapter's own round trip
-- to proofs about the handle returned by openProtected.
private opaque operationsBox (_id : JournalAuthority.Id) : JournalAuthority.Box Operations :=
  ⟨_, id, id, fun _ => rfl⟩

/-- A service handle to one provisioned journal. Every operation checks
that identity within its own transaction, even after a pathname changes. -/
public def Protected (id : JournalAuthority.Id) := (operationsBox id).carrier

variable {id : JournalAuthority.Id}

/-- Producer operations in this protected history. -/
public def Protected.store (handle : Protected id) : Store ByteArray ByteArray ByteArray :=
  Operations.journal ((operationsBox id).get handle)

/-- The operation competing with begin on this same protected journal. -/
public def Protected.prelaunch (handle : Protected id) : Prelaunch ByteArray ByteArray :=
  Operations.reject ((operationsBox id).get handle)

/-- Large report slices in this protected history. -/
public def Protected.reportChunks (handle : Protected id) :
    BlobChunks (ReportHeader ByteArray) (Terminal ByteArray) :=
  Operations.chunks ((operationsBox id).get handle)

/-- Open a previously provisioned service without creating missing storage.
A writable connection lets SQLite recover interrupted transactions. -/
public def openProtected (executable database : System.FilePath) (id : JournalAuthority.Id) :
    IO (Protected id) := do
  let journal ← openAt executable database (some id)
  return (operationsBox id).wrap
    ⟨journal, prelaunchAt executable database (some id), reportChunksAt executable database (some id)⟩

end Hydra.Evaluator.SQLiteJournal
