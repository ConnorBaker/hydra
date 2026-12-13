module

public import Hydra.Completion.ResourceReservedSQLite
public import Hydra.Evaluator.IetsJournal
public import Hydra.Controller.DurableQueue.SQLiteCursor
import all Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.SQLiteHistory
import Hydra.Completion.Sql

/-! The report observer keeps its own checkpoint over retained grant history.
It can finish reading an attempt after its physical capacity was released. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.SQLite

open Hydra.Completion
open Hydra.Completion.ResourceReservedSQLite
open Hydra.Evaluator
open Lean (toJson)

/-- A position in an exact grant's journal. The first marker can precede
the last report by arbitrarily many visits. -/
public structure Position where
  next : Nat
  terminal : Option (Journal.Terminal IetsJournal.TerminalOutcome)

public abbrev Rows := Array (Journal.ReportAt (Iets.Report × String))

/-- The unfinished, originally granted report obligations under one pinned
materialization policy. -/
public structure Journal where
  /-- Read one page of unfinished grants. After visiting it, advance the
  observed cursor with the returned marker, if present. -/
  readRound : DurableQueue.WindowCursor → Nat → IO (Array RecordedGrant × Option String)
  /-- Restore only the frontier, independently of the number of reports. -/
  position : RecordedGrant → IO Position
  /-- Retrieve first answers for the names appearing on this page. -/
  prior : RecordedGrant → Rows → IO Rows
  /-- Append a validated journal page and advance its frontier atomically.
  The caller supplies the exact decoded rows from the confirmed producer,
  after obtaining all corresponding registration receipts. -/
  append : RecordedGrant → Position → Rows → Option (Journal.Terminal IetsJournal.TerminalOutcome) → IO Unit
  /-- Record that the fixed selection policy has no rule for this producer. -/
  finishUnselected : RecordedGrant → IO Unit

private def schema : String := s!"
  CREATE TABLE IF NOT EXISTS hydra_queue_report_policy (
    singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
    binding BLOB NOT NULL
  ) STRICT;
  CREATE TABLE IF NOT EXISTS hydra_queue_materialized_grants (
    request_id TEXT NOT NULL,
    generation TEXT NOT NULL,
    operation TEXT NOT NULL,
    observation TEXT NOT NULL,
    PRIMARY KEY (request_id, generation, operation),
    FOREIGN KEY (request_id, generation, operation) REFERENCES {tablePrefix}_grants
      (request_id, generation, operation)
  ) STRICT;
  CREATE TABLE IF NOT EXISTS hydra_queue_report_cursor (
    request_id TEXT NOT NULL, generation TEXT NOT NULL, operation TEXT NOT NULL,
    next_ordinal TEXT NOT NULL, report_count TEXT, outcome BLOB,
    CHECK ((report_count IS NULL) = (outcome IS NULL)),
    PRIMARY KEY (request_id, generation, operation),
    FOREIGN KEY (request_id, generation, operation) REFERENCES {tablePrefix}_grants
      (request_id, generation, operation)
  ) STRICT;
  CREATE TABLE IF NOT EXISTS hydra_queue_report_rows (
    request_id TEXT NOT NULL, generation TEXT NOT NULL, operation TEXT NOT NULL,
    ordinal TEXT NOT NULL, name BLOB NOT NULL, report BLOB NOT NULL,
    PRIMARY KEY (request_id, generation, operation, ordinal),
    FOREIGN KEY (request_id, generation, operation) REFERENCES hydra_queue_report_cursor
      (request_id, generation, operation)
  ) STRICT;
  CREATE INDEX IF NOT EXISTS hydra_queue_report_first ON hydra_queue_report_rows
    (request_id, generation, operation, name, length(ordinal), ordinal);
  CREATE INDEX IF NOT EXISTS {tablePrefix}_materialization_cursor ON
    {tablePrefix}_grants(length(request_id), request_id, generation, operation)
    WHERE assignment IS NOT NULL AND expected IS NULL;"

private def page (sqlite ledger : System.FilePath) (maximumRequest : UInt64)
    (after : Option String) (limit : Nat) : IO (Array RecordedGrant) := do
  let after ← afterCondition after
  let maximum := toString maximumRequest
  let rows ← SQLiteHistory.query sqlite ledger s!"
    SELECT json_array(request_id, generation, operation, claimant, expected, lower(hex(descriptor)), assignment)
    FROM {tablePrefix}_grants AS grant_history
    WHERE assignment IS NOT NULL AND expected IS NULL
      AND (length(request_id), request_id) <= ({maximum.length}, '{maximum}')
      AND NOT EXISTS (SELECT 1 FROM hydra_queue_materialized_grants AS completed
        WHERE (completed.request_id, completed.generation, completed.operation) =
          (grant_history.request_id, grant_history.generation, grant_history.operation))
      {after}
    ORDER BY length(request_id), request_id, generation, operation LIMIT {limit};"
  if rows.isEmpty then return #[]
  (rows.splitOn "\n").toArray.mapM decodeRecordedGrant

private structure Round where
  after : String
  through : UInt64
  deriving Lean.FromJson, Lean.ToJson

-- Include completed grants so that finishing the last one cannot lower the
-- boundary. A delayed grant below the anchor waits for the following round.
private def latest (sqlite ledger : System.FilePath) (maximumRequest : UInt64) : IO (Option UInt64) := do
  let maximum := toString maximumRequest
  -- Separate seeks keep the expression index usable even when the ledger
  -- contains a long suffix of realization grants of the same digit length.
  let row ← SQLiteHistory.query sqlite ledger s!"
    WITH originals AS (
      SELECT request_id FROM {tablePrefix}_grants WHERE assignment IS NOT NULL AND expected IS NULL
    )
    SELECT COALESCE(
      (SELECT request_id FROM originals
       WHERE length(request_id) = {maximum.length} AND request_id <= '{maximum}'
       ORDER BY request_id DESC LIMIT 1),
      (SELECT request_id FROM originals
       WHERE length(request_id) < {maximum.length}
       ORDER BY length(request_id) DESC, request_id DESC LIMIT 1));"
  if row.isEmpty then return none
  return some (← ReservedSQLite.decodeUInt64 row)

-- Save the upper bound and the exact last tuple together. Only an empty
-- suffix starts another round, since a grant can finish between reads.
private def readRound (sqlite ledger : System.FilePath) (maximumRequest : UInt64)
    (cursor : DurableQueue.WindowCursor) (limit : Nat) : IO (Array RecordedGrant × Option String) := do
  unless 0 < limit && limit ≤ 32 do
    throw (IO.userError "report grant inventory limit must be in 1 through 32")
  if let some encoded := cursor.after then
    let round : Round ← IO.ofExcept (Lean.Json.parse encoded >>= Lean.fromJson?)
    unless round.through ≤ maximumRequest do
      throw (IO.userError "report scan exceeds the evaluation request range")
    let rows ← page sqlite ledger round.through (some round.after) limit
    if let some last := rows.back? then
      return (rows, some (toJson { round with after := last.anchor }).compress)
  let some through ← latest sqlite ledger maximumRequest | return (#[], none)
  let rows ← page sqlite ledger through none limit
  return (rows, rows.back?.map fun last => (toJson (⟨last.anchor, through⟩ : Round)).compress)

private def key (grant : RecordedGrant) : String :=
  s!"{SQLiteHistory.keyCondition grant.call.key} AND operation = '{grant.call.operation}'"

private def position (sqlite ledger : System.FilePath) (grant : RecordedGrant) : IO Position := do
  let row ← SQLiteHistory.query sqlite ledger s!"
    SELECT next_ordinal || ':' || coalesce(report_count, '') || ':' || lower(hex(outcome))
    FROM hydra_queue_report_cursor WHERE {key grant};"
  if row.isEmpty then return ⟨0, none⟩
  let invalid := IO.userError "invalid retained report frontier"
  let [next, count, outcome] := row.splitOn ":" | throw invalid
  let some next := next.toNat? | throw invalid
  if count.isEmpty && outcome.isEmpty then return ⟨next, none⟩
  let some count := count.toNat? | throw invalid
  let some bytes := Sql.decodeBlob outcome | throw invalid
  let outcome ← IO.ofExcept (IetsJournal.decodeTerminal bytes)
  unless next ≤ count && outcome.validReportCount count do throw invalid
  return ⟨next, some ⟨count, outcome⟩⟩

private def nameLiteral (report : Iets.Report) : String :=
  s!"X'{Sql.encodeBlob (toJson report.name).compress.toUTF8}'"

private def prior (sqlite ledger : System.FilePath) (grant : RecordedGrant) (rows : Rows) : IO Rows := do
  if rows.isEmpty then return #[]
  let names := String.intercalate "," (rows.toList.map fun row => s!"({nameLiteral row.report.1})")
  let result ← SQLiteHistory.query sqlite ledger s!"
    WITH sought(target) AS (VALUES {names})
    SELECT (SELECT ordinal || ':' || lower(hex(report)) FROM hydra_queue_report_rows
      WHERE {key grant} AND name = target ORDER BY length(ordinal), ordinal LIMIT 1)
    FROM sought;"
  let mut answers := #[]
  for line in result.splitOn "\n" do
    if line.isEmpty then continue
    let invalid := IO.userError "invalid retained report row"
    let [ordinal, report] := line.splitOn ":" | throw invalid
    let some ordinal := ordinal.toNat? | throw invalid
    let some bytes := Sql.decodeBlob report | throw invalid
    answers := answers.push ⟨ordinal, ← IO.ofExcept (IetsJournal.decodeReport bytes)⟩
  return answers

private def exact (grant : RecordedGrant) : IO String := do
  let descriptor ← Sql.encodeDispatchDescriptor grant.call.request.descriptor
  return s!"{key grant} AND assignment = '{grant.assignment}' AND expected IS NULL
      AND claimant = '{grant.call.request.claimant}' AND descriptor = X'{descriptor}'"

private def complete (grant : RecordedGrant) (observation : String) : IO String := do
  let condition ← exact grant
  return s!"
    INSERT INTO hydra_queue_materialized_grants (request_id, generation, operation, observation)
    SELECT request_id, generation, operation, '{observation}' FROM {tablePrefix}_grants
    WHERE {condition}
    ON CONFLICT DO NOTHING;
    SELECT COALESCE((SELECT observation FROM hydra_queue_materialized_grants WHERE {key grant}
      AND EXISTS (SELECT 1 FROM {tablePrefix}_grants WHERE {condition})), 'unconfirmed');"

private def finishUnselected (sqlite ledger : System.FilePath) (grant : RecordedGrant) : IO Unit := do
  let observation := "no-selection-rule"
  let status ← SQLiteHistory.query sqlite ledger s!"
    BEGIN IMMEDIATE;
    {← complete grant observation}
    COMMIT;"
  unless status == observation do
    throw (IO.userError "the named evaluation report checkpoint conflicts with the retained history")

private def marker (terminal : Option (Journal.Terminal IetsJournal.TerminalOutcome)) : String × String :=
  match terminal with
  | none => ("NULL", "NULL")
  | some value => (s!"'{value.reportCount}'", s!"X'{Sql.encodeBlob (IetsJournal.encodeTerminal value.outcome)}'")

private def append (sqlite ledger : System.FilePath) (grant : RecordedGrant) (before : Position)
    (rows : Rows) (terminal : Option (Journal.Terminal IetsJournal.TerminalOutcome)) : IO Unit := do
  let next := before.next + rows.size
  for row in rows, i in [:rows.size] do
    unless row.ordinal == before.next + i do throw (IO.userError "nonconsecutive evaluator report page")
  if before.terminal.isSome && before.terminal != terminal then
    throw (IO.userError "changed evaluator terminal")
  if let some value := terminal then
    unless next ≤ value.reportCount && value.outcome.validReportCount value.reportCount do
      throw (IO.userError "invalid evaluator terminal bound")
  let (count, outcome) := marker terminal
  let (oldCount, oldOutcome) := marker before.terminal
  let insert := String.join (rows.toList.map fun row => s!"
    INSERT INTO hydra_queue_report_rows
    SELECT request_id, generation, operation, '{row.ordinal}', {nameLiteral row.report.1},
      X'{Sql.encodeBlob (IetsJournal.encodeReport row.report)}'
    FROM hydra_queue_report_cursor WHERE {key grant};")
  let done := terminal.any (·.reportCount == next)
  let closing ← if done then complete grant (toString next) else pure "SELECT 'open';"
  -- Check the predecessor inside the writer transaction. A racing stale
  -- process cannot rewind the frontier or replace a first marker.
  let status ← SQLiteHistory.query sqlite ledger s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_queue_report_cursor
      SELECT request_id, generation, operation, '0', NULL, NULL FROM {tablePrefix}_grants
      WHERE {← exact grant} ON CONFLICT DO NOTHING;
    CREATE TEMP TABLE report_guard (advanced INTEGER CHECK (advanced = 1));
    UPDATE hydra_queue_report_cursor SET next_ordinal = '{next}', report_count = {count}, outcome = {outcome}
      WHERE {key grant} AND next_ordinal = '{before.next}'
        AND report_count IS {oldCount} AND outcome IS {oldOutcome}
        AND EXISTS (SELECT 1 FROM {tablePrefix}_grants WHERE {← exact grant})
        AND NOT EXISTS (SELECT 1 FROM hydra_queue_materialized_grants WHERE {key grant});
    INSERT INTO report_guard VALUES (changes());
    {insert}
    {closing}
    COMMIT;"
  unless status == (if done then toString next else "open") do
    throw (IO.userError "the named evaluation report checkpoint conflicts with the retained history")

/-- Pin the immutable selection policy before observing any grant. The
initialized named ledger and registration binding belong to the caller. -/
public def openJournal (sqlite ledger : System.FilePath) (maximumRequest : UInt64)
    (policy : ByteArray) : IO Journal := do
  let policy := Sql.encodeBlob policy
  let status ← SQLiteHistory.query sqlite ledger s!"
    BEGIN IMMEDIATE;
    {schema}
    INSERT INTO hydra_queue_report_policy VALUES (1, X'{policy}') ON CONFLICT DO NOTHING;
    SELECT CASE WHEN binding = X'{policy}' THEN 'ready' ELSE 'different' END
      FROM hydra_queue_report_policy WHERE singleton = 1;
    COMMIT;"
  unless status == "ready" do
    throw (IO.userError "the named evaluation ledger belongs to a different report selection policy")
  return ⟨readRound sqlite ledger maximumRequest, position sqlite ledger, prior sqlite ledger,
    append sqlite ledger, finishUnselected sqlite ledger⟩

end Hydra.Controller.NamedEvaluationMaterialization.SQLite
