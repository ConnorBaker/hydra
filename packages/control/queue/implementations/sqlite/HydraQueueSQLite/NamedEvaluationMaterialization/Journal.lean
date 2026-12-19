module

public import HydraCompletionSQLite.ResourceReserved
public import HydraEvaluation.IetsJournal.Reader
public import HydraQueueSQLite.DurableQueue.Cursor
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec
import HydraSqlSQLite.Client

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

public abbrev Seal := Option (Journal.Terminal IetsJournal.TerminalOutcome)

public abbrev Rows := Array (Journal.ReportAt (Iets.Report × String))

/-- The reservation authority and the selection bytes fixed for a sweep. -/
public structure Scope where
  /-- Reservation history supplied by the named authority. -/
  lineage : LedgerLineage
  /-- Exact serialized selection rules pinned when opening the journal. -/
  policy : ByteArray

private def Scope.selected (scope : Scope) : String :=
  s!"EXISTS (SELECT 1 FROM hydra_queue_report_policy WHERE singleton = 1 AND binding = X'{Sql.encodeBlob scope.policy}')"

/-- One selection on the parent request and generation named by the grant.
The citation retains the original producer and placement. -/
public structure Receipt where
  name : List String
  selection : String
  ordinal : Nat
  evidence : String
  request : UInt64
  generation : UInt64
  deriving Lean.ToJson, Lean.FromJson, DecidableEq

/-- Read only the parent inventory. The registry can be ahead after an
interrupted page. Its history must continue through checkpoint commit. -/
public structure Coverage where
  fresh : Except String (Array Receipt)
  observe : IO (Array Receipt)

/-- The checkpoint could not be paired with the registration history. -/
public inductive Unavailable where
  | missingFrontier
  | invalidFrontier
  | missingReceipt
  deriving Repr

/-- Require exact keys and citations, including those from previous pages. -/
public def covered (required observed : Array Receipt) : Except Unavailable Unit := do
  unless required.all (fun item => decide (item ∈ observed)) do throw .missingReceipt

/-- The unfinished, originally granted report obligations under one pinned
materialization policy. -/
public structure Journal where
  /-- Authority and policy rechecked by this handle. -/
  scope : Scope
  /-- Read one page of unfinished grants. After visiting it, advance the
  observed cursor with the returned marker, if present. -/
  readRound : DurableQueue.WindowCursor → Nat → IO (Array RecordedGrant × Option String)
  /-- Recheck eligibility before a further visit in this round. -/
  resume : RecordedGrant → IO Bool
  /-- Restore only the frontier, independently of the number of reports. -/
  position : RecordedGrant → IO Position
  /-- Retrieve first answers for the names appearing on this page. -/
  prior : RecordedGrant → Rows → IO Rows
  /-- Recover the one accepted page whose registration receipts are outstanding. -/
  pending : RecordedGrant → Position → IO (Option (Rows × Seal))
  /-- Accept a page under the current winner before the first external effect. -/
  accept : RecordedGrant → Position → Rows → Seal → IO Unit
  /-- Verify the checkpoint before attempting a new allocation. -/
  verify : RecordedGrant → IO (Array Receipt) → IO Unit
  /-- Append a validated journal page and advance its frontier atomically.
  The caller supplies the exact decoded rows from the confirmed producer,
  after obtaining all corresponding registration receipts. -/
  append : RecordedGrant → Position → Rows → Option (Journal.Terminal IetsJournal.TerminalOutcome) → Coverage → IO Unit
  /-- Observe the attempted range in one read snapshot. A matching frontier
  can include later reports or a newly observed marker. Absence of a match
  gives no permission to overwrite any row. -/
  readback : RecordedGrant → Position → Rows → Option (Journal.Terminal IetsJournal.TerminalOutcome) →
    IO (Option Position)
  /-- Record that the fixed selection policy has no rule for this producer. -/
  finishUnselected : RecordedGrant → IO Unit

private def schema : String := s!"
  CREATE TABLE IF NOT EXISTS hydra_queue_report_policy (
    singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
    binding BLOB NOT NULL
  ) STRICT;
  CREATE TABLE IF NOT EXISTS hydra_queue_report_receipts (
    request_id TEXT NOT NULL, generation TEXT NOT NULL, operation TEXT NOT NULL,
    next_ordinal TEXT NOT NULL, receipts BLOB NOT NULL,
    PRIMARY KEY (request_id, generation, operation),
    FOREIGN KEY (request_id, generation, operation) REFERENCES {tablePrefix}_grants
      (request_id, generation, operation)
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
  CREATE TABLE IF NOT EXISTS hydra_queue_report_pending (
    request_id TEXT NOT NULL, generation TEXT NOT NULL, operation TEXT NOT NULL,
    page BLOB NOT NULL,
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
  CREATE TABLE IF NOT EXISTS hydra_queue_report_selections (
    request_id TEXT NOT NULL, generation TEXT NOT NULL, operation TEXT NOT NULL,
    ordinal TEXT NOT NULL, selection_index INTEGER NOT NULL CHECK (selection_index >= 0),
    receipt BLOB NOT NULL,
    PRIMARY KEY (request_id, generation, operation, selection_index),
    FOREIGN KEY (request_id, generation, operation, ordinal) REFERENCES hydra_queue_report_rows
      (request_id, generation, operation, ordinal)
  ) STRICT;
  CREATE INDEX IF NOT EXISTS hydra_queue_report_first ON hydra_queue_report_rows
    (request_id, generation, operation, name, length(ordinal), ordinal);
  CREATE INDEX IF NOT EXISTS {tablePrefix}_materialization_cursor ON
    {tablePrefix}_grants(length(request_id), request_id, generation, operation)
    WHERE assignment IS NOT NULL AND expected IS NULL;"

-- A superseded grant remains visible only for an accepted page.
private def eligible : String :=
  s!"(EXISTS (SELECT 1 FROM {tablePrefix}_requests r
             WHERE (r.request_id, r.generation, r.winning_operation) =
               (grant_history.request_id, grant_history.generation, grant_history.operation))
        OR EXISTS (SELECT 1 FROM hydra_queue_report_pending p
             WHERE (p.request_id, p.generation, p.operation) =
               (grant_history.request_id, grant_history.generation, grant_history.operation)))"

private structure SQLiteCtx where
  sqlite : System.FilePath
  ledger : System.FilePath
  scope : Scope

private abbrev JournalM := ReaderT SQLiteCtx IO

private def page (maximumRequest : UInt64)
    (after : Option String) (limit : Nat) : JournalM (Array RecordedGrant) := do
  let ctx ← read
  let after ← afterCondition after
  let maximum := toString maximumRequest
  let rows ← SQLiteHistory.queryPinnedWhen ctx.scope.lineage ctx.sqlite ctx.ledger 5000 ctx.scope.selected s!"
    SELECT json_array(request_id, generation, operation, claimant, expected, lower(hex(descriptor)), assignment)
    FROM {tablePrefix}_grants AS grant_history
    WHERE assignment IS NOT NULL AND expected IS NULL
      AND {eligible}
      AND (length(request_id), request_id) <= ({maximum.length}, '{maximum}')
      AND NOT EXISTS (SELECT 1 FROM hydra_queue_materialized_grants AS completed
        WHERE (completed.request_id, completed.generation, completed.operation) =
          (grant_history.request_id, grant_history.generation, grant_history.operation))
      {after}
    ORDER BY length(request_id), request_id, generation, operation LIMIT {limit};"
  if rows.isEmpty then return #[]
  (rows.splitOn "\n").toArray.mapM (fun row => liftM (m := IO) (decodeRecordedGrant row))

-- Include completed grants so that finishing the last one cannot lower the
-- boundary. A delayed grant below the anchor waits for the following round.
private def readRound (maximumRequest : UInt64)
    (cursor : DurableQueue.WindowCursor) (limit : Nat) : JournalM (Array RecordedGrant × Option String) := do
  let ctx ← read
  unless 0 < limit && limit ≤ 32 do
    throw (IO.userError "report grant inventory limit must be in 1 through 32")
  grantRound 0 maximumRequest cursor.after
    (lastRequest (fun sql => SQLiteHistory.queryPinnedWhen ctx.scope.lineage ctx.sqlite ctx.ledger 5000
      ctx.scope.selected sql) "assignment IS NOT NULL AND expected IS NULL" maximumRequest)
    (fun through anchor => (page through anchor limit).run ctx)

private def key (grant : RecordedGrant) : String :=
  s!"{SQLiteHistory.keyCondition grant.call.key} AND operation = '{grant.call.operation}'"

private def exact (grant : RecordedGrant) : IO String := do
  if grant.call.request.expected.isSome then throw (IO.userError "expected the original evaluator grant")
  let descriptor ← Sql.encodeDispatchDescriptor grant.call.request.descriptor
  return s!"{key grant} AND assignment = '{grant.assignment}' AND expected IS NULL
      AND claimant = '{grant.call.request.claimant}' AND descriptor = X'{descriptor}'"

-- An absent cursor means zero only after the original grant and policy
-- have been established in the same snapshot.
private def readGrant (sqlite ledger : System.FilePath) (scope : Scope) (grant : RecordedGrant)
    (sql : String) : IO String := do
  let condition ← exact grant
  SQLiteHistory.queryPinnedWhen scope.lineage sqlite ledger 5000
    s!"{scope.selected} AND EXISTS (SELECT 1 FROM {tablePrefix}_grants WHERE {condition})" sql

private def resume (grant : RecordedGrant) : JournalM Bool := do
  let ctx ← read
  let answer ← readGrant ctx.sqlite ctx.ledger ctx.scope grant s!"
    SELECT {eligible} FROM {tablePrefix}_grants AS grant_history WHERE {key grant};"
  return answer == "1"

private def position (sqlite ledger : System.FilePath) (scope : Scope) (grant : RecordedGrant) : IO Position := do
  let row ← readGrant sqlite ledger scope grant s!"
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

-- Absence on an older nonempty checkpoint cannot establish which keys
-- were confirmed. An empty array is itself a durable, explicit answer.
private def decodeReceipts (line : String) (next : Nat) : Except Unavailable (Array Receipt) := do
  if line.isEmpty then
    if next == 0 then return #[]
    throw .missingFrontier
  let [ordinal, encoded] := line.splitOn ":" | throw .invalidFrontier
  let some bytes := Sql.decodeBlob encoded | throw .invalidFrontier
  let some text := String.fromUTF8? bytes | throw .invalidFrontier
  let .ok items := Lean.Json.parse text >>= Lean.fromJson? (α := Array Receipt) | throw .invalidFrontier
  unless ordinal == toString next && (toJson items).compress == text &&
      items.all (fun r => r.ordinal < next) do throw .invalidFrontier
  return items

private def checked {α} (result : Except Unavailable α) : IO α := do
  match result with
  | .ok value => return value
  | .error reason => throw (IO.userError s!"report registration coverage unavailable ({repr reason})")

-- Compare the moving frontier with the ordered records attached to
-- individual reports, in the same snapshot. Neither table authenticates
-- a replacement of the whole ledger or a coordinated rewrite of both.
private def saved (sqlite ledger : System.FilePath) (scope : Scope) (grant : RecordedGrant)
    (before : Position) : IO (Array Receipt) := do
  let line ← readGrant sqlite ledger scope grant s!"
    SELECT CASE WHEN receipts = CAST(('[' || coalesce((
        SELECT group_concat(CAST(receipt AS TEXT), ',' ORDER BY selection_index)
        FROM hydra_queue_report_selections WHERE {key grant}), '') || ']') AS BLOB)
      THEN next_ordinal || ':' || lower(hex(receipts)) ELSE 'inconsistent' END
      FROM hydra_queue_report_receipts WHERE {key grant};"
  checked (decodeReceipts line before.next)

private def verify (grant : RecordedGrant) (observe : IO (Array Receipt)) : JournalM Unit := do
  let ctx ← read
  let required ← saved ctx.sqlite ctx.ledger ctx.scope grant
    (← position ctx.sqlite ctx.ledger ctx.scope grant)
  if !required.isEmpty then checked (covered required (← observe))

private def nameLiteral (report : Iets.Report) : String :=
  s!"X'{Sql.encodeBlob (toJson report.name).compress.toUTF8}'"

private def prior (sqlite ledger : System.FilePath) (scope : Scope) (grant : RecordedGrant) (rows : Rows) : IO Rows := do
  if rows.isEmpty then return #[]
  let names := String.intercalate "," (rows.toList.map fun row => s!"({nameLiteral row.report.1})")
  let result ← readGrant sqlite ledger scope grant s!"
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

private def complete (grant : RecordedGrant) (observation : String) : IO String := do
  let condition ← exact grant
  return s!"
    INSERT INTO hydra_queue_materialized_grants (request_id, generation, operation, observation)
    SELECT request_id, generation, operation, '{observation}' FROM {tablePrefix}_grants
    WHERE {condition}
    ON CONFLICT DO NOTHING;
    SELECT COALESCE((SELECT observation FROM hydra_queue_materialized_grants WHERE {key grant}
      AND EXISTS (SELECT 1 FROM {tablePrefix}_grants WHERE {condition})), 'unconfirmed');"

private def finishUnselected (grant : RecordedGrant) : JournalM Unit := do
  let ctx ← read
  let observation := "no-selection-rule"
  let status ← SQLiteHistory.queryPinnedWrite ctx.scope.lineage ctx.sqlite ctx.ledger #[s!"
    CREATE TEMP TABLE report_guard (matched INTEGER CHECK (matched = 1));
    INSERT INTO report_guard SELECT {ctx.scope.selected};", ← complete grant observation]
  unless status == observation do
    throw (IO.userError "the named evaluation report checkpoint conflicts with the retained history")

private def marker (terminal : Option (Journal.Terminal IetsJournal.TerminalOutcome)) : String × String :=
  match terminal with
  | none => ("NULL", "NULL")
  | some value => (s!"'{value.reportCount}'", s!"X'{Sql.encodeBlob (IetsJournal.encodeTerminal value.outcome)}'")


-- Only the attempted ordinals are sought, using the grant/ordinal primary
-- key. A later suffix can be arbitrarily long. The first answer by name
-- would conflate a duplicate with a missing or different later occurrence.
private def readbackQuery (scope : Scope) (condition : String) (grant : RecordedGrant) (rows : Rows) : String :=
  let checks := String.join (rows.toList.map fun row => s!"
      AND EXISTS (SELECT 1 FROM hydra_queue_report_rows WHERE {key grant}
        AND ordinal = '{row.ordinal}' AND name = {nameLiteral row.report.1}
        AND report = X'{Sql.encodeBlob (IetsJournal.encodeReport row.report)}')")
  s!"
    SELECT next_ordinal || ':' || coalesce(report_count, '') || ':' || lower(hex(outcome))
    FROM hydra_queue_report_cursor WHERE {key grant}
      AND EXISTS (SELECT 1 FROM {tablePrefix}_grants WHERE {condition})
      AND {scope.selected}
      AND (SELECT observation FROM hydra_queue_materialized_grants WHERE {key grant})
        IS CASE WHEN next_ordinal = report_count THEN next_ordinal END
      {checks};"

-- Readback also requires canonical cursor text and the exact encoded
-- marker. A second writer may have introduced this marker after our poll.
private def decodeFrontier (line : String) : Option Position := do
  let [ordinal, count, outcome] := line.splitOn ":" | none
  let next ← ordinal.toNat?
  guard (toString next == ordinal)
  if count.isEmpty && outcome.isEmpty then return ⟨next, none⟩
  let bound ← count.toNat?
  let value ← (IetsJournal.decodeTerminal (← Sql.decodeBlob outcome)).toOption
  guard (next ≤ bound && value.validReportCount bound && toString bound == count &&
    Sql.encodeBlob (IetsJournal.encodeTerminal value) == outcome)
  return ⟨next, some ⟨bound, value⟩⟩

private def checkRange (before : Position) (rows : Rows) (terminal : Seal) (line : String) :
    Option Position := do
  let after ← decodeFrontier line
  guard (rows.all fun r =>
    decide ((IetsJournal.decodeReport (IetsJournal.encodeReport r.report)).toOption = some r.report))
  guard (rows.toList.map (·.ordinal) = List.range' before.next rows.size)
  guard (before.next + rows.size ≤ after.next)
  guard (before.terminal = none ∨ before.terminal = terminal)
  guard (terminal = none ∨ after.terminal = terminal)
  guard (rows.size > 0 ∨ (before.terminal = none ∧ terminal ≠ none))
  return after

private def readback (sqlite ledger : System.FilePath) (scope : Scope) (grant : RecordedGrant)
    (before : Position) (rows : Rows) (terminal : Seal) : IO (Option Position) := do
  -- The selected reader accepts at most 256 reports per visit.
  if rows.size > 256 then return none
  let condition ← exact grant
  let line ← SQLiteHistory.queryPinned scope.lineage sqlite ledger
    (readbackQuery scope condition grant rows)
  return checkRange before rows terminal line

-- Keep the original interruption visible even on an exact match. Another
-- writer may have published the same page or continued beyond it.
private def interrupted (observe : IO (Option Position)) (cause : IO.Error) : IO Unit := do
  match ← observe.toBaseIO with
  | .ok (some pos) =>
    throw (IO.userError s!"{cause} (matching report page retained at cursor {pos.next})")
  | _ => throw cause

private def validateMarker (before : Position) (terminal : Seal) (next : Nat) : IO Unit := do
  if before.terminal.isSome && before.terminal != terminal then
    throw (IO.userError "changed evaluator terminal")
  if let some value := terminal then
    unless next ≤ value.reportCount && value.outcome.validReportCount value.reportCount do
      throw (IO.userError "invalid evaluator terminal bound")

private def validatePage (before : Position) (rows : Rows) (terminal : Seal) : IO Unit := do
  unless rows.size ≤ 256 && (!rows.isEmpty || (before.terminal.isNone &&
      terminal.any (·.reportCount == before.next))) do
    throw (IO.userError "invalid evaluator page size")
  for row in rows, i in [:rows.size] do
    unless row.ordinal == before.next + i &&
        (IetsJournal.decodeReport (IetsJournal.encodeReport row.report)).toOption = some row.report do
      throw (IO.userError "invalid evaluator report or ordinal")
  validateMarker before terminal (before.next + rows.size)

-- One immutable page per original grant. The exact descriptor identifies
-- the attempt and input. Consecutive ordinals follow from the start.
private abbrev Marker := Option (Nat × String)
private abbrev Payload := Nat × Marker × Array String × Marker

private def encodeMarker (terminal : Seal) : Marker :=
  terminal.map fun m => (m.reportCount, Sql.encodeBlob (IetsJournal.encodeTerminal m.outcome))

private def payload (before : Position) (rows : Rows) (terminal : Seal) : String :=
  let data : Payload := (before.next, encodeMarker before.terminal, rows.map (·.report.2), encodeMarker terminal)
  Sql.encodeBlob (toJson data).compress.toUTF8

private def pending (grant : RecordedGrant) (before : Position) :
    JournalM (Option (Rows × Seal)) := do
  let ctx ← read
  let line ← readGrant ctx.sqlite ctx.ledger ctx.scope grant s!"
    SELECT lower(hex(page)) FROM hydra_queue_report_pending WHERE {key grant};"
  if line.isEmpty then return none
  let invalid := IO.userError "invalid pending evaluator report page"
  let some bytes := Sql.decodeBlob line | throw invalid
  let some text := String.fromUTF8? bytes | throw invalid
  let .ok (start, prior, lines, marker) := Lean.Json.parse text >>= Lean.fromJson? (α := Payload)
    | throw invalid
  unless start == before.next && prior == encodeMarker before.terminal do throw invalid
  let mut rows : Rows := #[]
  for raw in lines do
    rows := rows.push ⟨start + rows.size, ← IO.ofExcept (IetsJournal.decodeReport raw.toUTF8)⟩
  let terminal ← marker.mapM fun (count, encoded) => do
    let some outcome := Sql.decodeBlob encoded | throw invalid
    return Journal.Terminal.mk count (← IO.ofExcept (IetsJournal.decodeTerminal outcome))
  validatePage before rows terminal
  unless line == payload before rows terminal do throw invalid
  return some (rows, terminal)

-- The writer lock orders admission with replacement. The winner remains
-- recorded after settlement. A hold by itself grants no report authority.
private def accept (grant : RecordedGrant) (before : Position) (rows : Rows) (terminal : Seal) :
    JournalM Unit := do
  let ctx ← read
  validatePage before rows terminal
  let condition ← exact grant
  let (count, outcome) := marker before.terminal
  let original := if before.next == 0 && before.terminal.isNone then
    s!"NOT EXISTS (SELECT 1 FROM hydra_queue_report_cursor WHERE {key grant})" else "0"
  let result ← SQLiteHistory.queryPinnedLines ctx.scope.lineage ctx.sqlite ctx.ledger s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_queue_report_pending
      SELECT request_id, generation, operation, X'{payload before rows terminal}' FROM {tablePrefix}_grants
      WHERE {condition} AND {ctx.scope.selected}
        AND EXISTS (SELECT 1 FROM {tablePrefix}_requests WHERE {SQLiteHistory.keyCondition grant.call.key}
          AND winning_operation = '{grant.call.operation}')
        AND NOT EXISTS (SELECT 1 FROM hydra_queue_materialized_grants WHERE {key grant})
        AND ({original} OR EXISTS (SELECT 1 FROM hydra_queue_report_cursor WHERE {key grant}
          AND next_ordinal = '{before.next}' AND report_count IS {count} AND outcome IS {outcome}));
    SELECT changes();
    COMMIT;"
  unless result == "1" do throw (IO.userError "superseded evaluator or changed report frontier")

private def writePage (sqlite ledger : System.FilePath) (scope : Scope) (grant : RecordedGrant) (before : Position)
    (rows : Rows) (terminal : Seal) (coverage : Coverage) : IO Unit := do
  let next := before.next + rows.size
  for row in rows, i in [:rows.size] do
    unless row.ordinal == before.next + i do throw (IO.userError "nonconsecutive evaluator report page")
  validateMarker before terminal next
  let retained ← saved sqlite ledger scope grant before
  let fresh ← IO.ofExcept coverage.fresh
  unless fresh.all (fun r => before.next ≤ r.ordinal && r.ordinal < next) do
    throw (IO.userError "registration outside the attempted report page")
  let required := retained ++ fresh
  if !required.isEmpty then checked (covered required (← coverage.observe))
  -- A narrower retry consumes only an exact prefix. Compare the entire
  -- accepted page inside the writer transaction before retaining its tail.
  let some (accepted, sealAtAdmission) ← (pending grant before).run ⟨sqlite, ledger, scope⟩
    | throw (IO.userError "missing pending evaluator page")
  unless terminal = sealAtAdmission && (accepted.isEmpty || !rows.isEmpty) &&
      rows.toList.map (fun r => (r.ordinal, r.report)) =
        (accepted.take rows.size).toList.map (fun r => (r.ordinal, r.report)) do
    throw (IO.userError "changed pending evaluator page")
  let remaining := accepted.extract rows.size
  let consume := if remaining.isEmpty then "DELETE FROM hydra_queue_report_pending"
    else s!"UPDATE hydra_queue_report_pending SET page = X'{payload ⟨next, terminal⟩ remaining terminal}'"
  let receipts := Sql.encodeBlob (toJson required).compress.toUTF8
  let (count, outcome) := marker terminal
  let (oldCount, oldOutcome) := marker before.terminal
  let insert := String.join (rows.toList.map fun row => s!"
    INSERT INTO hydra_queue_report_rows
    SELECT request_id, generation, operation, '{row.ordinal}', {nameLiteral row.report.1},
      X'{Sql.encodeBlob (IetsJournal.encodeReport row.report)}'
    FROM hydra_queue_report_cursor WHERE {key grant};")
  let selections := String.join (fresh.toList.zipIdx retained.size |>.map fun (item, index) => s!"
    INSERT INTO hydra_queue_report_selections VALUES
      ('{grant.call.key.request}', '{grant.call.key.generation}', '{grant.call.operation}',
        '{item.ordinal}', {index}, X'{Sql.encodeBlob (toJson item).compress.toUTF8}');")
  let done := terminal.any (·.reportCount == next)
  let closing ← if done then complete grant (toString next) else pure "SELECT 'open';"
  -- Check the predecessor inside the writer transaction. A racing stale
  -- process cannot rewind the frontier or replace a first marker.
  -- A failed statement need not stop the SQLite shell within a single
  -- argument. Keep COMMIT in its own command so -bail rolls back the whole
  -- transaction on any failed guard, row insertion or completion.
  let condition ← exact grant
  let commands := #[s!"
    INSERT INTO hydra_queue_report_cursor
      SELECT request_id, generation, operation, '0', NULL, NULL FROM {tablePrefix}_grants
      WHERE {condition} ON CONFLICT DO NOTHING;
    CREATE TEMP TABLE report_guard (advanced INTEGER CHECK (advanced = 1));
    {consume} WHERE {key grant} AND page = X'{payload before accepted terminal}';
    INSERT INTO report_guard VALUES (changes());
    UPDATE hydra_queue_report_cursor SET next_ordinal = '{next}', report_count = {count}, outcome = {outcome}
      WHERE {key grant} AND next_ordinal = '{before.next}'
        AND report_count IS {oldCount} AND outcome IS {oldOutcome}
        AND EXISTS (SELECT 1 FROM {tablePrefix}_grants WHERE {condition})
        AND {scope.selected}
        AND NOT EXISTS (SELECT 1 FROM hydra_queue_materialized_grants WHERE {key grant});
    INSERT INTO report_guard VALUES (changes());
    INSERT INTO hydra_queue_report_receipts VALUES
      ('{grant.call.key.request}', '{grant.call.key.generation}', '{grant.call.operation}', '{next}', X'{receipts}')
      ON CONFLICT (request_id, generation, operation) DO UPDATE SET
        next_ordinal = excluded.next_ordinal, receipts = excluded.receipts;", insert ++ selections, closing]
  let status ← SQLiteHistory.queryPinnedWrite scope.lineage sqlite ledger commands
  unless status == (if done then toString next else "open") do
    throw (IO.userError "the named evaluation report checkpoint conflicts with the retained history")

private def append (sqlite ledger : System.FilePath) (scope : Scope) (grant : RecordedGrant)
    (before : Position) (rows : Rows) (terminal : Seal) (coverage : Coverage) : IO Unit := do
  match ← (writePage sqlite ledger scope grant before rows terminal coverage).toBaseIO with
  | .ok () => return
  | .error cause => interrupted (readback sqlite ledger scope grant before rows terminal) cause

private def handle (sqlite ledger : System.FilePath) (scope : Scope) (maximumRequest : UInt64) : Journal :=
  let ctx : SQLiteCtx := ⟨sqlite, ledger, scope⟩
  ⟨scope, fun cursor limit => (readRound maximumRequest cursor limit).run ctx,
    fun grant => (resume grant).run ctx,
    position sqlite ledger scope, prior sqlite ledger scope,
    fun grant before => (pending grant before).run ctx,
    fun grant before rows terminal => (accept grant before rows terminal).run ctx,
    fun grant observe => (verify grant observe).run ctx,
    append sqlite ledger scope, readback sqlite ledger scope,
    fun grant => (finishUnselected grant).run ctx⟩

/-- Use the reservation store's existing history. Never provision a replacement
identity at the report path. Pin the policy before scanning any grants. -/
public def openJournal (sqlite ledger : System.FilePath) (scope : Scope) (maximumRequest : UInt64) :
    IO Journal := do
  unless scope.lineage.domain == tablePrefix do throw (IO.userError "expected the named reservation ledger")
  let policy := Sql.encodeBlob scope.policy
  let status ← SQLiteHistory.queryPinnedWrite scope.lineage sqlite ledger #[schema, s!"
    INSERT INTO hydra_queue_report_policy VALUES (1, X'{policy}') ON CONFLICT DO NOTHING;
    SELECT CASE WHEN binding = X'{policy}' THEN 'ready' ELSE 'different' END
      FROM hydra_queue_report_policy WHERE singleton = 1;"]
  unless status == "ready" do
    throw (IO.userError "the named evaluation ledger belongs to a different report selection policy")
  return handle sqlite ledger scope maximumRequest

end Hydra.Controller.NamedEvaluationMaterialization.SQLite
