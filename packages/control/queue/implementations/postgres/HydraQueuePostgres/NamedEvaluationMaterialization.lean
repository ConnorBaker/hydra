module

public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
public import HydraCompletionPostgres.ResourceReserved
import HydraEvaluation.IetsJournal.Reader
import HydraSqlApi.Batch
import HydraQueuePostgres.Cursor

/-! Report checkpoints on the named PostgreSQL ledger. They observe an
original grant after release as well as before it. They neither assign
work nor attest registration of the corresponding realization intents. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Hydra.Evaluator Checkpoint DurableQueue
open Lean (fromJson? Json)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- The same authorized pool, ledger and selection used on every operation. -/
public structure Scope where
  /-- Identity obtained from the original reservation authority. -/
  lineage : LedgerLineage
  /-- Named resource pool. -/
  pool : String
  /-- Provisioned limits, compared in canonical order. -/
  limits : Array ResourceReservation.Limit
  /-- Commitment to ordinary or managed launch mode. -/
  mode : Mode
  /-- Exact encoded selection policy. -/
  policy : ByteArray

private abbrev blob := PostgresSql.sqlBytes

private def pool (scope : Scope) : Except String String := do
  let identity ← PostgresSql.verifyLineage scope.lineage table "invalid report ledger"
  let w := HeldPage.window scope.lineage scope.pool scope.limits 0 0 scope.mode
  return s!"p.singleton AND uuid_send(p.lineage) = {blob identity} AND p.binding = {blob w.binding}"

/-- Install once on the named ledger. Normal reads and writes never recreate
tables or acquire a new policy. Protect this history together with the pool. -/
public def provision (tx : Tx) (scope : Scope) : IO Unit := do
  let guard ← IO.ofExcept (pool scope)
  PostgresSql.checkReply tx s!"
    CREATE TABLE {table}.report_policy (singleton boolean PRIMARY KEY CHECK (singleton), lineage uuid NOT NULL, binding bytea NOT NULL, policy bytea NOT NULL);
    CREATE TABLE {table}.report_cursor (
      request_id numeric(20,0), generation numeric(20,0), operation numeric(20,0),
      frontier numeric NOT NULL DEFAULT 0, total numeric, outcome bytea, pending bytea,
      CHECK (frontier >= 0 AND scale(frontier) = 0), CHECK ((total IS NULL) = (outcome IS NULL)), CHECK (total >= frontier AND scale(total) = 0),
      PRIMARY KEY (request_id, generation, operation),
      FOREIGN KEY (request_id, generation, operation) REFERENCES {table}.recoverable_grants (request_id, generation, operation));
    CREATE TABLE {table}.report_rows (
      request_id numeric(20,0), generation numeric(20,0), operation numeric(20,0),
      ordinal numeric NOT NULL CHECK (ordinal >= 0 AND scale(ordinal) = 0), report bytea NOT NULL, name bytea NOT NULL,
      previous numeric GENERATED ALWAYS AS (CASE WHEN ordinal > 0 THEN ordinal - 1 END) STORED,
      PRIMARY KEY (request_id, generation, operation, ordinal),
      FOREIGN KEY (request_id, generation, operation, previous) REFERENCES {table}.report_rows (request_id, generation, operation, ordinal),
      FOREIGN KEY (request_id, generation, operation) REFERENCES {table}.report_cursor (request_id, generation, operation));
    CREATE INDEX ON {table}.report_rows (request_id, generation, operation, sha256(name), ordinal);
    DO $install$ BEGIN
      INSERT INTO {table}.report_policy SELECT true, p.lineage, p.binding, {blob scope.policy} FROM {table}.pool p WHERE {guard};
      IF NOT FOUND THEN RAISE EXCEPTION 'missing named pool or changed binding'; END IF;
    END $install$; SELECT 'installed'" "installed" "unconfirmed checkpoint installation"

private def key (g : Grant) := s!"{g.call.key.request}, {g.call.key.generation}, {g.call.operation}"
private def atKey (g : Grant) (qualifier : String) :=
  s!"({qualifier}.request_id, {qualifier}.generation, {qualifier}.operation) = ({key g})"

private def exact (scope : Scope) (g : Grant) : Except String String := do
  let guard ← pool scope
  let _ ← g.work
  return s!"EXISTS (SELECT 1 FROM {table}.pool p JOIN {table}.report_policy b
      ON b.singleton AND b.lineage = p.lineage AND b.binding = p.binding
      CROSS JOIN {table}.recoverable_grants g
      WHERE {guard} AND b.policy = {blob scope.policy} AND {atKey g "g"}
        AND g.claimant = {g.call.request.claimant} AND g.expected IS NULL
        AND g.descriptor = {blob g.call.request.descriptor.toUTF8} AND g.assignment = {g.assignment})"

private def marker (p : Position) : String × String :=
  match p.terminal with
  | none => ("NULL", "NULL")
  | some m => (toString m.reportCount, blob (IetsJournal.encodeTerminal m.outcome))

private def cursorAt (g : Grant) (before : Position) : String :=
  let (prior, previous) := marker before
  s!"{atKey g "c"} AND c.frontier = {before.next}
    AND c.total IS NOT DISTINCT FROM {prior} AND c.outcome IS NOT DISTINCT FROM {previous}"

/-- Reparse the proposed original lines and check terminal codec and count
before treating the bytes as the supplied reports and marker. -/
public def canonical (r : Range) : Bool :=
  r.page.terminal.all (fun m => m.outcome.validReportCount m.reportCount &&
    decide ((IetsJournal.decodeTerminal (IetsJournal.encodeTerminal m.outcome)).toOption = some m.outcome)) &&
  r.page.reports.all (fun row =>
    decide ((IetsJournal.decodeReport row.report.2.toUTF8).toOption = some row.report))

private def validate (g : Grant) (r : Range) : Except String Unit := do
  unless r.page.reports.size ≤ 256 && canonical r && r.valid (← g.work) do throw "invalid report checkpoint range"

/-- Observe the provisioned report format and column permissions on the
actual write route. The original schema supports ordinal-zero readback
but lacks the name bytes and generated predecessor used by new appends.
Assume a protected, unchanged schema and writer across the later effects. -/
public def writerStatement (scope : Scope) (g : Grant) : Except String String := do
  let guard ← exact scope g
  return s!"SELECT 'appendable' WHERE {guard} AND current_setting('transaction_read_only') = 'off'
    AND EXISTS (SELECT FROM pg_attribute WHERE attrelid = '{table}.report_cursor'::regclass AND NOT attisdropped
      AND attname = 'pending' AND atttypid = 'bytea'::regtype AND attgenerated = '' AND NOT attnotnull
      AND has_column_privilege(attrelid, attnum, 'SELECT') AND has_column_privilege(attrelid, attnum, 'UPDATE'))
    AND (SELECT count(*) = 6 FROM pg_attribute WHERE attrelid = '{table}.report_cursor'::regclass AND NOT attisdropped
      AND attgenerated = '' AND has_column_privilege(attrelid, attnum, 'SELECT')
      AND ((attname IN ('request_id','generation','operation') AND has_column_privilege(attrelid, attnum, 'INSERT'))
        OR (attname IN ('frontier','total','outcome') AND has_column_privilege(attrelid, attnum, 'UPDATE'))))
    AND (SELECT count(*) = 6 FROM pg_attribute WHERE attrelid = '{table}.report_rows'::regclass AND NOT attisdropped AND attnotnull AND attgenerated = ''
      AND ((attname IN ('report','name') AND atttypid = 'bytea'::regtype) OR (attname IN ('request_id','generation','operation','ordinal') AND atttypid = 'numeric'::regtype))
      AND has_column_privilege(attrelid, attnum, 'INSERT') AND has_column_privilege(attrelid, attnum, 'SELECT'))
    AND EXISTS (SELECT FROM pg_attribute WHERE attrelid = '{table}.report_rows'::regclass AND NOT attisdropped
      AND attname = 'previous' AND atttypid = 'numeric'::regtype AND attgenerated = 's')"

/-- Refuse an unsupported ledger before requesting a child registration
when a new report row is needed. Replay skips the report writer check. -/
public def preflight (tx : Tx) (scope : Scope) (g : Grant) (needed : Bool) : IO Unit := do
  if needed then
    let sql ← IO.ofExcept (writerStatement scope g)
    unless (← tx sql false) == "appendable" do throw (IO.userError "unsupported report checkpoint writer")

private def winner (g : Grant) :=
  s!"PERFORM FROM {table}.recoverable_requests
       WHERE request_id = {g.call.key.request} AND generation = {g.call.key.generation}
         AND winning_operation = {g.call.operation} FOR UPDATE;"

private def ticketBytes (page : Page) (citation : ByteArray) :=
  let rows := page.reports.map fun row => (row.ordinal, row.report.2)
  let terminalBytes := page.terminal.map fun m => (m.reportCount, Sql.encodeBlob (IetsJournal.encodeTerminal m.outcome))
  (Lean.toJson ("selected-report-v1", page.start, rows, terminalBytes, Sql.encodeBlob citation)).compress.toUTF8

private def ticket (page : Page) (citation : ByteArray) := blob (ticketBytes page citation)

/-- Recover an open selection across a later seal. Compare the full open
ticket before dropping that marker. Missing columns on old, read-only
histories give no ticket. This observation alone never authorizes a write. -/
public def originalPage (tx : Tx) (scope : Scope) (g : Grant) (page : Page)
    (citation : ByteArray) : IO Page := do
  if page.terminal.isNone then return page
  let guard ← IO.ofExcept (exact scope g)
  let earlier := {page with terminal := none}
  let sql := s!"SELECT 'open' FROM {table}.report_cursor c WHERE {atKey g "c"} AND {guard}
    AND c.frontier = {page.start} AND c.total IS NULL AND c.outcome IS NULL
    AND to_jsonb(c)->'pending' = to_jsonb({ticket earlier citation})"
  return if (← tx sql true) == "open" then earlier else page

/-- Accept before external registration. Only the current winner can
create a ticket. An existing ticket admits only its exact replay, even
when the producer has since been replaced. The frontier stays put. -/
public def acceptStatement (scope : Scope) (g : Grant) (r : Range)
    (citation : ByteArray) : Except String String := do
  validate g r
  let guard ← exact scope g
  let value := ticket r.page citation
  return s!"DO $accept$ DECLARE current_producer boolean; BEGIN
      {winner g} current_producer := FOUND;
      INSERT INTO {table}.report_cursor (request_id, generation, operation)
        SELECT {key g} WHERE current_producer AND {guard} ON CONFLICT DO NOTHING;
      UPDATE {table}.report_cursor c SET pending = {value} WHERE {cursorAt g r.before}
        AND ((current_producer AND c.pending IS NULL) OR c.pending = {value}) AND {guard};
      IF NOT FOUND THEN RAISE EXCEPTION 'stale or conflicting report selection'; END IF;
    END $accept$; SELECT 'accepted'"

/-- A completed replay needs only the existing receipt and readback. -/
public def accept (tx : Tx) (scope : Scope) (g : Grant) (before : Option Position)
    (page : Page) (citation : ByteArray) : IO Unit := do
  preflight tx scope g before.isSome
  if let some p := before then
    let sql ← IO.ofExcept (acceptStatement scope g ⟨p, page⟩ citation)
    unless (← tx sql false) == "accepted" do throw (IO.userError "unconfirmed report acceptance")

private def updateWith (scope : Scope) (g : Grant) (r : Range) (citation : Option ByteArray) : Except String String := do
  let (fence, pending) := match citation with
    | none => (s!"{winner g} IF NOT FOUND THEN RAISE EXCEPTION 'stale report producer'; END IF;", "c.pending IS NULL")
    | some bytes => ("", s!"c.pending = {ticket r.page bytes}")
  let guard ← exact scope g
  let (total, outcome) := marker r.after
  let values := r.page.reports.toList.map fun row =>
    s!"({key g}, {row.ordinal}, {blob row.report.2.toUTF8}, {blob (Lean.toJson row.report.1.name).compress.toUTF8})"
  let insert := if values.isEmpty then "" else s!"
    INSERT INTO {table}.report_rows (request_id, generation, operation, ordinal, report, name) VALUES {String.intercalate "," values};
    GET DIAGNOSTICS inserted = ROW_COUNT; IF inserted <> {values.length} THEN RAISE EXCEPTION 'missing report rows'; END IF;"
  return s!"DO $append$ DECLARE inserted bigint; BEGIN
      {fence}
      INSERT INTO {table}.report_cursor (request_id, generation, operation) SELECT {key g} WHERE {guard} ON CONFLICT DO NOTHING;
      UPDATE {table}.report_cursor c SET pending = NULL, frontier = {r.after.next}, total = {total}, outcome = {outcome}
        WHERE {cursorAt g r.before} AND {pending} AND {guard};
      IF NOT FOUND THEN RAISE EXCEPTION 'stale or unauthorized checkpoint'; END IF;
      {insert}
    END $append$; SELECT 'advanced'"

/-- Unselected reports and marker-only updates require the live winner. -/
public def update (scope : Scope) (g : Grant) (r : Range) : Except String String :=
  updateWith scope g r none

/-- Consume the exact accepted ticket after the destination receipt. -/
public def finish (tx : Tx) (scope : Scope) (g : Grant) (before : Option Position)
    (page : Page) (citation : ByteArray) : IO Unit := do
  if let some p := before then
    let r : Range := ⟨p, page⟩
    IO.ofExcept (validate g r)
    let sql ← IO.ofExcept (updateWith scope g r (some citation))
    PostgresSql.checkReply tx sql "advanced" "unconfirmed selected report"

/-- Compare the entire predecessor, insert every original line and publish
the frontier in one transaction. The caller must have obtained the required
realization receipts before attempting this step. Never infer rollback from
an error returned by the transaction client. -/
public def append (tx : Tx) (scope : Scope) (g : Grant) (r : Range) : IO Unit := do
  IO.ofExcept (validate g r)
  let sql ← IO.ofExcept (update scope g r)
  let result ← tx sql false
  unless result == "advanced" do throw (IO.userError "unconfirmed report checkpoint")

/-- One read snapshot with the frontier and only the requested ordinals. -/
public structure Snapshot where
  /-- The current cursor, possibly beyond the attempted range. -/
  position : Position
  /-- Exact ordinal and original bytes in ascending order. -/
  rows : Rows

private def snapshotQuery (scope : Scope) (g : Grant) (condition : String) (withPending := false) : Except String String := do
  let guard ← exact scope g
  let snapshot := s!"json_build_array(coalesce(c.frontier::text,'0'), c.total::text, encode(c.outcome,'hex'),
      coalesce((SELECT json_agg(json_build_array(r.ordinal::text, encode(r.report,'hex')) ORDER BY r.ordinal)
        FROM {table}.report_rows r WHERE {atKey g "r"} AND {condition}), '[]'::json))"
  let result := if withPending then s!"json_build_array(to_jsonb(c)->>'pending' IS NOT NULL, {snapshot})" else snapshot
  return s!"SELECT {result} FROM (SELECT 1) singleton LEFT JOIN {table}.report_cursor c ON {atKey g "c"} WHERE {guard}"

/-- Restrict a protected checkpoint read to the requested half-open range. -/
public def statement (scope : Scope) (g : Grant) (start stop : Nat) : Except String String :=
  snapshotQuery scope g s!"r.ordinal >= {start} AND r.ordinal < {stop}"
/-- Read the last retained row at the same observation as the cursor.
This query also works on older checkpoints without a name index. -/
public def latestStatement (scope : Scope) (g : Grant) : Except String String :=
  snapshotQuery scope g "r.ordinal = c.frontier - 1"
/-- Select the earliest retained occurrence for each exact encoded name.
The digest only narrows the index search. -/
public def priorNamesStatement (scope : Scope) (g : Grant) (names : Array (List String)) : Except String String :=
  let values := String.intercalate "," (names.toList.map fun name =>
    s!"({blob (Lean.toJson name).compress.toUTF8})")
  snapshotQuery scope g s!"r.ordinal IN (
      SELECT sub.ordinal FROM (VALUES {values}) AS w(name)
      CROSS JOIN LATERAL (
        SELECT i.ordinal FROM {table}.report_rows i WHERE {atKey g "i"}
          AND sha256(i.name) = sha256(w.name) AND i.name = w.name AND i.ordinal < c.frontier
        ORDER BY i.ordinal LIMIT 1) sub)"

/-- Select the earliest retained occurrence by exact encoded name. -/
public def priorStatement (scope : Scope) (g : Grant) (name : List String) : Except String String :=
  priorNamesStatement scope g #[name]

private def number (text : String) : Except String Nat :=
  PostgresSql.parseCanonicalNat "invalid checkpoint ordinal" "noncanonical checkpoint ordinal" text

/-- Decode both terminal fields together, preserving an explicit empty seal. -/
public def parse (reply : String) : Except String Snapshot := do
  if reply.isEmpty then throw "missing report checkpoint (bytes=0)"
  let #[frontier, count, outcome, entries] ← (← Json.parse reply).getArr? | throw "missing report checkpoint"
  let next ← number (← fromJson? frontier)
  let terminal ← if count == .null && outcome == .null then pure none else do
    let bytes ← PostgresSql.decodeHex "invalid report seal" (← fromJson? outcome)
    let value ← IetsJournal.decodeTerminal bytes
    unless bytes == IetsJournal.encodeTerminal value do throw "noncanonical report seal"
    pure (some (⟨← number (← fromJson? count), value⟩ : Journal.Terminal IetsJournal.TerminalOutcome))
  let p : Position := ⟨next, terminal⟩
  unless p.valid && p.terminal.all (fun m => m.outcome.validReportCount m.reportCount) do throw "invalid report bound"
  let rows ← (← entries.getArr?).toList.mapM fun entry => do
    let #[ordinal, text] ← entry.getArr? | throw "invalid report row"
    return (← number (← fromJson? ordinal), ← PostgresSql.decodeHex "invalid report bytes" (← fromJson? text))
  return ⟨p, rows⟩

/-- Inspect the protected selection and latest row in one snapshot.
Old read-only cursors have no pending column. A missing grant or
malformed reply is an error, even for a zero frontier. -/
public def selectionStatus (tx : Tx) (scope : Scope) (g : Grant) : IO (Bool × Snapshot) := do
  let sql ← IO.ofExcept (snapshotQuery scope g "r.ordinal = c.frontier - 1" true)
  let #[pending, snapshot] ← Hydra.Sql.decodeJsonArr "missing scheduled checkpoint status" (← tx sql true)
    | throw (IO.userError "missing scheduled checkpoint status")
  IO.ofExcept do return (← fromJson? pending, ← parse snapshot.compress)

private def decodePending (g : Grant) (before : Position) (bytes : ByteArray) : Except String (Range × ByteArray) := do
  let work ← g.work
  let (_, start, rows, terminal, evidence) ← PostgresSql.parseUtf8Json
    (α := String × Nat × Array (Nat × String) × Option (Nat × String) × String) "invalid selection ticket" bytes
  let #[(ordinal, line)] := rows | throw "expected a single accepted report"
  let citation ← PostgresSql.decodeHex "invalid accepted citation" evidence
  let marker ← terminal.mapM fun pair => do
    return Journal.Terminal.mk pair.1 (← IetsJournal.decodeTerminal (← PostgresSql.decodeHex "invalid accepted marker" pair.2))
  let page : Page := ⟨work.attempt, work.source, start, #[⟨ordinal, ← IetsJournal.decodeReport line.toUTF8⟩], marker⟩
  let r : Range := ⟨before, page⟩
  validate g r
  unless ticketBytes page citation == bytes do throw "noncanonical selection ticket"
  return (r, citation)

/-- Recover one accepted row and its predecessor in one snapshot. The
caller must still reconstruct the selected intent under the installed
policy. No ticket means no permission to register a child. -/
public def pendingSelection (tx : Tx) (scope : Scope) (g : Grant) : IO (Option (Range × ByteArray)) := do
  let guard ← IO.ofExcept (exact scope g)
  let reply ← tx s!"SELECT json_build_array(json_build_array(c.frontier::text, c.total::text, encode(c.outcome,'hex'), '[]'::json),
      encode(c.pending,'hex')) FROM {table}.report_cursor c WHERE {atKey g "c"} AND {guard}" true
  let #[cursor, value] ← Hydra.Sql.decodeJsonArr "missing selection cursor" reply | throw (IO.userError "missing selection cursor")
  let snapshot ← IO.ofExcept (parse cursor.compress)
  if value == .null then return none
  let bytes ← Hydra.Sql.decodeBlobIO "invalid pending bytes" (← IO.ofExcept (fromJson? value))
  return some (← IO.ofExcept (decodePending g snapshot.position bytes))

/-- Check the reconstructed selection against the protected writer.
Unlike acceptance this comparison cannot install or replace a ticket. -/
public def checkPending (tx : Tx) (scope : Scope) (g : Grant) (r : Range) (citation : ByteArray) : IO Unit := do
  preflight tx scope g true
  let guard ← IO.ofExcept (exact scope g)
  PostgresSql.checkReply tx s!"SELECT 'matched' FROM {table}.report_cursor c
    WHERE {cursorAt g r.before} AND c.pending = {ticket r.page citation} AND {guard} FOR UPDATE"
    "matched" "changed pending selection"

/-- Read the frontier without retrieving the producer history. -/
public def position (tx : Tx) (scope : Scope) (g : Grant) : IO Position := do
  return (← IO.ofExcept (parse (← tx (← IO.ofExcept (statement scope g 0 0)) true))).position

/-- Recheck an interrupted append on the original grant. A matching range
can have been supplied by another writer. Mismatch gives no write permission. -/
public def readback (tx : Tx) (scope : Scope) (g : Grant) (r : Range) : IO (Option Position) := do
  IO.ofExcept (validate g r)
  let observed ← IO.ofExcept (parse (← tx (← IO.ofExcept (statement scope g r.before.next r.after.next)) true))
  return if r.matchesAt observed.position observed.rows then some observed.position else none

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
