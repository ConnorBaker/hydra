module

public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
import HydraEvaluation.IetsJournal.Reader
public import HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved
import HydraSql.Batch
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO

/-! Report checkpoints on the named PostgreSQL ledger. They observe an
original grant after release as well as before it. They neither assign
work nor attest registration of the corresponding realization intents. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Hydra.Evaluator Checkpoint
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

private def blob (b : ByteArray) := s!"decode('{Sql.encodeBlob b}', 'hex')"

private def pool (scope : Scope) : Except String String := do
  let some identity := Sql.decodeBlob scope.lineage.identity | throw "invalid report ledger"
  unless scope.lineage.domain == table && identity.size == 16 &&
      Sql.encodeBlob identity == scope.lineage.identity do throw "invalid report ledger"
  let w := HeldPage.window scope.lineage scope.pool scope.limits 0 0 scope.mode
  return s!"p.singleton AND uuid_send(p.lineage) = {blob identity} AND p.binding = {blob w.binding}"

/-- Install once on the named ledger. Normal reads and writes never recreate
tables or acquire a new policy. Protect this history together with the pool. -/
public def provision (tx : Tx) (scope : Scope) : IO Unit := do
  let guard ← IO.ofExcept (pool scope)
  let result ← tx s!"
    CREATE TABLE {table}.report_policy (
      singleton boolean PRIMARY KEY CHECK (singleton),
      lineage uuid NOT NULL, binding bytea NOT NULL, policy bytea NOT NULL);
    CREATE TABLE {table}.report_cursor (
      request_id numeric(20,0), generation numeric(20,0), operation numeric(20,0),
      frontier numeric NOT NULL DEFAULT 0, total numeric, outcome bytea,
      CHECK (frontier >= 0 AND scale(frontier) = 0),
      CHECK ((total IS NULL) = (outcome IS NULL)),
      CHECK (total >= frontier AND scale(total) = 0),
      PRIMARY KEY (request_id, generation, operation),
      FOREIGN KEY (request_id, generation, operation)
        REFERENCES {table}.recoverable_grants (request_id, generation, operation));
    CREATE TABLE {table}.report_rows (
      request_id numeric(20,0), generation numeric(20,0), operation numeric(20,0),
      ordinal numeric NOT NULL CHECK (ordinal >= 0 AND scale(ordinal) = 0), report bytea NOT NULL,
      name bytea NOT NULL,
      previous numeric GENERATED ALWAYS AS (CASE WHEN ordinal > 0 THEN ordinal - 1 END) STORED,
      PRIMARY KEY (request_id, generation, operation, ordinal),
      FOREIGN KEY (request_id, generation, operation, previous)
        REFERENCES {table}.report_rows (request_id, generation, operation, ordinal),
      FOREIGN KEY (request_id, generation, operation)
        REFERENCES {table}.report_cursor (request_id, generation, operation));
    CREATE INDEX ON {table}.report_rows (request_id, generation, operation, sha256(name), ordinal);
    DO $install$ BEGIN
      INSERT INTO {table}.report_policy SELECT true, p.lineage, p.binding, {blob scope.policy}
        FROM {table}.pool p WHERE {guard};
      IF NOT FOUND THEN RAISE EXCEPTION 'missing named pool or changed binding'; END IF;
    END $install$; SELECT 'installed'" false
  unless result == "installed" do throw (IO.userError "unconfirmed checkpoint installation")

private def key (g : Grant) :=
  s!"{g.call.key.request}, {g.call.key.generation}, {g.call.operation}"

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
  return s!"SELECT 'appendable' WHERE {guard}
    AND current_setting('transaction_read_only') = 'off'
    AND (SELECT count(*) = 6 FROM pg_attribute
      WHERE attrelid = '{table}.report_cursor'::regclass AND NOT attisdropped
        AND attgenerated = '' AND has_column_privilege(attrelid, attnum, 'SELECT')
        AND ((attname IN ('request_id','generation','operation')
              AND has_column_privilege(attrelid, attnum, 'INSERT'))
          OR (attname IN ('frontier','total','outcome')
              AND has_column_privilege(attrelid, attnum, 'UPDATE'))))
    AND (SELECT count(*) = 6 FROM pg_attribute
      WHERE attrelid = '{table}.report_rows'::regclass AND NOT attisdropped
        AND attnotnull AND attgenerated = ''
        AND ((attname IN ('report','name') AND atttypid = 'bytea'::regtype)
          OR (attname IN ('request_id','generation','operation','ordinal') AND atttypid = 'numeric'::regtype))
        AND has_column_privilege(attrelid, attnum, 'INSERT')
        AND has_column_privilege(attrelid, attnum, 'SELECT'))
    AND EXISTS (SELECT FROM pg_attribute
      WHERE attrelid = '{table}.report_rows'::regclass AND NOT attisdropped
        AND attname = 'previous' AND atttypid = 'numeric'::regtype AND attgenerated = 's')"

/-- Refuse an unsupported ledger before requesting a child registration
when a new report row is needed. Replay skips the report writer check. -/
public def preflight (tx : Tx) (scope : Scope) (g : Grant) (needed : Bool) : IO Unit := do
  if needed then
    let sql ← IO.ofExcept (writerStatement scope g)
    unless (← tx sql false) == "appendable" do
      throw (IO.userError "unsupported report checkpoint writer")

/-- Guarded SQL for exactly one predecessor and its original evidence. -/
public def update (scope : Scope) (g : Grant) (r : Range) : Except String String := do
  let guard ← exact scope g
  let (prior, previous) := marker r.before
  let (total, outcome) := marker r.after
  let values := r.page.reports.toList.map fun row =>
    let name := (Lean.toJson row.report.1.name).compress.toUTF8
    s!"({key g}, {row.ordinal}, {blob row.report.2.toUTF8}, {blob name})"
  let insert := if values.isEmpty then "" else s!"
    INSERT INTO {table}.report_rows (request_id, generation, operation, ordinal, report, name) VALUES {String.intercalate "," values};
    GET DIAGNOSTICS inserted = ROW_COUNT;
    IF inserted <> {values.length} THEN RAISE EXCEPTION 'missing report rows'; END IF;"
  return s!"
    DO $append$ DECLARE inserted bigint; BEGIN
      INSERT INTO {table}.report_cursor (request_id, generation, operation)
        SELECT {key g} WHERE {guard} ON CONFLICT DO NOTHING;
      UPDATE {table}.report_cursor c SET frontier = {r.after.next}, total = {total}, outcome = {outcome}
        WHERE {atKey g "c"} AND c.frontier = {r.before.next}
          AND c.total IS NOT DISTINCT FROM {prior} AND c.outcome IS NOT DISTINCT FROM {previous}
          AND {guard};
      IF NOT FOUND THEN RAISE EXCEPTION 'stale or unauthorized checkpoint'; END IF;
      {insert}
    END $append$; SELECT 'advanced'"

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

/-- A missing cursor means zero only when the grant, policy and reservation
identity match. A missing header instead makes the read fail. -/
private def snapshotQuery (scope : Scope) (g : Grant) (condition : String) : Except String String := do
  let guard ← exact scope g
  return s!"SELECT json_build_array(coalesce(c.frontier::text,'0'), c.total::text,
      encode(c.outcome,'hex'), coalesce((SELECT json_agg(json_build_array(r.ordinal::text,
        encode(r.report,'hex')) ORDER BY r.ordinal) FROM {table}.report_rows r
        WHERE {atKey g "r"} AND {condition}), '[]'::json))
    FROM (SELECT 1) singleton LEFT JOIN {table}.report_cursor c ON {atKey g "c"}
    WHERE {guard}"

/-- Restrict a protected checkpoint read to the requested half-open range. -/
public def statement (scope : Scope) (g : Grant) (start stop : Nat) : Except String String :=
  snapshotQuery scope g s!"r.ordinal >= {start} AND r.ordinal < {stop}"

/-- Read the last retained row at the same observation as the cursor.
This query also works on older checkpoints without a name index. -/
public def latestStatement (scope : Scope) (g : Grant) : Except String String :=
  snapshotQuery scope g "r.ordinal = c.frontier - 1"

/-- Select the earliest retained occurrence by exact encoded name.
The digest only narrows the index search. -/
public def priorStatement (scope : Scope) (g : Grant) (name : List String) : Except String String :=
  let encoded := blob (Lean.toJson name).compress.toUTF8
  snapshotQuery scope g s!"r.ordinal = (
    SELECT i.ordinal FROM {table}.report_rows i WHERE {atKey g "i"}
      AND sha256(i.name) = sha256({encoded}) AND i.name = {encoded}
      AND i.ordinal < c.frontier ORDER BY i.ordinal LIMIT 1)"

private def number (text : String) : Except String Nat := do
  let some n := text.toNat? | throw "invalid checkpoint ordinal"
  unless toString n == text do throw "noncanonical checkpoint ordinal"
  return n

/-- Decode both terminal fields together, preserving an explicit empty seal. -/
public def parse (reply : String) : Except String Snapshot := do
  let #[frontier, count, outcome, entries] ← (← Json.parse reply).getArr?
    | throw "missing report checkpoint"
  let next ← number (← fromJson? frontier)
  let terminal ← if count == .null && outcome == .null then pure none else do
    let some bytes := Sql.decodeBlob (← fromJson? outcome) | throw "invalid report seal"
    let value ← IetsJournal.decodeTerminal bytes
    unless bytes == IetsJournal.encodeTerminal value do throw "noncanonical report seal"
    pure (some (⟨← number (← fromJson? count), value⟩ : Journal.Terminal IetsJournal.TerminalOutcome))
  let p : Position := ⟨next, terminal⟩
  unless p.valid && p.terminal.all (fun m => m.outcome.validReportCount m.reportCount) do throw "invalid report bound"
  let rows ← (← entries.getArr?).toList.mapM fun entry => do
    let #[ordinal, text] ← entry.getArr? | throw "invalid report row"
    let some bytes := Sql.decodeBlob (← fromJson? text) | throw "invalid report bytes"
    return (← number (← fromJson? ordinal), bytes)
  return ⟨p, rows⟩

/-- Read the frontier without retrieving the producer history. -/
public def position (tx : Tx) (scope : Scope) (g : Grant) : IO Position := do
  let sql ← IO.ofExcept (statement scope g 0 0)
  return (← IO.ofExcept (parse (← tx sql true))).position

/-- Recheck an interrupted append on the original grant. A matching range
can have been supplied by another writer. Mismatch gives no write permission. -/
public def readback (tx : Tx) (scope : Scope) (g : Grant) (r : Range) : IO (Option Position) := do
  IO.ofExcept (validate g r)
  let sql ← IO.ofExcept (statement scope g r.before.next r.after.next)
  let observed ← IO.ofExcept (parse (← tx sql true))
  return if r.matchesAt observed.position observed.rows then some observed.position else none


local notation "Token" => ST.Internal.Void IO.RealWorld

variable {tx : Tx} {scope : Scope} {g : Grant} {r : Range} {s t : Token}

private theorem ofExcept_ok {α : Type} {x : Except String α} {a : α} :
    IO.ofExcept x s = .ok a t ↔ x = .ok a ∧ s = t := by
  cases x <;> constructor
  · intro h; cases h
  · rintro ⟨h, _⟩; cases h
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨h, rfl⟩; cases h; rfl

private theorem checked :
    validate g r = .ok () ↔ ∃ w, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w := by
  unfold validate
  cases h : g.work <;> simp [Except.bind, Bind.bind]
  split <;> simp_all [and_assoc]; rfl

/-- A required preflight observed an affirmative response to the
grant-bound writer query. Skipping it performs no transaction. -/
public theorem preflight_checked {needed : Bool}
    (ok : preflight tx scope g needed s = .ok () t) :
    if needed then ∃ sql, writerStatement scope g = .ok sql ∧ tx sql false s = .ok "appendable" t
    else s = t := by
  unfold preflight at ok
  split at ok
  · rename_i required
    obtain ⟨_, _, formed, ok⟩ := Hydra.EST.bind_ok.mp ok
    obtain ⟨query, rfl⟩ := ofExcept_ok.mp formed
    obtain ⟨_, _, reply, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    case isFalse => contradiction
    rename_i yes
    cases ok
    rw [eq_of_beq yes] at reply
    simp only [required, ↓reduceIte]
    exact ⟨_, query, reply⟩
  · rename_i skip
    cases ok
    rw [ite_eq_right skip]

/-- A successful append requires the original producer coordinates and
a returned acknowledgement from the exact compare-and-append transaction.
Failed replies confer no evidence of rollback. -/
public theorem appended (ok : append tx scope g r s = .ok () t) :
    ∃ w sql, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w ∧
      update scope g r = .ok sql ∧ tx sql false s = .ok "advanced" t := by
  unfold append at ok
  obtain ⟨⟨⟩, _, valid, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨validated, rfl⟩ := ofExcept_ok.mp valid
  obtain ⟨w, work, bound, codec, page⟩ := checked.mp validated
  obtain ⟨sql, _, formed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨prepared, rfl⟩ := ofExcept_ok.mp formed
  obtain ⟨reply, _, sent, ok⟩ := Hydra.EST.bind_ok.mp ok
  by_cases ack : reply = "advanced"
  · subst reply
    simp only [beq_self_eq_true, ↓reduceIte] at ok
    cases ok
    exact ⟨w, sql, work, bound, codec, page, prepared, sent⟩
  · simp [ack] at ok; cases ok

/-- Exact comparison through the installed read-only action, including
the transaction's real IO states. A matching result may contain a newer
marker or later frontier. It names no writer. -/
public theorem readback_iff {p : Position} :
    readback tx scope g r s = .ok (some p) t ↔
    ∃ w sql reply found, g.work = .ok w ∧ r.page.reports.size ≤ 256 ∧ canonical r ∧ r.valid w ∧
      statement scope g r.before.next r.after.next = .ok sql ∧ tx sql true s = .ok reply t ∧
      parse reply = .ok ⟨p, found⟩ ∧ r.matchesAt p found := by
  unfold readback
  constructor
  · intro ok
    obtain ⟨⟨⟩, _, valid, ok⟩ := Hydra.EST.bind_ok.mp ok
    obtain ⟨validated, rfl⟩ := ofExcept_ok.mp valid
    obtain ⟨w, work, bound, codec, page⟩ := checked.mp validated
    obtain ⟨sql, _, formed, ok⟩ := Hydra.EST.bind_ok.mp ok
    obtain ⟨prepared, rfl⟩ := ofExcept_ok.mp formed
    obtain ⟨reply, _, sent, ok⟩ := Hydra.EST.bind_ok.mp ok
    obtain ⟨⟨position, found⟩, _, parsed, ok⟩ := Hydra.EST.bind_ok.mp ok
    obtain ⟨decoded, rfl⟩ := ofExcept_ok.mp parsed
    split at ok <;> cases ok
    exact ⟨w, sql, reply, found, work, bound, codec, page, prepared, sent, decoded, by assumption⟩
  · rintro ⟨w, sql, reply, found, work, bound, codec, page, formed, sent, parsed, matched⟩
    refine Hydra.EST.bind_ok.mpr ⟨(), s, ofExcept_ok.mpr ⟨checked.mpr ⟨w, work, bound, codec, page⟩, rfl⟩,
      Hydra.EST.bind_ok.mpr ⟨sql, s, ofExcept_ok.mpr ⟨formed, rfl⟩,
      Hydra.EST.bind_ok.mpr ⟨reply, t, sent, Hydra.EST.bind_ok.mpr ⟨⟨p, found⟩, t,
        ofExcept_ok.mpr ⟨parsed, rfl⟩, ?_⟩⟩⟩⟩
    simp only [matched, ↓reduceIte]
    rfl

/-- The failed writer and the later reader can use different connections.
A matching served range recovers evidence even after a write error. It
does not convert the error into a receipt from this writer. -/
public theorem interrupted {observer : Tx} {sql : String} {err : IO.Error}
    {p : Position} {u v : Token}
    (formed : update scope g r = .ok sql)
    (failed : tx sql false s = .error err t)
    (matched : readback observer scope g r u = .ok (some p) v) :
    append tx scope g r s = .error err t ∧
    ∃ w query reply, g.work = .ok w ∧ r.page.attempt = w.attempt ∧ r.page.source = w.source ∧
      statement scope g r.before.next r.after.next = .ok query ∧ observer query true u = .ok reply v ∧
      parse reply = .ok ⟨p, r.rows⟩ ∧ r.rows.map Prod.fst = List.range' r.before.next r.page.reports.size ∧
      r.after.next ≤ p.next ∧ (r.page.terminal = none ∨ r.page.terminal = p.terminal) := by
  obtain ⟨w, query, reply, found, work, bound, codec, valid, exactRead, read, decoded, retained⟩ :=
    readback_iff.mp matched
  obtain ⟨attempt, source, _, rfl, ordinals, later, _, marker⟩ := Range.retained valid retained
  refine ⟨?_, w, query, reply, work, attempt, source, exactRead, read, decoded, ordinals, later, marker⟩
  unfold append
  refine Hydra.EST.bind_error.mpr (.inr ⟨(), s,
    ofExcept_ok.mpr ⟨checked.mpr ⟨w, work, bound, codec, valid⟩, rfl⟩, ?_⟩)
  exact Hydra.EST.bind_error.mpr (.inr ⟨sql, s, ofExcept_ok.mpr ⟨formed, rfl⟩,
    Hydra.EST.bind_error.mpr (.inl failed)⟩)

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
