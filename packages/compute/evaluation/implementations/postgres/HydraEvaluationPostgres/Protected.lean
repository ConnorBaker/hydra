module

public import HydraEvaluationPostgres.Journal
public import HydraEvaluationApi.JournalAuthority
public import HydraSqlPostgres.Service
import all HydraEvaluationPostgres.Journal
import HydraSqlApi.Batch

/-! One protected PostgreSQL evaluator journal. Peers share a writer epoch.
Promotion fences stale clients on the preserved history. Deployment must
exclude independently writable copies and protect DDL and the service file. -/

namespace Hydra.Evaluator.PostgresJournal

open Journal Lean

/-- An independently retained libpq service reference and writer generation. -/
public structure Config where
  /-- Fixed service name, with no ambient connection fallback. -/
  service : String
  /-- Absolute path to the protected libpq service file. -/
  serviceFile : System.FilePath
  /-- Shared across all peer evaluators on the current writer. -/
  epoch : UInt64

public instance : ToJson Config where
  toJson c := Json.mkObj [("service", toJson c.service), ("serviceFile", toJson c.serviceFile),
    ("epoch", toJson c.epoch.toNat)]

public instance : FromJson Config where
  fromJson? json := do
    let epoch ← json.getObjValAs? Nat "epoch"
    unless epoch < UInt64.size do throw "invalid PostgreSQL evaluator epoch"
    return ⟨← json.getObjValAs? String "service", ← json.getObjValAs? System.FilePath "serviceFile",
      epoch.toUInt64⟩

private def Config.client (c : Config) (psql : System.FilePath) : IO IO.Process.SpawnArgs :=
  (⟨c.service, c.serviceFile⟩ : Sql.Postgres.ServiceTarget).connection psql |>.client

private def Config.executor (c : Config) (psql : System.FilePath) : IO Execute := do
  let service := (⟨c.service, c.serviceFile⟩ : Sql.Postgres.ServiceTarget).connection psql
  service.validate
  if ← Sql.Postgres.useFfiClient psql then
    return Sql.Postgres.pooledTransaction c.serviceFile c.service (repeatableReadOnReadOnly := true)
  else
    return execute (← service.client)

private def Config.target (c : Config) :=
  bytea (toJson (c.service, c.serviceFile.toString)).compress.toUTF8

private def literal (cap : Option Nat) := cap.elim "NULL" toString

/-- Provision exclusively. An existing schema, including an unprotected
journal, cannot acquire a new identity through this operation. -/
public def provision (psql : System.FilePath) (config : Config) (cap : Option Nat := none) :
    IO JournalAuthority.Id := do
  unless config.epoch == 0 do throw (IO.userError "provision the initial evaluator epoch at zero")
  let tx ← config.executor psql
  let id ← JournalAuthority.fresh
  let budget := match cap with
    | none => ""
    | some n => s!"
      ALTER TABLE hydra_evaluation_journal.attempts ADD CONSTRAINT source_outcome_budget
        CHECK (octet_length(source)::bigint + coalesce(octet_length(outcome), 0) <= {n});
      ALTER TABLE hydra_evaluation_journal.reports ADD CONSTRAINT report_budget
        CHECK (octet_length(report) <= {n});"
  let reply ← tx s!"DO $install$ BEGIN
      PERFORM pg_advisory_xact_lock(hashtext('hydra_evaluation_journal.schema'));
      IF to_regnamespace('hydra_evaluation_journal') IS NOT NULL THEN RAISE EXCEPTION 'existing PostgreSQL evaluator history'; END IF;
    END $install$;
    {schema} {budget}
    CREATE TABLE hydra_evaluation_journal.authority (
      singleton boolean PRIMARY KEY CHECK (singleton), identity bytea NOT NULL,
      target bytea NOT NULL, epoch numeric(20,0) NOT NULL, cap numeric);
    INSERT INTO hydra_evaluation_journal.authority VALUES (true, {bytea id.val.toUTF8}, {config.target}, 0, {literal cap});
    SELECT 'installed'" false
  unless reply == "installed" do throw (IO.userError "unconfirmed PostgreSQL evaluator provisioning")
  return id

private def matchesHistory (config : Config) (id : JournalAuthority.Id) (cap : Option Nat) :=
  s!"singleton AND identity = {bytea id.val.toUTF8} AND target = {config.target}
     AND epoch = {config.epoch} AND cap IS NOT DISTINCT FROM {literal cap} AND NOT pg_is_in_recovery()"

/-- Advance exactly the configured generation after the storage provider
has excluded the old writer. Never wrap or advance an unexpected epoch. -/
public def advance (psql : System.FilePath) (config : Config) (id : JournalAuthority.Id)
    (cap : Option Nat) : IO UInt64 := do
  unless config.epoch.toNat + 1 < UInt64.size do throw (IO.userError "exhausted evaluator writer epoch")
  let next := config.epoch + 1
  let tx ← config.executor psql
  let reply ← tx s!"UPDATE hydra_evaluation_journal.authority SET epoch = {next}
      WHERE {matchesHistory config id cap} RETURNING epoch" false
  unless reply == toString next do throw (IO.userError "unconfirmed evaluator epoch change")
  return next

-- READ COMMITTED rechecks a blocked share lock after a concurrent epoch
-- update. Other peers can mutate different attempts concurrently. Reads
-- observe both the pin and every result row at one repeatable snapshot.
private def guarded (tx : Execute) (config : Config)
    (id : JournalAuthority.Id) (cap : Option Nat) : Execute := fun sql ro =>
  let lock := if ro then "" else "FOR SHARE"
  tx s!"DO $verify$ BEGIN
      PERFORM FROM hydra_evaluation_journal.authority WHERE {matchesHistory config id cap} {lock};
      IF NOT FOUND OR to_regclass('hydra_evaluation_journal.attempts') IS NULL
          OR to_regclass('hydra_evaluation_journal.reports') IS NULL THEN
        RAISE EXCEPTION 'wrong or stale PostgreSQL evaluator history';
      END IF;
    END $verify$;
    {sql}" ro

/-- Retain a checked, non-rebindable history for both producer and reader. -/
public structure Protected (id : JournalAuthority.Id) where
  private mk ::
  private tx : String → Bool → IO String

variable {id : JournalAuthority.Id}

private def Protected.read (h : Protected id) (sql : String) : IO String :=
  h.tx sql true

/-- Every invocation checks the pinned authority again. The provisioned
constraints enforce the report and combined source/outcome admission caps. -/
@[noinline] public def Protected.store (h : Protected id) : Store ByteArray ByteArray ByteArray :=
  PostgresJournal.store h.tx

/-- Compete with Begin on the very same attempt and epoch. -/
@[noinline] public def Protected.prelaunch (h : Protected id) : Prelaunch ByteArray ByteArray :=
  prelaunchAt h.tx

/-- A qualified read distinguishes absent history from a missing attempt. -/
public def Protected.reader (h : Protected id) : JournalAuthority.Reader id :=
  JournalAuthority.Reader.mk h.store.reader

/-- Inspect the initial source without loading any reports. -/
public def Protected.readBeginSource (h : Protected id) (attempt : Attempt) :
    IO (Option ByteArray) := do
  let value ← h.read s!"SELECT coalesce((SELECT 'source:' || encode(source, 'hex')
    FROM hydra_evaluation_journal.attempts WHERE {attemptWhere attempt}), 'unknown')"
  match value.splitOn ":" with
  | ["unknown"] => return none
  | ["source", source] => return some (← parseHex source)
  | _ => throw (IO.userError "invalid evaluator begin source")

/-- Verify the current protected history without opening an attempt. -/
public def Protected.verify (h : Protected id) : IO Unit := do
  unless (← h.read "SELECT 'verified'") == "verified" do throw (IO.userError "unconfirmed evaluator history")

/-- Reopen only the designated writer, with its exact lifetime admission
policy. Provisioning and epoch changes require separate operations. -/
public def openProtected (psql : System.FilePath) (config : Config) (id : JournalAuthority.Id)
    (serverBytes : Nat) (cap : Option Nat) : IO (Protected id) := do
  if cap.any (· > serverBytes) then throw (IO.userError "evaluation admission exceeds server reconstruction budget")
  let h : Protected id := ⟨guarded (← config.executor psql) config id cap⟩
  h.verify
  return h

/-! One authority-guarded PostgreSQL snapshot per page or range. This journal
does not prune. A missing row inside its committed prefix is an error, never
an expired position. Separate calls require continuity of that prefix. -/

namespace Protected

private def key (attempt : Attempt) : String :=
  s!"a.invocation = {attempt.invocation} AND a.number = {attempt.number}"

private def hex (expr : String) : String := s!"encode({expr}, 'hex')"

private def hashHex (expr : String) : String := hex s!"sha256({expr})"

private def metadata : String := "length(a.source)::bigint + coalesce(length(a.outcome), 0)"

-- Limit the ordered suffix before computing the cumulative size. The window
-- carries no bytea values. Include omitted ordinals so a hole cannot look like
-- a short page. The outer query orders the header ahead of every ordinal.
private def boundedQuery (attempt : Attempt) (start limit budget : Nat) : String :=
  s!"WITH requested AS MATERIALIZED (
      SELECT r.ordinal, length(r.report) AS width FROM hydra_evaluation_journal.reports r
      WHERE r.invocation = {attempt.invocation} AND r.number = {attempt.number} AND r.ordinal >= {start} ORDER BY r.ordinal LIMIT {limit}
    ), sized AS (SELECT ordinal, sum(width) OVER (ORDER BY ordinal) AS used FROM requested),
    header AS (
      SELECT a.next_ordinal, {metadata} AS fixed,
        CASE WHEN a.next_ordinal < {start} THEN 'ahead'
          WHEN {metadata} + coalesce((SELECT width FROM requested ORDER BY ordinal LIMIT 1), 0) > {budget} THEN 'large'
          WHEN a.outcome IS NULL THEN 'running:' || {hex "a.source"}
          ELSE 'sealed:' || {hex "a.source"} || ':' || {hex "a.outcome"} END AS fields
      FROM hydra_evaluation_journal.attempts a WHERE {key attempt}
    )
    SELECT line FROM (
      SELECT NULL::numeric AS ordinal, coalesce((SELECT next_ordinal || ':' || fields FROM header), 'unknown') AS line
      UNION ALL
      SELECT s.ordinal, s.ordinal || ':' || CASE WHEN s.used + h.fixed <= {budget} THEN {hex "r.report"} ELSE '!' END
      FROM sized s CROSS JOIN header h
      JOIN hydra_evaluation_journal.reports r ON r.invocation = {attempt.invocation} AND r.number = {attempt.number} AND r.ordinal = s.ordinal
    ) page ORDER BY ordinal NULLS FIRST"

/-- Read a prefix of whole reports. Charge the binding and optional outcome
once. Only oversized metadata or a first report that cannot fit yields none.
The gRPC adapter applies its own envelope bound after this raw byte check. -/
public def readBounded (h : Protected id) (budget : Nat) (attempt : Attempt) (start maxCount : Nat) :
    IO (Option (ReadResult ByteArray ByteArray ByteArray)) := do
  let limit ← boundedLimit maxCount
  let invalid := IO.userError "invalid PostgreSQL bounded evaluation page"
  let header :: rows := (← h.read (boundedQuery attempt start limit budget)).splitOn "\n" | throw invalid
  if header == "unknown" && rows.isEmpty then return some .unknown
  let count :: fields := header.splitOn ":" | throw invalid
  let next ← parseOrdinal count
  if next < start then
    unless fields == ["ahead"] && rows.isEmpty do throw invalid
    return some (.offsetAhead next)
  unless rows.length == min limit (next - start) do throw invalid
  let (kept, omitted) := rows.span (fun row => !row.endsWith ":!")
  for row in omitted, i in [start + kept.length : next] do
    unless row == s!"{i}:!" do throw invalid
  let reports ← parsePageRows kept start kept.length
  let (source, terminal) ← match fields with
    | ["large"] =>
      unless kept.isEmpty do throw invalid
      return none
    | ["running", source] => pure (source, none)
    | ["sealed", source, outcome] => pure (source, some (⟨next, ← parseHex outcome⟩ : Terminal ByteArray))
    | _ => throw invalid
  if kept.isEmpty && !omitted.isEmpty then throw invalid
  let binding ← parseHex source
  let fixed := binding.size + terminal.elim 0 (·.outcome.size)
  unless reports.foldl (fun total row => total + row.report.size) fixed ≤ budget do throw invalid
  return some (.page ⟨attempt, binding, start, reports, terminal⟩)

-- PostgreSQL substr(bytea, int, int) uses one-based signed int4 positions.
-- A bytea value is smaller than 1 GiB. Saturate only the slice arguments,
-- keeping the original offset for the independent in-range test.
private def slice (field : String) (offset limit : Nat) : String :=
  s!"substr({field}, {min offset 1073741823 + 1}, {min limit 1073741823})"

private def checkRequest (offset limit : Nat) : IO Unit := do
  unless 0 < limit && offset + limit < 9223372036854775807 do
    throw (IO.userError "invalid PostgreSQL journal range request")

/-- Check the exact offset and length of a returned component, including
the empty range at the end and an empty component at zero. -/
public def fits (size offset limit : Nat) (bytes : ByteArray) : Bool :=
  decide (offset ≤ size ∧ bytes.size = min limit (size - offset))

private def invalidRange := IO.userError "invalid PostgreSQL evaluation range"

-- Join from the attempt to distinguish a missing committed report from a
-- position beyond the end. Only a selected slice crosses the SQL boundary.
private def reportQuery (attempt : Attempt) (ordinal : Nat) (body : String) : String :=
  s!"SELECT coalesce((SELECT CASE WHEN {ordinal} >= a.next_ordinal THEN 'absent' WHEN r.ordinal IS NULL THEN 'gap' {body} END
      FROM hydra_evaluation_journal.attempts a
      LEFT JOIN hydra_evaluation_journal.reports r ON r.invocation = a.invocation AND r.number = a.number AND r.ordinal = {ordinal}
      WHERE {key attempt}), 'absent')"

private def runRangeQuery {Header Seal : Type} (h : Protected id) (offset limit : Nat)
    (query : String) (decode : List String → IO (BlobChunkResult Header Seal)) :
    IO (BlobChunkResult Header Seal) := do
  checkRequest offset limit
  match (← h.read query).splitOn ":" with
  | ["absent"] => return .absent
  | ["large"] => return .tooLarge
  | fields => decode fields

private def parseNext (ordinal : Nat) (count : String) : IO Nat := do
  let next ← parseOrdinal count
  unless ordinal < next do throw invalidRange
  return next

/-- Slice a report, repeating the full binding and marker only when the
metadata fits. A metadata refusal permits the separate component route. -/
public def reportChunks (h : Protected id) : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray) :=
    fun attempt ordinal offset limit budget =>
  runRangeQuery h offset limit (reportQuery attempt ordinal s!"
    WHEN {offset} > length(r.report) THEN 'absent' WHEN {metadata} > {budget} THEN 'large'
    ELSE {hex "a.source"} || ':' || length(r.report) || ':' || {hex (slice "r.report" offset limit)} || ':' ||
      CASE WHEN a.outcome IS NULL THEN 'open' ELSE a.next_ordinal || ':' || {hex "a.outcome"} END") fun
  | source :: size :: payload :: rest => do
    let terminal ← match rest with
      | ["open"] => pure none
      | [count, outcome] => pure (some ⟨← parseNext ordinal count, ← parseHex outcome⟩)
      | _ => throw invalidRange
    let binding ← parseHex source
    let size ← parseOrdinal size
    let bytes ← parseHex payload
    unless binding.size + terminal.elim 0 (·.outcome.size) ≤ budget && fits size offset limit bytes do throw invalidRange
    return .chunk ⟨attempt, ordinal, offset, ⟨size, binding⟩, terminal, bytes⟩
  | _ => throw invalidRange

/-- The source and report have one stable label. A seal adds a count and
separate outcome label, keeping an empty outcome distinct from an open row.
These are PostgreSQL fingerprints, opaque to the wire reader. -/
public def recordChunks (h : Protected id) :
    Attempt → Nat → RecordField → Nat → Nat → Nat → IO (BlobChunkResult RecordBlobHeader RecordSeal) :=
    fun attempt ordinal field offset limit budget =>
  let column := match field with
    | .source => "a.source" | .report => "r.report" | .outcome => "a.outcome"
  runRangeQuery h offset limit (reportQuery attempt ordinal s!"
    WHEN {column} IS NULL OR {offset} > length({column}) THEN 'absent'
    WHEN {metadata} > {budget} OR length(r.report) > {budget} THEN 'large'
    ELSE length(a.source) || ':' || length(r.report) || ':' || {hex "sha256(a.source) || sha256(r.report)"} || ':' ||
      {hex (slice column offset limit)} || ':' ||
      CASE WHEN a.outcome IS NULL THEN 'open' ELSE a.next_ordinal || ':' || length(a.outcome) || ':' || {hashHex "a.outcome"} END") fun
  | s :: r :: token :: payload :: rest => do
    let terminal ← match rest with
      | ["open"] => pure none
      | [count, size, hash] => do
        let next ← parseNext ordinal count
        let digest ← parseHex hash
        unless digest.size == 32 do throw invalidRange
        pure (some (⟨next, ← parseOrdinal size, digest⟩ : RecordSeal))
      | _ => throw invalidRange
    let c : RecordChunk := ⟨attempt, ordinal, offset,
      ⟨field, ← parseOrdinal s, ← parseOrdinal r, ← parseHex token⟩, terminal, ← parseHex payload⟩
    let some size := c.size? | throw invalidRange
    unless c.header.snapshot.size == 64 && c.header.reportSize ≤ budget &&
        c.header.sourceSize + terminal.elim 0 (·.outcomeSize) ≤ budget && fits size offset limit c.bytes do throw invalidRange
    return .chunk c
  | _ => throw invalidRange

-- At a sealed frontier, join the two *slices*, never the complete bytea
-- values. The outcome starts at max(offset - sourceSize, 0) and receives
-- only the part of the request extending beyond the source.
private def frontierQuery (attempt : Attempt) (count offset limit budget : Nat) (closed : Bool) : String :=
  -- Open offsets qualify the row before admission. At a seal the joint
  -- metadata budget is checked before the combined offset.
  let selected := if closed then "IS NOT NULL" else s!"IS NULL AND {offset} <= length(a.source)"
  let data := if closed then
      s!"length(a.outcome) || ':' || {hex "sha256(a.source) || sha256(a.outcome)"} || ':' ||
        {hex (slice "a.source" offset limit)} ||
        {hex s!"substr(a.outcome, (greatest(0, {offset} - length(a.source)) + 1)::int, least({min limit 1073741823}, greatest(0, {offset + limit} - length(a.source)))::int)"}"
    else s!"{hashHex "a.source"} || ':' || {hex (slice "a.source" offset limit)}"
  s!"SELECT coalesce((SELECT CASE WHEN {metadata} > {budget} THEN 'large' WHEN {offset} > {metadata} THEN 'absent'
      ELSE length(a.source) || ':' || {data} END
    FROM hydra_evaluation_journal.attempts a WHERE {key attempt} AND a.next_ordinal = {count} AND a.outcome {selected}), 'absent')"

/-- Observe exactly the requested sealed end, with one stable split and
a separate hash for each side of the boundary. -/
public def terminalChunks (h : Protected id) : BlobChunks TerminalHeader Empty :=
    fun attempt count offset limit budget =>
  runRangeQuery h offset limit (frontierQuery attempt count offset limit budget true) fun
  | [s, o, token, payload] => do
    let source ← parseOrdinal s
    let outcome ← parseOrdinal o
    let snapshot ← parseHex token
    let bytes ← parseHex payload
    unless snapshot.size == 64 && source + outcome ≤ budget &&
        fits (source + outcome) offset limit bytes do throw invalidRange
    return .chunk ⟨attempt, count, offset, ⟨source, outcome, snapshot⟩, none, bytes⟩
  | _ => throw invalidRange

/-- An append or seal makes the old open frontier ineligible. -/
public def openSourceChunks (h : Protected id) : BlobChunks OpenSourceHeader Empty :=
    fun attempt next offset limit budget =>
  runRangeQuery h offset limit (frontierQuery attempt next offset limit budget false) fun
  | [s, token, payload] => do
    let size ← parseOrdinal s
    let snapshot ← parseHex token
    let bytes ← parseHex payload
    unless snapshot.size == 32 && size ≤ budget && fits size offset limit bytes do throw invalidRange
    return .chunk ⟨attempt, next, offset, ⟨size, snapshot⟩, none, bytes⟩
  | _ => throw invalidRange

end Protected

end Hydra.Evaluator.PostgresJournal
