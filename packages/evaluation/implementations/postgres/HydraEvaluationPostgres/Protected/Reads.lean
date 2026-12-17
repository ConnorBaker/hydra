module

public import HydraEvaluationPostgres.Protected
import all HydraEvaluationPostgres.Protected
import all HydraEvaluationPostgres.Journal

/-! One authority-guarded PostgreSQL snapshot per page or range. This journal
does not prune. A missing row inside its committed prefix is an error, never
an expired position. Separate calls require continuity of that prefix. -/

namespace Hydra.Evaluator.PostgresJournal.Protected

open Journal

variable {id : JournalAuthority.Id}

private def key (attempt : Attempt) : String :=
  s!"a.invocation = {attempt.invocation} AND a.number = {attempt.number}"

private def metadata : String :=
  "length(a.source)::bigint + coalesce(length(a.outcome), 0)"

-- Limit the ordered suffix before computing the cumulative size. The window
-- carries no bytea values. Include omitted ordinals so a hole cannot look like
-- a short page. The outer query orders the header ahead of every ordinal.
private def boundedQuery (attempt : Attempt) (start limit budget : Nat) : String :=
  s!"WITH requested AS MATERIALIZED (
      SELECT r.ordinal, length(r.report) AS width
      FROM hydra_evaluation_journal.reports r
      WHERE r.invocation = {attempt.invocation} AND r.number = {attempt.number}
        AND r.ordinal >= {start} ORDER BY r.ordinal LIMIT {limit}
    ), sized AS (
      SELECT ordinal, sum(width) OVER (ORDER BY ordinal) AS used FROM requested
    ), header AS (
      SELECT a.next_ordinal, {metadata} AS fixed,
        CASE WHEN a.next_ordinal < {start} THEN 'ahead'
          WHEN {metadata} + coalesce((SELECT width FROM requested ORDER BY ordinal LIMIT 1), 0)
            > {budget} THEN 'large'
          WHEN a.outcome IS NULL THEN 'running:' || encode(a.source, 'hex')
          ELSE 'sealed:' || encode(a.source, 'hex') || ':' || encode(a.outcome, 'hex') END AS fields
      FROM hydra_evaluation_journal.attempts a WHERE {key attempt}
    )
    SELECT line FROM (
      SELECT NULL::numeric AS ordinal,
        coalesce((SELECT next_ordinal || ':' || fields FROM header), 'unknown') AS line
      UNION ALL
      SELECT s.ordinal, s.ordinal || ':' ||
        CASE WHEN s.used + h.fixed <= {budget} THEN encode(r.report, 'hex') ELSE '!' END
      FROM sized s CROSS JOIN header h
      JOIN hydra_evaluation_journal.reports r ON r.invocation = {attempt.invocation}
        AND r.number = {attempt.number} AND r.ordinal = s.ordinal
    ) page ORDER BY ordinal NULLS FIRST"

/-- Read a prefix of whole reports. Charge the binding and optional outcome
once. Only oversized metadata or a first report that cannot fit yields none.
The gRPC adapter applies its own envelope bound after this raw byte check. -/
public def readBounded (h : Protected id) (budget : Nat) (attempt : Attempt) (start maxCount : Nat) :
    IO (Option (ReadResult ByteArray ByteArray ByteArray)) := do
  if maxCount == 0 then throw (IO.userError "PostgreSQL evaluation page size must be positive")
  let limit := min maxCount 9223372036854775807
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

/-- The accepted slice advances exactly to the next cursor, capped by
the component size. A positive request stalls only at the end. -/
public theorem fits_cursor {size offset limit : Nat} {bytes : ByteArray}
    (positive : 0 < limit) (checked : fits size offset limit bytes = true) :
    offset + bytes.size = min (offset + limit) size ∧ (bytes.size = 0 ↔ offset = size) := by
  simp only [fits, decide_eq_true_eq] at checked
  omega

private def invalidRange := IO.userError "invalid PostgreSQL evaluation range"

-- Join from the attempt to distinguish a missing committed report from a
-- position beyond the end. Only a selected slice crosses the SQL boundary.
private def reportQuery (attempt : Attempt) (ordinal : Nat) (body : String) : String :=
  s!"SELECT coalesce((SELECT CASE
        WHEN {ordinal} >= a.next_ordinal THEN 'absent'
        WHEN r.ordinal IS NULL THEN 'gap'
        {body} END
      FROM hydra_evaluation_journal.attempts a
      LEFT JOIN hydra_evaluation_journal.reports r ON r.invocation = a.invocation
        AND r.number = a.number AND r.ordinal = {ordinal}
      WHERE {key attempt}), 'absent')"

/-- Slice a report, repeating the full binding and marker only when the
metadata fits. A metadata refusal permits the separate component route. -/
public def reportChunks (h : Protected id) : ReportChunks ByteArray ByteArray :=
    fun attempt ordinal offset limit budget => do
  checkRequest offset limit
  let answer ← h.read (reportQuery attempt ordinal s!"
    WHEN {offset} > length(r.report) THEN 'absent'
    WHEN {metadata} > {budget} THEN 'large'
    ELSE encode(a.source, 'hex') || ':' || length(r.report) || ':' ||
      encode({slice "r.report" offset limit}, 'hex') || ':' ||
      CASE WHEN a.outcome IS NULL THEN 'open'
        ELSE a.next_ordinal || ':' || encode(a.outcome, 'hex') END")
  match answer.splitOn ":" with
  | ["absent"] => return .absent
  | ["large"] => return .metadataTooLarge
  | source :: size :: payload :: rest =>
    let terminal ← match rest with
      | ["open"] => pure none
      | [count, outcome] => do
        let next ← parseOrdinal count
        unless ordinal < next do throw invalidRange
        pure (some (⟨next, ← parseHex outcome⟩ : Terminal ByteArray))
      | _ => throw invalidRange
    let binding ← parseHex source
    let size ← parseOrdinal size
    let bytes ← parseHex payload
    unless binding.size + terminal.elim 0 (·.outcome.size) ≤ budget &&
        fits size offset limit bytes do throw invalidRange
    return .chunk ⟨attempt, ordinal, offset, size, binding, terminal, bytes⟩
  | _ => throw invalidRange

/-- The source and report have one stable label. A seal adds a count and
separate outcome label, keeping an empty outcome distinct from an open row.
These are PostgreSQL fingerprints, opaque to the wire reader. -/
public def recordChunks (h : Protected id) : RecordChunks :=
    fun attempt ordinal field offset limit budget => do
  checkRequest offset limit
  let column := match field with
    | .source => "a.source"
    | .report => "r.report"
    | .outcome => "a.outcome"
  let answer ← h.read (reportQuery attempt ordinal s!"
    WHEN {column} IS NULL OR {offset} > length({column}) THEN 'absent'
    WHEN {metadata} > {budget} OR length(r.report) > {budget} THEN 'large'
    ELSE length(a.source) || ':' || length(r.report) || ':' ||
      encode(sha256(a.source) || sha256(r.report), 'hex') || ':' ||
      encode({slice column offset limit}, 'hex') || ':' ||
      CASE WHEN a.outcome IS NULL THEN 'open'
        ELSE a.next_ordinal || ':' || length(a.outcome) || ':' || encode(sha256(a.outcome), 'hex') END")
  match answer.splitOn ":" with
  | ["absent"] => return .absent
  | ["large"] => return .tooLarge
  | s :: r :: token :: payload :: rest =>
    let terminal ← match rest with
      | ["open"] => pure none
      | [count, size, hash] => do
        let next ← parseOrdinal count
        let digest ← parseHex hash
        unless ordinal < next && digest.size == 32 do throw invalidRange
        pure (some (⟨next, ← parseOrdinal size, digest⟩ : RecordSeal))
      | _ => throw invalidRange
    let c : RecordChunk := ⟨attempt, ordinal, field, offset, ← parseOrdinal s, ← parseOrdinal r,
      ← parseHex token, terminal, ← parseHex payload⟩
    let some size := c.size? | throw invalidRange
    unless c.snapshot.size == 64 && c.reportSize ≤ budget &&
        c.sourceSize + terminal.elim 0 (·.outcomeSize) ≤ budget &&
        fits size offset limit c.bytes do throw invalidRange
    return .chunk c
  | _ => throw invalidRange

/-- For a wire request, the two SQL slice lengths suffice to extend a
correct prefix of the combined payload. This assumes faithful bytea
extraction and the same source and outcome as the earlier ranges. -/
public theorem terminal_prefix {source outcome prior left right : ByteArray}
    {offset limit : Nat} (wire : limit ≤ 1073741823)
    (prefixOk : prior = (source ++ outcome).extract 0 offset)
    (fromSource : left = source.extract offset (offset + limit))
    (fromOutcome : right = outcome.extract (offset - source.size)
      (offset - source.size + min (min limit 1073741823) (offset + limit - source.size))) :
    prior ++ (left ++ right) = (source ++ outcome).extract 0 (offset + limit) := by
  apply Journal.append_report_chunk_preserves_prefix _ _ _ offset limit prefixOk
  rw [fromSource, fromOutcome, ByteArray.extract_append, Nat.min_eq_left wire]
  congr 2
  omega

-- At a sealed frontier, join the two *slices*, never the complete bytea
-- values. The outcome starts at max(offset - sourceSize, 0) and receives
-- only the part of the request extending beyond the source.
private def frontierQuery (attempt : Attempt) (count offset limit budget : Nat) (closed : Bool) : String :=
  -- Open offsets qualify the row before admission. At a seal the joint
  -- metadata budget is checked before the combined offset.
  let selected := if closed then "IS NOT NULL" else s!"IS NULL AND {offset} <= length(a.source)"
  let data := if closed then
      s!"length(a.outcome) || ':' || encode(sha256(a.source) || sha256(a.outcome), 'hex') || ':' ||
        encode({slice "a.source" offset limit}, 'hex') ||
        encode(substr(a.outcome,
          (greatest(0, {offset} - length(a.source)) + 1)::int,
          least({min limit 1073741823}, greatest(0, {offset + limit} - length(a.source)))::int), 'hex')"
    else
      s!"encode(sha256(a.source), 'hex') || ':' || encode({slice "a.source" offset limit}, 'hex')"
  s!"SELECT coalesce((SELECT CASE WHEN {metadata} > {budget} THEN 'large'
      WHEN {offset} > {metadata} THEN 'absent'
      ELSE length(a.source) || ':' || {data} END
    FROM hydra_evaluation_journal.attempts a WHERE {key attempt}
      AND a.next_ordinal = {count} AND a.outcome {selected}), 'absent')"

/-- Observe exactly the requested sealed end, with one stable split and
a separate hash for each side of the boundary. -/
public def terminalChunks (h : Protected id) : TerminalChunks :=
    fun attempt count offset limit budget => do
  checkRequest offset limit
  let answer ← h.read (frontierQuery attempt count offset limit budget true)
  match answer.splitOn ":" with
  | ["absent"] => return .absent
  | ["large"] => return .tooLarge
  | [s, o, token, payload] =>
    let source ← parseOrdinal s
    let outcome ← parseOrdinal o
    let snapshot ← parseHex token
    let bytes ← parseHex payload
    unless snapshot.size == 64 && source + outcome ≤ budget &&
        fits (source + outcome) offset limit bytes do throw invalidRange
    return .chunk ⟨attempt, count, offset, source, outcome, snapshot, bytes⟩
  | _ => throw invalidRange

/-- An append or seal makes the old open frontier ineligible. -/
public def openSourceChunks (h : Protected id) : OpenSourceChunks :=
    fun attempt next offset limit budget => do
  checkRequest offset limit
  let answer ← h.read (frontierQuery attempt next offset limit budget false)
  match answer.splitOn ":" with
  | ["absent"] => return .absent
  | ["large"] => return .tooLarge
  | [s, token, payload] =>
    let size ← parseOrdinal s
    let snapshot ← parseHex token
    let bytes ← parseHex payload
    unless snapshot.size == 32 && size ≤ budget && fits size offset limit bytes do throw invalidRange
    return .chunk ⟨attempt, next, offset, size, snapshot, bytes⟩
  | _ => throw invalidRange

end Hydra.Evaluator.PostgresJournal.Protected
