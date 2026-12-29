module

public import Init.System.IO

/-!
The journal records reports for one evaluation attempt in an immutable order.
An attempt binds its inputs before publishing any reports. A reader can recover
that binding from a page and read the same attempt after losing its cursor.
-/

namespace Hydra.Evaluator.Journal

/-- One evaluator run for a logical invocation. Replacing a lost producer uses
a different attempt number. -/
public structure Attempt where
  invocation : UInt64
  number : UInt64
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Hashable

/-- A report and its immutable ordinal within the attempt. -/
public structure ReportAt (Report : Type) where
  ordinal : Nat
  report : Report
  deriving DecidableEq, Repr

/-- The producer's terminal observation and exclusive bound on report ordinals.
The marker certifies how many reports were committed. Coverage of job names
requires separate evidence. -/
public structure Terminal (Outcome : Type) where
  reportCount : Nat
  outcome : Outcome
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- A contiguous portion of one attempt at a committed snapshot. The marker
can be visible before the consumer has read the last page of reports. -/
public structure Page (Source Report Outcome : Type) where
  attempt : Attempt
  source : Source
  start : Nat
  reports : Array (ReportAt Report)
  terminal : Option (Terminal Outcome)
  deriving DecidableEq, Repr

/-- Keep the page structure while comparing each encoded component
independently. No concatenation or interpretation of wire labels is needed. -/
@[expose] public def Page.evidence {α : Type} (page : Page ByteArray ByteArray ByteArray)
    (identify : ByteArray → α) : Page α α α :=
  ⟨page.attempt, identify page.source, page.start,
    page.reports.map (fun row => ⟨row.ordinal, identify row.report⟩),
    page.terminal.map (fun marker => ⟨marker.reportCount, identify marker.outcome⟩)⟩

/-- The observation of one page request. -/
public inductive ReadResult (Source Report Outcome : Type) where
  | unknown
  | offsetAhead (next : Nat)
  | expired (firstAvailable : Nat)
  | page (value : Page Source Report Outcome)
  deriving Repr

/-- Read through a configured journal. The order of the numeric parameters is
start ordinal, maximum report count. The limit must be positive. A page
returns the original input binding and the requested start, with contiguous
reports beginning at that ordinal. A committed report at the requested start
is included whenever retained. The reply includes a marker exactly when the
attempt is sealed in that snapshot. Unknown attempts, cursors beyond the
committed prefix, and retention loss are explicit results. An I/O failure
leaves the read unobserved. -/
public structure Reader (Source Report Outcome : Type) where
  /-- Read at the given attempt and start ordinal, with a positive report limit. -/
  readPage : Attempt → Nat → Nat → IO (ReadResult Source Report Outcome)

/-- A bounded byte range of one retained artifact with format-specific metadata
and an optional terminal seal. -/
public structure BlobChunk (Header Seal : Type) where
  /-- The attempt owning the artifact. -/
  attempt : Attempt
  /-- The position or frontier ordinal within the attempt. -/
  ordinal : Nat
  /-- The offset of the first returned byte. -/
  offset : Nat
  /-- Artifact-specific metadata from this snapshot. -/
  header : Header
  /-- The exact seal, when visible in this read. -/
  terminal : Option Seal
  /-- Exactly the requested range up to the end of the retained artifact. -/
  bytes : ByteArray

/-- Observe one bounded blob range, or report why it could not be read. -/
public inductive BlobChunkResult (Header Seal : Type) where
  /-- The requested attempt, ordinal, or byte offset is absent. -/
  | absent
  /-- The stored payload or metadata exceeds the configured budget. -/
  | tooLarge
  /-- A valid slice starting at the requested byte offset. -/
  | chunk (value : BlobChunk Header Seal)

/-- Read one retained blob range starting at a byte offset. -/
public abbrev BlobChunks (Header Seal : Type) :=
  Attempt → Nat → Nat → Nat → Nat → IO (BlobChunkResult Header Seal)

/-- Metadata for one retained report range. -/
public structure ReportHeader (Source : Type) where
  /-- The full stored length of the report. -/
  size : Nat
  /-- The original binding of the attempt. -/
  source : Source

/-- A bounded byte range of one exact retained report. Source and terminal
metadata come from the snapshot that supplied this range. -/
public abbrev ReportChunk (Source Outcome : Type) :=
  BlobChunk (ReportHeader Source) (Terminal Outcome)

/-- Metadata for a bounded slice of the immutable source followed by the
terminal outcome at the exclusive end of a sealed attempt. -/
public structure TerminalHeader where
  /-- Total size in bytes of the encoded source binding. -/
  sourceSize : Nat
  /-- Total size in bytes of the encoded terminal outcome. -/
  outcomeSize : Nat
  /-- Stable snapshot identifier binding both components. -/
  snapshot : ByteArray

/-- A bounded slice of the immutable source followed by the terminal outcome
at the exclusive end of a sealed attempt. The snapshot identity must remain
stable for these exact values and distinguish changes to either component. -/
public abbrev TerminalChunk := BlobChunk TerminalHeader Empty

/-- Each retained component has its own byte cursor. -/
public inductive RecordField where
  /-- The immutable input source binding. -/
  | source
  /-- The ordinal's evaluation report bytes. -/
  | report
  /-- The sealed terminal outcome bytes. -/
  | outcome
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

/-- The identifier pins the exact terminal bytes, including an empty outcome. -/
public structure RecordSeal where
  /-- Exclusive report count in the sealed journal. -/
  reportCount : Nat
  /-- Size in bytes of the encoded outcome. -/
  outcomeSize : Nat
  /-- The backend's identifier for those outcome bytes. -/
  snapshot : ByteArray
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

/-- Metadata for one byte range of a report or its associated source or outcome. -/
public structure RecordBlobHeader where
  /-- The component whose bytes this response carries. -/
  field : RecordField
  /-- Total size in bytes of the encoded source binding. -/
  sourceSize : Nat
  /-- Total size in bytes of the encoded report. -/
  reportSize : Nat
  /-- The backend's identifier for the source and report pair. -/
  snapshot : ByteArray

/-- A byte range from one report or its associated metadata. The snapshot
identifies the immutable source and report together. Sealing cannot change
that pair. A seal has its own identity and may appear during the pull. -/
public abbrev RecordChunk := BlobChunk RecordBlobHeader RecordSeal

/-- The requested component's exact size, absent for an unsealed outcome. -/
@[expose] public def RecordChunk.size? (c : RecordChunk) : Option Nat :=
  match c.header.field with
  | .source => some c.header.sourceSize
  | .report => some c.header.reportSize
  | .outcome => c.terminal.map (·.outcomeSize)

/-- Metadata for a source slice from an open attempt at its exact next ordinal. -/
public structure OpenSourceHeader where
  /-- Total size in bytes of the encoded source binding. -/
  sourceSize : Nat
  /-- Snapshot identifier of the immutable source bytes. -/
  snapshot : ByteArray

/-- A source slice from an open attempt at its exact next ordinal.
The snapshot identifies the immutable bytes of the full source. -/
public abbrev OpenSourceChunk := BlobChunk OpenSourceHeader Empty

/-- Appending a range of the same immutable report at the current byte
cursor preserves the exact retained prefix. -/
public theorem append_report_chunk_preserves_prefix (report reconstructed fragment : ByteArray)
    (offset limit : Nat) (retainedPrefix : reconstructed = report.extract 0 offset)
    (retainedFragment : fragment = report.extract offset (offset + limit)) :
    reconstructed ++ fragment = report.extract 0 (offset + limit) := by
  rw [retainedPrefix, retainedFragment, ByteArray.extract_append_extract]
  simp [Nat.max_eq_right (Nat.le_add_right offset limit)]

/-- A reconstructed exact prefix at the complete report length is the
retained report itself. -/
public theorem retained_report_of_complete_prefix (report reconstructed : ByteArray)
    (retainedPrefix : reconstructed = report.extract 0 reconstructed.size)
    (complete : reconstructed.size = report.size) : reconstructed = report := by
  simpa [complete] using retainedPrefix

/-- The result of registering an attempt and its immutable input binding. -/
public inductive BeginResult where
  | created
  | replayed
  | conflict
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- The result of trying to prevent a producer from acquiring an unused
attempt. Only creation and exact replay attest that this operation won. -/
public inductive PrelaunchResult where
  /-- The attempt was unused. Binding and zero-report seal committed together. -/
  | created
  /-- This exact binding and outcome previously won the same operation. -/
  | replayed
  /-- An ordinary begin won for this binding, even if it has no reports. -/
  | occupied
  /-- The source differs, or the winning prelaunch outcome differs. -/
  | conflict
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Optional authority to bind and seal an unused attempt in one transition
competing with `Store.begin`. A successful creation installs the source, the
zero-report terminal with the supplied outcome and the provenance of this
operation. A subsequent ordinary begin for the same binding replays and
cannot admit a producer. No existing attempt is modified. An ordinary
begin followed by an identical zero-report seal is still occupied.

Use the same durable authority as the producer and retain this distinction
across recovery. A failed I/O call leaves the result uncertain. Retry the
exact request. Reading a terminal cannot substitute for that retry. -/
public abbrev Prelaunch (Source Outcome : Type) :=
  Attempt → Source → Outcome → IO PrelaunchResult

/-- The result of appending a report at its declared ordinal. -/
public inductive AppendResult where
  | appended
  | replayed
  | conflict
  | unknown
  | closed
  | offsetAhead (next : Nat)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- The result of proposing the terminal observation and count. -/
public inductive SealResult where
  | sealed
  | replayed
  | conflict
  | unknown
  | countMismatch (next : Nat)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Durable writes for report collection and a reader for committed results,
parameterized by an effect monad `m`. Each write compares and updates at one
committed state. An I/O failure leaves the caller uncertain about the write.
The calling protocol supplies authority to write the named attempt. -/
public structure StoreM (m : Type → Type) (Source Report Outcome : Type) where
  /-- Bind the attempt to its original source. An exact retry replays. -/
  begin : Attempt → Source → m BeginResult
  /-- Only the next ordinal can append. An occupied ordinal replays its exact
  report or conflicts, including after sealing. -/
  append : Attempt → Nat → Report → m AppendResult
  /-- Optional batched append of contiguous reports starting at `start`.
  Must agree observationally with appending each report sequentially from
  `start`. When omitted, `StoreM.appendBatch` falls back to sequential calls. -/
  appendBatch? : Option (Attempt → Nat → Array Report → m AppendResult) := none
  /-- The first seal must match the committed report count. An exact retry
  replays and any other seal conflicts. -/
  «seal» : Attempt → Terminal Outcome → m SealResult
  /-- Read the same committed journal used by the writer. -/
  reader : Reader Source Report Outcome

/-- Append a contiguous batch sequentially using `store.append`, stopping at
the first non-accepting result. Returns `.replayed` when every report replayed
and `.appended` when empty or at least one new report was appended. -/
@[expose] public def StoreM.appendBatchSequential {m : Type → Type} [Monad m]
    {Source Report Outcome : Type}
    (store : StoreM m Source Report Outcome) (attempt : Attempt) (start : Nat)
    (reports : Array Report) (sawAppended : Bool := false) : m AppendResult :=
  go 0 (reports.isEmpty || sawAppended)
where
  go (i : Nat) (seen : Bool) : m AppendResult := do
    if h : i < reports.size then
      match ← store.append attempt (start + i) reports[i] with
      | .appended => go (i + 1) true
      | .replayed => go (i + 1) seen
      | other => return other
    else
      return if seen then .appended else .replayed
  termination_by reports.size - i

/-- Append a contiguous batch of reports starting at `start`, using the
adapter's native batch transaction when available and falling back to
`appendBatchSequential` otherwise. -/
@[expose] public def StoreM.appendBatch {m : Type → Type} [Monad m]
    {Source Report Outcome : Type}
    (store : StoreM m Source Report Outcome) (attempt : Attempt) (start : Nat)
    (reports : Array Report) : m AppendResult := do
  if reports.isEmpty then return .appended
  match store.appendBatch? with
  | some batch => batch attempt start reports
  | none => store.appendBatchSequential attempt start reports

/-- `IO`-specialized durable journal store interface. -/
public abbrev Store (Source Report Outcome : Type) := StoreM IO Source Report Outcome

/-- Append a contiguous batch sequentially using `store.append`, stopping at
the first non-accepting result. -/
public abbrev Store.appendBatchSequential {Source Report Outcome : Type}
    (store : Store Source Report Outcome) (attempt : Attempt) (start : Nat)
    (reports : Array Report) : IO AppendResult :=
  StoreM.appendBatchSequential store attempt start reports

/-- Append a contiguous batch of reports starting at `start`, using the
adapter's native batch transaction when available and falling back to
`appendBatchSequential` otherwise. -/
public abbrev Store.appendBatch {Source Report Outcome : Type}
    (store : Store Source Report Outcome) (attempt : Attempt) (start : Nat)
    (reports : Array Report) : IO AppendResult :=
  StoreM.appendBatch store attempt start reports

/-- Parse a canonical colon-delimited append receipt returned by SQL journal adapters. -/
public def parseAppendReceipt (parseOrdinal : String → Except String Nat)
    (reply : String) : Except String AppendResult :=
  match reply.splitOn ":" with
  | ["appended"] => .ok .appended
  | ["replayed"] => .ok .replayed
  | ["conflict"] => .ok .conflict
  | ["unknown"] => .ok .unknown
  | ["closed"] => .ok .closed
  | ["ahead", next] => .offsetAhead <$> parseOrdinal next
  | _ => .error "invalid append receipt"

/-- Parse a canonical colon-delimited seal receipt returned by SQL journal adapters. -/
public def parseSealReceipt (parseOrdinal : String → Except String Nat)
    (reply : String) : Except String SealResult :=
  match reply.splitOn ":" with
  | ["sealed"] => .ok .sealed
  | ["replayed"] => .ok .replayed
  | ["conflict"] => .ok .conflict
  | ["unknown"] => .ok .unknown
  | ["count-mismatch", next] => .countMismatch <$> parseOrdinal next
  | _ => .error "invalid seal receipt"

/-- Parse contiguous `ordinal:hexReport` page rows returned by SQL journal adapters. -/
public def parsePageRows (parseOrdinal : String → Except String Nat)
    (parseBlob : String → Except String ByteArray)
    (rows : List String) (start : Nat) (invalid : String) :
    Except String (Array (ReportAt ByteArray)) := do
  let mut reports := #[]
  for row in rows do
    let [digits, encoded] := row.splitOn ":" | throw invalid
    let ordinal ← parseOrdinal digits
    unless ordinal == start + reports.size do throw invalid
    reports := reports.push ⟨ordinal, ← parseBlob encoded⟩
  return reports

/-- Check the exact offset and length of a returned component, including
the empty range at the end and an empty component at zero. -/
@[expose] public def fits (size offset limit : Nat) (bytes : ByteArray) : Bool :=
  decide (offset ≤ size ∧ bytes.size = min limit (size - offset))

/-- Decode an encoded blob and refine its exact byte size. -/
public def parseExactBytes (n : Nat) (parseBlob : String → Except String ByteArray)
    (encoded invalid : String) : Except String { b : ByteArray // b.size = n } := do
  let bytes ← parseBlob encoded
  if h : bytes.size = n then return ⟨bytes, h⟩
  else throw invalid

/-- Dispatch the canonical colon-delimited prefix of a SQL range reply. -/
public def parseRangeReply {Header Seal : Type} (row : String)
    (decode : List String → Except String (BlobChunkResult Header Seal)) :
    Except String (BlobChunkResult Header Seal) :=
  match row.splitOn ":" with
  | ["absent"] => .ok .absent
  | ["large"] | ["metadata-too-large"] => .ok .tooLarge
  | fields => decode fields

/-- Parse the shared header/rows format returned by SQLite and PostgreSQL
`readBounded` queries. Returns `.ok none` only when metadata or the first
report exceeds `budget`. -/
public def parseBoundedReply (parseOrdinal : String → Except String Nat)
    (parseBlob : String → Except String ByteArray)
    (budget : Nat) (attempt : Attempt) (start limit : Nat)
    (header : String) (rows : List String) (invalid : String) :
    Except String (Option (ReadResult ByteArray ByteArray ByteArray)) := do
  if header == "unknown" && rows.isEmpty then return some .unknown
  let count :: fields := header.splitOn ":" | throw invalid
  let next ← parseOrdinal count
  if next < start then
    unless fields == ["ahead"] && rows.isEmpty do throw invalid
    return some (.offsetAhead next)
  unless rows.length == min limit (next - start) do throw invalid
  let (kept, omitted) := rows.span (!·.endsWith ":!")
  for row in omitted, i in [start + kept.length : next] do
    unless row == s!"{i}:!" do throw invalid
  let reports ← parsePageRows parseOrdinal parseBlob kept start invalid
  let (source, terminal) ← match fields with
    | ["large"] =>
      unless kept.isEmpty do throw invalid
      return none
    | ["running", source] => pure (source, none)
    | ["sealed", source, outcome] => pure (source, some (⟨next, ← parseBlob outcome⟩ : Terminal ByteArray))
    | _ => throw invalid
  if kept.isEmpty && !omitted.isEmpty then throw invalid
  let binding ← parseBlob source
  let fixed := binding.size + terminal.elim 0 (·.outcome.size)
  unless reports.foldl (fun total row => total + row.report.size) fixed ≤ budget do throw invalid
  return some (.page ⟨attempt, binding, start, reports, terminal⟩)

/-- Reject zero page sizes and clamp positive counts to signed 64-bit SQL limits. -/
public def boundedLimit (backend : String) (maxCount : Nat) : IO Nat := do
  if maxCount == 0 then throw (IO.userError s!"{backend} evaluation page size must be positive")
  return min maxCount 9223372036854775807

/-- Validate a positive bounded range request fitting within signed 64-bit SQL limits. -/
public def checkRangeRequest (offset limit : Nat) (invalid : String) : IO Unit := do
  unless 0 < limit && offset + limit < 9223372036854775807 do
    throw (IO.userError invalid)

/-- Decode a canonical `terminalChunks` SQL range reply shared by SQLite and PostgreSQL. -/
public def parseTerminalChunkReply (parseOrdinal : String → Except String Nat)
    (parseBlob : String → Except String ByteArray)
    (attempt : Attempt) (count offset limit budget : Nat) (invalid : String) :
    List String → Except String (BlobChunkResult TerminalHeader Empty)
  | [s, o, token, payload] => do
    let sourceSize ← parseOrdinal s
    let outcomeSize ← parseOrdinal o
    let snapshot : { b : ByteArray // b.size = 64 } ← parseExactBytes 64 parseBlob token invalid
    let bytes ← parseBlob payload
    let total := sourceSize + outcomeSize
    unless total ≤ budget && fits total offset limit bytes do throw invalid
    return .chunk ⟨attempt, count, offset, ⟨sourceSize, outcomeSize, snapshot.val⟩, none, bytes⟩
  | _ => throw invalid

/-- Decode a canonical `recordChunks` SQL range reply shared by SQLite and PostgreSQL. -/
public def parseRecordChunkReply (parseOrdinal : String → Except String Nat)
    (parseBlob : String → Except String ByteArray)
    (attempt : Attempt) (ordinal : Nat) (field : RecordField)
    (offset limit budget : Nat) (invalid : String) :
    List String → Except String (BlobChunkResult RecordBlobHeader RecordSeal)
  | s :: r :: token :: payload :: rest => do
    let terminal ← match rest with
      | ["open"] => pure none
      | [count, size, digest] => do
        let next ← parseOrdinal count
        unless ordinal < next do throw invalid
        let hash : { b : ByteArray // b.size = 32 } ← parseExactBytes 32 parseBlob digest invalid
        pure (some (⟨next, ← parseOrdinal size, hash.val⟩ : RecordSeal))
      | _ => throw invalid
    let snapshot : { b : ByteArray // b.size = 64 } ← parseExactBytes 64 parseBlob token invalid
    let c : RecordChunk := ⟨attempt, ordinal, offset,
      ⟨field, ← parseOrdinal s, ← parseOrdinal r, snapshot.val⟩, terminal, ← parseBlob payload⟩
    let some size := c.size? | throw invalid
    unless c.header.reportSize ≤ budget &&
        c.header.sourceSize + terminal.elim 0 (·.outcomeSize) ≤ budget &&
        fits size offset limit c.bytes do throw invalid
    return .chunk c
  | _ => throw invalid

/-- Decode a canonical `openSourceChunks` SQL range reply shared by SQLite and PostgreSQL. -/
public def parseOpenSourceChunkReply (parseOrdinal : String → Except String Nat)
    (parseBlob : String → Except String ByteArray)
    (attempt : Attempt) (next offset limit budget : Nat) (invalid : String) :
    List String → Except String (BlobChunkResult OpenSourceHeader Empty)
  | [s, token, payload] => do
    let size ← parseOrdinal s
    let snapshot : { b : ByteArray // b.size = 32 } ← parseExactBytes 32 parseBlob token invalid
    let bytes ← parseBlob payload
    unless size ≤ budget && fits size offset limit bytes do throw invalid
    return .chunk ⟨attempt, next, offset, ⟨size, snapshot.val⟩, none, bytes⟩
  | _ => throw invalid

end Hydra.Evaluator.Journal
