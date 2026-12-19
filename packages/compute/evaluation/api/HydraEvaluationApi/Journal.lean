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
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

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

/-- A bounded byte range of one exact retained report. Source and terminal
metadata come from the snapshot that supplied this range. -/
public structure ReportChunk (Source Outcome : Type) where
  /-- The attempt owning the report. -/
  attempt : Attempt
  /-- The report position, independent of the byte cursor. -/
  ordinal : Nat
  /-- The offset of the first returned byte. -/
  offset : Nat
  /-- The full stored length of the report. -/
  size : Nat
  /-- The original binding of the attempt. -/
  source : Source
  /-- The exact seal, when visible in this read. -/
  terminal : Option (Terminal Outcome)
  /-- Exactly the requested range up to the end of the retained report. -/
  bytes : ByteArray

/-- Observe one range, or report why it could not be read. -/
public inductive ReportChunkResult (Source Outcome : Type) where
  | absent
  | metadataTooLarge
  | chunk (value : ReportChunk Source Outcome)

/-- Read one already retained report, starting at a byte offset. The last
two arguments bound the report slice and the combined source and outcome
bytes read by the adapter. A read supplies no producer authority. -/
public abbrev ReportChunks (Source Outcome : Type) :=
  Attempt → Nat → Nat → Nat → Nat → IO (ReportChunkResult Source Outcome)

/-- A bounded slice of the immutable source followed by the terminal outcome
at the exclusive end of a sealed attempt. The snapshot identity must remain
stable for these exact values and distinguish changes to either component. -/
public structure TerminalChunk where
  attempt : Attempt
  reportCount : Nat
  offset : Nat
  sourceSize : Nat
  outcomeSize : Nat
  snapshot : ByteArray
  bytes : ByteArray

/-- An open attempt or a different terminal count supplies no such page. -/
public inductive TerminalChunkResult where
  | absent
  | tooLarge
  | chunk (value : TerminalChunk)

/-- Read the terminal at a fixed attempt and exclusive count. The remaining
arguments are byte offset, maximum slice length and maximum combined length. -/
public abbrev TerminalChunks := Attempt → Nat → Nat → Nat → Nat → IO TerminalChunkResult

/-- Each retained component has its own byte cursor. -/
public inductive RecordField where
  | source
  | report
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

/-- A byte range from one report or its associated metadata. The snapshot
identifies the immutable source and report together. Sealing cannot change
that pair. A seal has its own identity and may appear during the pull. -/
public structure RecordChunk where
  /-- The evaluator invocation and attempt that produced this record. -/
  attempt : Attempt
  /-- The position of the report within the attempt. -/
  ordinal : Nat
  /-- The component whose bytes this response carries. -/
  field : RecordField
  /-- The starting byte offset within that component. -/
  offset : Nat
  /-- Total size in bytes of the encoded source binding. -/
  sourceSize : Nat
  /-- Total size in bytes of the encoded report. -/
  reportSize : Nat
  /-- The backend's identifier for the source and report pair. -/
  snapshot : ByteArray
  /-- The seal observed by this read. An open read has no seal. -/
  terminal : Option RecordSeal
  /-- The contiguous bytes beginning at the stated offset. -/
  bytes : ByteArray

/-- The requested component's exact size, absent for an unsealed outcome. -/
public def RecordChunk.size? (c : RecordChunk) : Option Nat :=
  match c.field with
  | .source => some c.sourceSize
  | .report => some c.reportSize
  | .outcome => c.terminal.map (·.outcomeSize)

public inductive RecordChunkResult where
  | absent
  | tooLarge
  | chunk (value : RecordChunk)

/-- Read an ordinal's component at a byte offset with a slice limit. The
last bound applies separately to the report and to the source plus outcome. -/
public abbrev RecordChunks := Attempt → Nat → RecordField → Nat → Nat → Nat → IO RecordChunkResult

/-- A source slice from an open attempt at its exact next ordinal.
The snapshot identifies the immutable bytes of the full source. -/
public structure OpenSourceChunk where
  attempt : Attempt
  nextOrdinal : Nat
  offset : Nat
  sourceSize : Nat
  snapshot : ByteArray
  bytes : ByteArray

/-- No slice is available when the attempt is absent, has moved beyond
the supplied ordinal, is behind it, or has sealed. -/
public inductive OpenSourceChunkResult where
  | absent
  | tooLarge
  | chunk (value : OpenSourceChunk)

/-- Read the source at an exact open frontier. The remaining arguments
are byte offset, maximum slice length and maximum source length. -/
public abbrev OpenSourceChunks := Attempt → Nat → Nat → Nat → Nat → IO OpenSourceChunkResult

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

/-- Durable writes for report collection and a reader for committed results.
Each write compares and updates at one committed state. An I/O failure leaves
the caller uncertain about the write. The calling protocol supplies authority
to write the named attempt. -/
public structure Store (Source Report Outcome : Type) where
  /-- Bind the attempt to its original source. An exact retry replays. -/
  begin : Attempt → Source → IO BeginResult
  /-- Only the next ordinal can append. An occupied ordinal replays its exact
  report or conflicts, including after sealing. -/
  append : Attempt → Nat → Report → IO AppendResult
  /-- The first seal must match the committed report count. An exact retry
  replays and any other seal conflicts. -/
  «seal» : Attempt → Terminal Outcome → IO SealResult
  /-- Read the same committed journal used by the writer. -/
  reader : Reader Source Report Outcome

end Hydra.Evaluator.Journal
