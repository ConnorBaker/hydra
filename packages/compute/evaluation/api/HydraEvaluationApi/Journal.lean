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
  | absent
  | tooLarge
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

/-- The full stored length of the report. -/
@[expose] public def ReportChunk.size {Source Outcome : Type}
    (c : ReportChunk Source Outcome) : Nat :=
  c.header.size

/-- The original binding of the attempt. -/
@[expose] public def ReportChunk.source {Source Outcome : Type}
    (c : ReportChunk Source Outcome) : Source :=
  c.header.source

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

/-- Metadata for a bounded slice of the immutable source followed by the
terminal outcome at the exclusive end of a sealed attempt. -/
public structure TerminalHeader where
  sourceSize : Nat
  outcomeSize : Nat
  snapshot : ByteArray

/-- A bounded slice of the immutable source followed by the terminal outcome
at the exclusive end of a sealed attempt. The snapshot identity must remain
stable for these exact values and distinguish changes to either component. -/
public abbrev TerminalChunk := BlobChunk TerminalHeader Empty

@[expose] public def TerminalChunk.reportCount (c : TerminalChunk) : Nat :=
  c.ordinal

@[expose] public def TerminalChunk.sourceSize (c : TerminalChunk) : Nat :=
  c.header.sourceSize

@[expose] public def TerminalChunk.outcomeSize (c : TerminalChunk) : Nat :=
  c.header.outcomeSize

@[expose] public def TerminalChunk.snapshot (c : TerminalChunk) : ByteArray :=
  c.header.snapshot

/-- An open attempt or a different terminal count supplies no such page. -/
public abbrev TerminalChunkResult := BlobChunkResult TerminalHeader Empty

/-- Read the terminal at a fixed attempt and exclusive count. The remaining
arguments are byte offset, maximum slice length and maximum combined length. -/
public abbrev TerminalChunks := BlobChunks TerminalHeader Empty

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

@[expose] public def RecordChunk.field (c : RecordChunk) : RecordField :=
  c.header.field

@[expose] public def RecordChunk.sourceSize (c : RecordChunk) : Nat :=
  c.header.sourceSize

@[expose] public def RecordChunk.reportSize (c : RecordChunk) : Nat :=
  c.header.reportSize

@[expose] public def RecordChunk.snapshot (c : RecordChunk) : ByteArray :=
  c.header.snapshot

/-- The requested component's exact size, absent for an unsealed outcome. -/
@[expose] public def RecordChunk.size? (c : RecordChunk) : Option Nat :=
  match c.field with
  | .source => some c.sourceSize
  | .report => some c.reportSize
  | .outcome => c.terminal.map (·.outcomeSize)

public abbrev RecordChunkResult := BlobChunkResult RecordBlobHeader RecordSeal

/-- Read an ordinal's component at a byte offset with a slice limit. The
last bound applies separately to the report and to the source plus outcome. -/
public abbrev RecordChunks := Attempt → Nat → RecordField → Nat → Nat → Nat → IO RecordChunkResult

/-- Metadata for a source slice from an open attempt at its exact next ordinal. -/
public structure OpenSourceHeader where
  sourceSize : Nat
  snapshot : ByteArray

/-- A source slice from an open attempt at its exact next ordinal.
The snapshot identifies the immutable bytes of the full source. -/
public abbrev OpenSourceChunk := BlobChunk OpenSourceHeader Empty

@[expose] public def OpenSourceChunk.nextOrdinal (c : OpenSourceChunk) : Nat :=
  c.ordinal

@[expose] public def OpenSourceChunk.sourceSize (c : OpenSourceChunk) : Nat :=
  c.header.sourceSize

@[expose] public def OpenSourceChunk.snapshot (c : OpenSourceChunk) : ByteArray :=
  c.header.snapshot

/-- No slice is available when the attempt is absent, has moved beyond
the supplied ordinal, is behind it, or has sealed. -/
public abbrev OpenSourceChunkResult := BlobChunkResult OpenSourceHeader Empty

/-- Read the source at an exact open frontier. The remaining arguments
are byte offset, maximum slice length and maximum source length. -/
public abbrev OpenSourceChunks := BlobChunks OpenSourceHeader Empty

/-- Header types that carry a byte length for the source binding. -/
public class HasSourceSize (Header : Type) where
  sourceSize : Header → Nat

/-- Header types that carry a backend snapshot identifier. -/
public class HasSnapshot (Header : Type) where
  snapshot : Header → ByteArray

public instance : HasSourceSize TerminalHeader := ⟨TerminalHeader.sourceSize⟩
public instance : HasSourceSize RecordBlobHeader := ⟨RecordBlobHeader.sourceSize⟩
public instance : HasSourceSize OpenSourceHeader := ⟨OpenSourceHeader.sourceSize⟩

public instance : HasSnapshot TerminalHeader := ⟨TerminalHeader.snapshot⟩
public instance : HasSnapshot RecordBlobHeader := ⟨RecordBlobHeader.snapshot⟩
public instance : HasSnapshot OpenSourceHeader := ⟨OpenSourceHeader.snapshot⟩

@[expose] public def BlobChunk.size {Source Seal : Type}
    (c : BlobChunk (ReportHeader Source) Seal) : Nat :=
  c.header.size

@[expose] public def BlobChunk.source {Source Seal : Type}
    (c : BlobChunk (ReportHeader Source) Seal) : Source :=
  c.header.source

@[expose] public def BlobChunk.sourceSize {Header Seal : Type} [HasSourceSize Header]
    (c : BlobChunk Header Seal) : Nat :=
  HasSourceSize.sourceSize c.header

@[expose] public def BlobChunk.snapshot {Header Seal : Type} [HasSnapshot Header]
    (c : BlobChunk Header Seal) : ByteArray :=
  HasSnapshot.snapshot c.header

@[expose] public def BlobChunk.reportCount {Seal : Type}
    (c : BlobChunk TerminalHeader Seal) : Nat :=
  c.ordinal

@[expose] public def BlobChunk.outcomeSize {Seal : Type}
    (c : BlobChunk TerminalHeader Seal) : Nat :=
  c.header.outcomeSize

@[expose] public def BlobChunk.field {Seal : Type}
    (c : BlobChunk RecordBlobHeader Seal) : RecordField :=
  c.header.field

@[expose] public def BlobChunk.reportSize {Seal : Type}
    (c : BlobChunk RecordBlobHeader Seal) : Nat :=
  c.header.reportSize

@[expose] public def BlobChunk.size? (c : RecordChunk) : Option Nat :=
  c.size?

@[expose] public def BlobChunk.nextOrdinal {Seal : Type}
    (c : BlobChunk OpenSourceHeader Seal) : Nat :=
  c.ordinal

/-- Accumulated byte buffer and header state across one bounded range pull. -/
public structure PullSession (Header : Type) where
  header : Header
  bytes : ByteArray

/-- Start a bounded pull at byte zero with the given initial header state. -/
@[expose] public def PullSession.start {Header : Type} (header : Header) : PullSession Header :=
  ⟨header, .empty⟩

/-- Drive a bounded range pull up to `fuel` steps until a step completes or fails. -/
@[expose] public def PullSession.pull {Header ε α : Type}
    (fuel : Nat) (initial : PullSession Header) (exhausted : ε)
    (step : PullSession Header → IO (Except ε (Sum (PullSession Header) α))) :
    IO (Except ε α) :=
  go fuel initial
where
  go : Nat → PullSession Header → IO (Except ε α)
    | 0, _ => pure (.error exhausted)
    | n + 1, s => do
      match ← step s with
      | .error e => return .error e
      | .ok (.inl next) => go n next
      | .ok (.inr done) => return .ok done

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
