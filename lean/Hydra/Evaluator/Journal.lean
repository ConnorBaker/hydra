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
  deriving DecidableEq, BEq, Repr

/-- A report and its immutable ordinal within the attempt. -/
public structure ReportAt (Report : Type) where
  ordinal : Nat
  report : Report
  deriving Repr

/-- The producer's terminal observation and exclusive bound on report ordinals.
The marker certifies how many reports were committed. Coverage of job names
requires separate evidence. -/
public structure Terminal (Outcome : Type) where
  reportCount : Nat
  outcome : Outcome
  deriving DecidableEq, BEq, Repr

/-- A contiguous portion of one attempt at a committed snapshot. The marker
can be visible before the consumer has read the last page of reports. -/
public structure Page (Source Report Outcome : Type) where
  attempt : Attempt
  source : Source
  start : Nat
  reports : Array (ReportAt Report)
  terminal : Option (Terminal Outcome)
  deriving Repr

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

/-- The result of registering an attempt and its immutable input binding. -/
public inductive BeginResult where
  | created
  | replayed
  | conflict
  deriving DecidableEq, BEq, Repr

/-- The result of appending a report at its declared ordinal. -/
public inductive AppendResult where
  | appended
  | replayed
  | conflict
  | unknown
  | closed
  | offsetAhead (next : Nat)
  deriving DecidableEq, BEq, Repr

/-- The result of proposing the terminal observation and count. -/
public inductive SealResult where
  | sealed
  | replayed
  | conflict
  | unknown
  | countMismatch (next : Nat)
  deriving DecidableEq, BEq, Repr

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
