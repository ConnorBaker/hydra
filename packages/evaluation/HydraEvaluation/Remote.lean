module

public import HydraEvaluationApi.Backend
public import HydraEvaluationApi.Journal
public import HydraIngestion.ReportDelivery

/-!
Read a durable report journal incrementally. The materialized prefix retains
the contents needed to validate exact overlap. A controller can reconstruct it
by replaying the attempt from ordinal zero.
-/

namespace Hydra.Evaluator.Remote

open Hydra.Evaluator.Journal

/-- A local observation of an unusable reply, cursor, or polling context. -/
public inductive Error where
  | invalidLimit
  | unknownAttempt
  | offsetAhead (next : Nat)
  | expired (firstAvailable : Nat)
  | invalidOffsetAhead (requested next : Nat)
  | invalidExpired (requested firstAvailable : Nat)
  | wrongAttempt
  | wrongSource
  | wrongStart (expected actual : Nat)
  | oversizedPage
  | noncontiguous (expected actual : Nat)
  | conflictingReport (ordinal : Nat)
  | conflictingTerminal
  | beyondTerminal (reportCount : Nat)
  | missingReport (ordinal : Nat)
  | cancelled
  | idleBudgetExhausted
  deriving DecidableEq, BEq, Repr

/-- One materialized prefix of reports bound to an expected attempt and source. -/
public structure Cursor (Source Report Outcome : Type) where
  private mk ::
  /-- Attempt whose pages this cursor can accept. -/
  attempt : Attempt
  /-- Expected immutable binding supplied by the caller. -/
  source : Source
  /-- Accepted contents in consecutive ordinal order. -/
  received : Array Report
  /-- The first matching marker, even while later reports remain unread. -/
  terminal : Option (Terminal Outcome)

/-- Begin or replay an invocation from ordinal zero. The caller validates the
expected input binding for its request. -/
public def Cursor.initial (attempt : Attempt) (source : Source) : Cursor Source Report Outcome :=
  ⟨attempt, source, #[], none⟩

/-- The first ordinal that has yet to be accepted. -/
public def Cursor.next (cursor : Cursor Source Report Outcome) : Nat := cursor.received.size

private def Cursor.completedMarker (cursor : Cursor Source Report Outcome) : Option (Terminal Outcome) :=
  cursor.terminal.filter (fun terminal => terminal.reportCount == cursor.next)

/-- Observe the producer's terminal outcome once every declared report has arrived. -/
public def Cursor.outcome (cursor : Cursor Source Report Outcome) : Option Outcome :=
  cursor.completedMarker.map Terminal.outcome

/-- The updated prefix and the reports newly accepted by one page. -/
public structure Progress (Source Report Outcome : Type) where
  private mk ::
  /-- The prefix after the page. -/
  cursor : Cursor Source Report Outcome
  /-- Fresh reports with their original ordinals, in order. -/
  reports : Array (ReportAt Report)

/-- Interpret the accepted observations as delivery events. A terminal event
can be replayed once the cursor reaches its bound. Name coverage requires
evidence beyond the journal's terminal marker. -/
public def Progress.delivery (progress : Progress Source Report Outcome)
    (interpret : Report → Name × Except Diagnostic Job) :
    List (ReportDelivery.Event Name Job Diagnostic Outcome) :=
  let reports := progress.reports.toList.map fun row =>
    let (name, answer) := interpret row.report
    ReportDelivery.Event.report row.ordinal name answer
  reports ++ (progress.cursor.completedMarker.map fun terminal =>
    ReportDelivery.Event.ended ⟨terminal.reportCount, terminal.outcome, none⟩).toList

private def validatePage [DecidableEq Source] [DecidableEq Outcome]
    (attempt : Attempt) (source : Source) (next : Nat) (prior : Option (Terminal Outcome))
    (page : Page Source Report Outcome) (limit : Nat) : Except Error (Option (Terminal Outcome)) := do
  if limit == 0 then throw .invalidLimit
  unless page.attempt = attempt do throw .wrongAttempt
  unless page.source = source do throw .wrongSource
  if next < page.start then throw (.noncontiguous next page.start)
  if limit < page.reports.size then throw .oversizedPage
  let terminal ← match prior, page.terminal with
    | some retained, some observed =>
      if retained = observed then pure (some retained) else throw .conflictingTerminal
    | some retained, none => pure (some retained)
    | none, observed => pure observed
  if let some marker := terminal then
    if marker.reportCount < max next (page.start + page.reports.size) then
      throw (.beyondTerminal marker.reportCount)
    if page.terminal.isSome && page.reports.isEmpty && page.start < marker.reportCount then
      throw (.missingReport page.start)
  let mut ordinal := page.start
  for row in page.reports do
    unless row.ordinal == ordinal do throw (.noncontiguous ordinal row.ordinal)
    ordinal := ordinal + 1
  return terminal

/-- Validate a bounded page, allowing exact replay of an earlier page. A
conflicting report or marker rejects the page. The first marker survives
replays of snapshots taken before the producer sealed. -/
public def Cursor.acceptPage [DecidableEq Source] [DecidableEq Report] [DecidableEq Outcome]
    (cursor : Cursor Source Report Outcome) (page : Page Source Report Outcome) (limit : Nat) :
    Except Error (Progress Source Report Outcome) := do
  let terminal ← validatePage cursor.attempt cursor.source cursor.next cursor.terminal page limit
  let mut received := cursor.received
  let mut fresh := #[]
  let mut ordinal := page.start
  for row in page.reports do
    if ordinal == received.size then
      received := received.push row.report
      fresh := fresh.push row
    else
      unless received[ordinal]? = some row.report do throw (.conflictingReport ordinal)
    ordinal := ordinal + 1
  return ⟨{ cursor with received, terminal }, fresh⟩

/-- Read only the next page of an open prefix. The caller retains the exact
prefix in its own storage and supplies its length and first observed marker.
No overlap is accepted. The result includes the retained marker even if the
new snapshot predates it. -/
public def pollFresh [DecidableEq Source] [DecidableEq Outcome]
    (reader : Reader Source Report Outcome) (attempt : Attempt) (source : Source)
    (next : Nat) (prior : Option (Terminal Outcome)) (limit : Nat) :
    IO (Except Error (Page Source Report Outcome)) := do
  if limit == 0 then return .error .invalidLimit
  match ← reader.readPage attempt next limit with
  | .unknown => return .error .unknownAttempt
  | .offsetAhead bound =>
    return .error (if bound < next then .offsetAhead bound else .invalidOffsetAhead next bound)
  | .expired firstAvailable =>
    return .error (if next < firstAvailable then .expired firstAvailable
      else .invalidExpired next firstAvailable)
  | .page page =>
    if page.start != next then return .error (.wrongStart next page.start)
    return do
      let terminal ← validatePage attempt source next prior page limit
      if let some marker := terminal then
        if page.reports.isEmpty && next < marker.reportCount then throw (.missingReport next)
      return { page with terminal }

/-- Read and apply one page at the current cursor. The effectful reader must
answer the exact requested start. An offset-ahead bound must precede the cursor
and an expired bound must follow it. A running empty page has a successful
result with no new reports or observed outcome. I/O failures propagate. -/
public def poll [DecidableEq Source] [DecidableEq Report] [DecidableEq Outcome]
    (reader : Reader Source Report Outcome) (cursor : Cursor Source Report Outcome) (limit : Nat) :
    IO (Except Error (Progress Source Report Outcome)) := do
  if limit == 0 then return .error .invalidLimit
  if cursor.outcome.isSome then return .ok ⟨cursor, #[]⟩
  match ← pollFresh reader cursor.attempt cursor.source cursor.next cursor.terminal limit with
  | .error cause => return .error cause
  | .ok page =>
    let received := cursor.received ++ page.reports.map (·.report)
    return .ok ⟨{ cursor with received, terminal := page.terminal }, page.reports⟩

/-- Control for a caller that wants continuous delivery. The reader and wait
actions set their own I/O deadlines. Cancellation is checked between reads. -/
public structure Polling where
  /-- Number of successive idle pages that can be retried. -/
  maxIdlePolls : Nat
  /-- Wait before retrying an idle page. -/
  wait : IO Unit
  /-- Observe cooperative task cancellation. -/
  cancelled : IO Bool := do IO.checkCanceled

/-- Replay an attempt from ordinal zero through the one-invocation evaluator
interface. Locally observed cancellation and exhausted wait budget are separate
from a producer's terminal outcome. A durable consumer can use `poll` directly
to record work before advancing its cursor, or replay the same report identities
after failure. -/
public def backend [DecidableEq Source] [DecidableEq Event] [DecidableEq Outcome]
    (reader : Reader Source Event Outcome) (attempt : Attempt) (source : Source) (limit : Nat)
    (polling : Polling) (interpret : Event → List String × Except Diagnostic Job) :
    Backend Event Job Diagnostic (Except Error Outcome) where
  interpret := interpret
  run emit := do
    let mut cursor := Cursor.initial attempt source
    let mut idle := 0
    repeat
      if ← polling.cancelled then return .error .cancelled
      match ← poll reader cursor limit with
      | .error failure => return .error failure
      | .ok progress =>
        for row in progress.reports do emit row.report
        if let some outcome := progress.cursor.outcome then return .ok outcome
        cursor := progress.cursor
        if progress.reports.isEmpty then
          if ← polling.cancelled then return .error .cancelled
          if idle == polling.maxIdlePolls then return .error .idleBudgetExhausted
          idle := idle + 1
          polling.wait
        else
          idle := 0
    return .error .cancelled

end Hydra.Evaluator.Remote
