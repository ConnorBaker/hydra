module

public import HydraEvaluationApi.Journal

/-! Validate a single journal page against the caller's expected identity,
position and retained marker. A reader keeping its own prefix can advance
without materializing it again or interpreting the report payloads. -/

namespace Hydra.Evaluator.Remote

open Hydra.Evaluator.Journal

/-- Interpret payloads without access to the journal handle or permission to
change the page identity, offsets, report ordinals or terminal count. -/
public structure PayloadDecoder (Source Event Outcome : Type) where
  /-- Check a report at its physical ordinal. -/
  report : Nat → ByteArray → Except String Event
  /-- Validate any embedded attribution and restrictions on the report count. -/
  terminal : Attempt → Source → Nat → ByteArray → Except String Outcome

/-- Decode the selected reader's page. Invalid payloads fail the whole read.
The caller still checks the page metadata against the intended request. -/
public def PayloadDecoder.reader (decoder : PayloadDecoder Source Event Outcome)
    (raw : Reader Source ByteArray ByteArray) : Reader Source Event Outcome where
  readPage := fun attempt start limit => do
    match ← raw.readPage attempt start limit with
    | .unknown => return .unknown
    | .offsetAhead next => return .offsetAhead next
    | .expired firstAvailable => return .expired firstAvailable
    | .page page =>
      let reports ← page.reports.mapM fun entry => do
        let report ← IO.ofExcept (decoder.report entry.ordinal entry.report)
        return ⟨entry.ordinal, report⟩
      let terminal ← page.terminal.mapM fun marker => do
        let outcome ← IO.ofExcept (decoder.terminal page.attempt page.source marker.reportCount marker.outcome)
        return ⟨marker.reportCount, outcome⟩
      return .page ⟨page.attempt, page.source, page.start, reports, terminal⟩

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

/-- Validate page identity, bounds, positions and the terminal marker. A
caller accepting overlap must also compare each repeated report with its
retained payload. A fresh reader separately requires `page.start = next`. -/
public def validatePage [DecidableEq Source] [DecidableEq Outcome]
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

/-- Fuel-bounded monadic fold over consecutive journal pages fetched by `fetch`.
Stops early when `step` returns `none`, or when `fuel` is exhausted. -/
@[expose] public def foldPagesM {m : Type → Type _} [Monad m] {α β ε : Type}
    (fetch : Nat → m (Except ε α))
    (step : β → α → Except ε (β × Option Nat)) :
    Nat → Nat → β → m (Except ε β)
  | 0, _, acc => pure (.ok acc)
  | fuel + 1, cursor, acc => do
    match ← fetch cursor with
    | .error err => return .error err
    | .ok page =>
      match step acc page with
      | .error err => return .error err
      | .ok (nextAcc, none) => return .ok nextAcc
      | .ok (nextAcc, some nextCursor) => foldPagesM fetch step fuel nextCursor nextAcc

end Hydra.Evaluator.Remote
