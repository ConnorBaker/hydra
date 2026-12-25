module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
public import HydraEvaluationApi.ExecutionEvidence
public import HydraNixApi.Report

/-! One materialization checkpoint records a consecutive producer range.
Reading it back can confirm the range without identifying the writer or
certifying that every realization was registered. -/

public section

namespace Hydra.Controller.NamedEvaluationMaterialization.Checkpoint

open Hydra.Evaluator RemoteEvaluationWork

/-- Exact retained reservation comparison. Its key names the parent, while
the work inside the descriptor identifies the producer. -/
structure Grant where
  /-- Original request and numeric comparison operation. -/
  call : GrantCall
  /-- Assignment of that comparison. -/
  assignment : Nat
  /-- Evaluator journal selected for this grant. -/
  authority : String

/-- Exclusive position of the next report and the first observed marker.
The marker may arrive before all reports have been materialized. -/
structure Position where
  /-- Number of consecutive retained reports. -/
  next : Nat
  /-- Optional producer seal. -/
  terminal : Option (Journal.Terminal IetsJournal.TerminalOutcome)
  deriving DecidableEq

/-- A page returned by the ordinary attributed report reader. -/
abbrev Page := Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome

/-- Producer coordinates and raw evidence for one checkpoint attempt. -/
structure Range where
  /-- Exact predecessor used by this visit. -/
  before : Position
  /-- Confirmed report page belonging to the selected producer. -/
  page : Page

/-- Ordinal and original line, retaining duplicate names separately. -/
abbrev Rows := List (Nat × ByteArray)

/-- Compare the original encoded reports independently of their parsed values. -/
def Range.rows (r : Range) : Rows :=
  r.page.reports.toList.map fun row => (row.ordinal, row.report.2.toUTF8)

/-- Frontier if this page advances its predecessor. -/
def Range.after (r : Range) : Position :=
  ⟨r.before.next + r.page.reports.size, r.page.terminal⟩

/-- The observed count must cover every retained ordinal. -/
def Position.valid (p : Position) : Bool :=
  p.terminal.all fun m => decide (p.next ≤ m.reportCount)

/-- True once the retained frontier reaches the sealed producer count. -/
@[expose] public def Position.exhausted (p : Position) : Bool :=
  p.terminal.any fun m => p.next == m.reportCount

/-- Validate the charged descriptor without reinterpreting its parent key
as a producer attempt. Only an original successful comparison is eligible. -/
def Grant.work (g : Grant) : Except String Descriptor := do
  let work ← NamedCapacity.interpret g.call.request.descriptor
  unless work.reportKind = .ordinary do throw "expected ordinary Iets reports"
  unless g.call.request.expected.isNone && g.assignment == 0 && work.authority == g.authority do
    throw "expected the original named evaluator grant"
  return work

private theorem Grant.checked {g : Grant} {w : Descriptor} (ok : g.work = .ok w) :
    w.reportKind = .ordinary ∧ NamedCapacity.interpret g.call.request.descriptor = .ok w ∧
    g.call.request.expected = none ∧ g.assignment = 0 ∧ w.authority = g.authority := by
  unfold work at ok
  cases parsed : NamedCapacity.interpret g.call.request.descriptor with
  | error => rw [parsed] at ok; cases ok
  | ok work =>
    rw [parsed] at ok
    simp only [Bind.bind, Except.bind] at ok
    split at ok <;> try cases ok
    split at ok <;> cases ok
    simp_all

/-- The selected work carries the original comparison and journal label.
The authority must independently establish the grant in its own ledger. -/
theorem Grant.original {g : Grant} {w : Descriptor} (ok : g.work = .ok w) :
    NamedCapacity.interpret g.call.request.descriptor = .ok w ∧ g.call.request.expected = none ∧
    g.assignment = 0 ∧ w.authority = g.authority :=
  (Grant.checked ok).2

/-- The original profile bytes inside the charged grant select ordinary reports. -/
theorem Grant.ordinary {g : Grant} {w : Descriptor} (ok : g.work = .ok w) :
    Descriptor.classifyReports w.profileBinding = .ok .ordinary := by
  obtain ⟨kind, accepted, _⟩ := Grant.checked ok
  rw [NamedCapacity.interpreted_reports accepted, kind]

/-- A visit may add a marker alone, but cannot replace a marker, skip a
report or change its attribution. The provider checks the report codec. -/
def Range.valid (r : Range) (work : Descriptor) : Bool :=
  decide (r.page.attempt = work.attempt ∧ r.page.source = work.source ∧
    r.page.start = r.before.next ∧
    r.page.reports.toList.map (·.ordinal) = List.range' r.before.next r.page.reports.size ∧
    (r.before.terminal = none ∨ r.before.terminal = r.page.terminal) ∧
    (0 < r.page.reports.size ∨ (r.before.terminal = none ∧
      r.page.terminal.map (·.reportCount) = some r.before.next))) &&
  r.after.valid

/-- An empty batch can add a previously unseen seal at the current
frontier. A terminal count ahead of that cursor requires a report. -/
theorem Range.markerOnly {r : Range} {w : Descriptor}
    (valid : r.valid w) (empty : r.page.reports.size = 0) :
    r.before.terminal = none ∧ r.page.terminal.map (·.reportCount) = some r.before.next := by
  simp only [Range.valid, Bool.and_eq_true, decide_eq_true_eq, empty] at valid
  simpa using valid.1.2.2.2.2.2

/-- A later suffix and a later first marker are allowed. Equality of
positions alone never establishes agreement on the attempted range. -/
def Range.matchesAt (r : Range) (p : Position) (found : Rows) : Bool :=
  p.valid && decide (found = r.rows ∧ r.after.next ≤ p.next ∧
    (r.page.terminal = none ∨ r.page.terminal = p.terminal))

/-- Exact evidence, the producer coordinates and a compatible frontier
follow from a positive comparison of this batch and snapshot. -/
theorem Range.retained {r : Range} {work : Descriptor} {p : Position} {found : Rows}
    (valid : r.valid work) (observed : r.matchesAt p found) :
    r.page.attempt = work.attempt ∧ r.page.source = work.source ∧
    r.page.start = r.before.next ∧ found = r.rows ∧
    found.map Prod.fst = List.range' r.before.next r.page.reports.size ∧
    r.after.next ≤ p.next ∧ (r.before.terminal = none ∨ r.before.terminal = p.terminal) ∧
    (r.page.terminal = none ∨ r.page.terminal = p.terminal) := by
  simp only [Range.valid, Range.matchesAt, Bool.and_eq_true, decide_eq_true_eq] at valid observed
  obtain ⟨⟨attempt, source, start, consecutive, prior, _⟩, _⟩ := valid
  obtain ⟨_, rfl, later, terminal⟩ := observed
  refine ⟨attempt, source, start, rfl, by simpa [Range.rows, Function.comp_def] using consecutive,
    later, ?_, terminal⟩
  rcases prior with none | same
  · exact .inl none
  · rwa [same]

end Hydra.Controller.NamedEvaluationMaterialization.Checkpoint
