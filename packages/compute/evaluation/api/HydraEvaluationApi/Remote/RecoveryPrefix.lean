module

public import HydraEvaluationApi.Remote
import Init.Data.Array.Lemmas
import Init.Omega

/-! A replacement producer starts at ordinal zero. Compare its observations
with the whole retained prefix before accepting a continuation. The old
reports retain their original attribution. -/

namespace Hydra.Evaluator.Remote.RecoveryPrefix

open Hydra.Evaluator.Journal

/-- Why the replacement did not supply the required prefix. -/
public inductive Error where
  | read (cause : Remote.Error)
  | emptyPrefix
  | crossed (ordinal : Nat)
  | sealedBefore (expected observed : Nat)
  deriving Repr, DecidableEq

/-- The original ordinal and complete encoded report participate in equality. -/
@[expose] public def rows (identify : Report → ByteArray) (reports : Array (ReportAt Report)) :
    Array (Nat × ByteArray) :=
  reports.map fun entry => (entry.ordinal, identify entry.report)

/-- Assembled observations of the successor with the whole required prefix
checked in order. The marker, if observed, belongs to the successor. -/
public structure Confirmed {Source Report Outcome : Type} (attempt : Attempt) (source : Source)
    (identify : Report → ByteArray) (expected : Array (ReportAt Report)) where
  private mk ::
  /-- Successor reports assembled from its validated replies. -/
  page : Page Source Report Outcome
  /-- The assembled page names the replacement attempt. -/
  attempt_eq : page.attempt = attempt
  /-- Its source is the replacement's expected binding. -/
  source_eq : page.source = source
  /-- Comparison has covered the sequence from ordinal zero. -/
  start_eq : page.start = 0
  /-- Every position agrees in both ordinal and encoded report. -/
  rows_eq : rows identify page.reports = rows identify expected
  /-- A retained marker covers all compared positions. -/
  covered : page.terminal.all (fun marker => decide (expected.size ≤ marker.reportCount))

/-- An indexed response agrees at each actual position, including the raw
bytes and the stored ordinal. -/
public theorem Confirmed.report {identify : Report → ByteArray}
    {attempt : Attempt} {source : Source} {expected : Array (ReportAt Report)}
    (checked : Confirmed (Outcome := Outcome) attempt source identify expected) (i : Nat) :
    (checked.page.reports[i]?).map (fun entry => (entry.ordinal, identify entry.report)) =
      (expected[i]?).map (fun entry => (entry.ordinal, identify entry.report)) := by
  simpa only [rows, Array.getElem?_map] using congrArg (fun observed => observed[i]?) checked.rows_eq

/-- An observed seal still has room for every required report. -/
public theorem Confirmed.terminalCount {identify : Report → ByteArray}
    {attempt : Attempt} {source : Source} {expected : Array (ReportAt Report)}
    (checked : Confirmed attempt source identify expected) {marker : Terminal Outcome}
    (sealed : checked.page.terminal = some marker) : expected.size ≤ marker.reportCount := by
  simpa [sealed] using checked.covered

private def compareFrom [DecidableEq Source] [DecidableEq Outcome] (identify : Report → ByteArray)
    (reader : Reader Source Report Outcome) (attempt : Attempt) (source : Source)
    (expected : Array (ReportAt Report)) (limit : Nat) (observed : Array (ReportAt Report))
    (prior : Option (Terminal Outcome))
    (covered : prior.all (fun marker => decide (expected.size ≤ marker.reportCount))) :
    IO (Except Error (Option (Confirmed (Outcome := Outcome) attempt source identify expected))) :=
  ExceptT.run do
  if _more : observed.size < expected.size then
    let page ← ExceptT.mk ((pollFresh reader attempt source observed.size prior
      (min limit (expected.size - observed.size))).map (·.mapError Error.read))
    if nextCovered : page.terminal.all (fun marker => decide (expected.size ≤ marker.reportCount)) then
      if let some wrong := page.reports.find? (fun entry =>
          (expected[entry.ordinal]?).map (fun old => (old.ordinal, identify old.report)) !=
            some (entry.ordinal, identify entry.report)) then
        throw (.crossed wrong.ordinal)
      if _progress : 0 < page.reports.size then
        ExceptT.mk (compareFrom identify reader attempt source expected limit
          (observed ++ page.reports) page.terminal nextCovered)
      else return none
    else throw (.sealedBefore expected.size ((page.terminal.map (·.reportCount)).getD 0))
  else
    let page : Page Source Report Outcome := ⟨attempt, source, 0, observed, prior⟩
    if matched : rows identify observed = rows identify expected then
      return some ⟨page, rfl, rfl, rfl, matched, covered⟩
    else throw (.crossed observed.size)
termination_by expected.size - observed.size
decreasing_by simp only [Array.size_append]; omega

/-- Compare a nonempty retained prefix against a new journal, beginning at
zero. Each read is limited to the still required count. A short reply can
advance, and an empty open reply defers without accepting a continuation.
Protocol errors and premature seals remain distinct. I/O errors propagate. -/
public def compare [DecidableEq Source] [DecidableEq Outcome] (identify : Report → ByteArray)
    (reader : Reader Source Report Outcome) (attempt : Attempt) (source : Source)
    (expected : Array (ReportAt Report)) (limit : Nat) :
    IO (Except Error (Option (Confirmed (Outcome := Outcome) attempt source identify expected))) :=
  ExceptT.run do
  if expected.isEmpty then throw .emptyPrefix
  ExceptT.mk (compareFrom identify reader attempt source expected limit #[] none rfl)

/-- A grouped transfer may be bound before any retained reports exist.
For zero rows still demand a valid page from the replacement, without
consuming its first report. Never use vacuous equality as evidence of Begin. -/
public def compareBound [DecidableEq Source] [DecidableEq Outcome] (identify : Report → ByteArray)
    (reader : Reader Source Report Outcome) (attempt : Attempt) (source : Source)
    (expected : Array (ReportAt Report)) (limit : Nat) :
    IO (Except Error (Option (Confirmed (Outcome := Outcome) attempt source identify expected))) := do
  if h : expected.size = 0 then
    let observed ← pollFresh reader attempt source 0 none 1
    return do
      let page ← observed.mapError Error.read
      return some ⟨⟨attempt, source, 0, #[], page.terminal⟩, rfl, rfl, rfl,
        by simp [Array.size_eq_zero_iff.mp h], by simp [h]⟩
  else compare identify reader attempt source expected limit

end Hydra.Evaluator.Remote.RecoveryPrefix
