module

public import HydraRegistryLaws.StandingEvaluation.Release
public import HydraIngestion.Remote
public import HydraEvaluationLaws.Remote.Replay
import all HydraRegistryLaws.StandingEvaluation.Release

/-! Recover direct release citations from a completed evaluator cursor.
The retained order and the independent inventory have different roles. -/

namespace Hydra.Controller.StandingEvaluation.Release

open Hydra.Release.Validator Hydra.Evaluator

/-- Expected inputs fixed independently of the journal. The provider binds
the producer to its journal cut and the source to its encoded binding. -/
public structure Preview (S J : Type) where
  /-- Authority and epoch of the retained journal. -/
  cut : String × Nat
  /-- Producer, invocation and retry expected at this journal. -/
  attempt : Attempt
  /-- Expected occurrence, effective inputs and provenance. -/
  source : Source
  /-- Exact source value expected from the cursor. -/
  binding : S
  /-- One complete successful job per selected segmented name, in any order. -/
  jobs : List (Path × J)

variable {S J R O : Type} (m : Manifest) (p : Preview S J)
    (inspect : R → Path × Option J) (direct : J → String → Option (String × String))

/-- Keep an empty position for a diagnostic, an unselected name or an
output lacking a direct derivation and artifact. -/
public def citation (row : R) : Option (Path × String × String × String) := do
  let (name, some job) := inspect row | none
  let output ← m.selection.lookup name
  let (drv, artifact) ← direct job output
  return (name, drv, output, artifact)

/-- Check all selected occurrences, including diagnostics. Filtering is only
for the independent inventory comparison. It never assigns ordinals. -/
public def inventory (rows : List R) : List (Path × Option J) :=
  (rows.map inspect).filter fun pair => (names m).contains pair.1

variable [DecidableEq S] [DecidableEq J] [DecidableEq O]
    (success : O) (cursor : Remote.Cursor S R O)

/-- Extract one completed attempt. A failed check supplies no projection.
The caller supplies the interpretation of success and direct outputs. -/
public def project : Option Seal :=
  if cursor.outcome = some success ∧
      (cursor.attempt.invocation.toNat, cursor.attempt.number.toNat) = p.attempt.2 ∧
      ((m.candidates.lookup p.attempt).map Prod.fst) = some p.source ∧
      matchesInventory p.binding cursor.source (names m)
        (p.jobs.map fun (n, j) => (n, some j)) (inventory m inspect cursor.received.toList) then
    some ⟨p.cut, p.attempt, p.source, cursor.received.size,
      cursor.received.toList.map (citation m inspect direct)⟩
  else none

/-- A projected seal matches the manifest and independent preview, retaining
every position of the successful cursor, including unselected reports. -/
public theorem project_checked {s : Seal}
    (ok : project m p inspect direct success cursor = some s) :
    cursor.outcome = some success ∧
    (cursor.attempt.invocation.toNat, cursor.attempt.number.toNat) = p.attempt.2 ∧
    (m.candidates.lookup p.attempt).map Prod.fst = some p.source ∧
    cursor.source = p.binding ∧ (names m).Nodup ∧
    (p.jobs.map Prod.fst).Nodup ∧ (∀ n, n ∈ names m ↔ n ∈ p.jobs.map Prod.fst) ∧
    ((inventory m inspect cursor.received.toList).map Prod.fst).Nodup ∧
    (∀ n j, (n, j) ∈ inventory m inspect cursor.received.toList ↔
      (n, j) ∈ p.jobs.map fun (name, job) => (name, some job)) ∧
    s.cut = p.cut ∧ s.attempt = p.attempt ∧ s.source = p.source ∧
    s.count = cursor.received.size ∧ s.reports = cursor.received.toList.map (citation m inspect direct) := by
  unfold project at ok
  split at ok
  · rename_i checks
    obtain ⟨done, attempt, source, compared⟩ := checks
    obtain ⟨binding, distinct, preview, unique, covers, jobs⟩ := (matchesInventory_iff ..).mp compared
    cases ok
    refine ⟨done, attempt, source, binding, distinct, ?_, ?_, unique, jobs, rfl, rfl, rfl, rfl, rfl⟩
    · simpa [Function.comp_def] using preview
    · simpa [Function.comp_def] using covers
  · cases ok

/-- Each report returned by polling occupies its original ordinal in the
projection. The successful terminal declares the entire retained length,
even when reads resume from an earlier prefix. -/
public theorem project_positions [DecidableEq R] {s : Seal} {start u rows v}
    (calls : Remote.Poll.Calls start u rows cursor v)
    (ok : project m p inspect direct success cursor = some s) :
    cursor.terminal = some ⟨s.count, success⟩ ∧ s.count = s.reports.length ∧
    ∀ row ∈ rows, s.reports[row.ordinal]? = some (citation m inspect direct row.report) := by
  obtain ⟨done, _, _, _, _, _, _, _, _, _, _, _, count, reports⟩ :=
    project_checked m p inspect direct success cursor ok
  obtain ⟨marker, _, indexed⟩ := (calls.complete_iff done cursor.received.toList).mp rfl
  rw [count, reports]
  refine ⟨?_, ?_, ?_⟩
  · simpa using marker
  · simp
  · intro row mem
    rw [List.getElem?_map, indexed row mem]
    rfl

/-- The existing family check now asks about each original cursor position.
It neither searches for a matching job elsewhere nor follows scan order. -/
public theorem project_citations_iff {s : Seal}
    (ok : project m p inspect direct success cursor = some s)
    (o : Observations) (read : Read) (fixed : read p.attempt = some s)
    (receipts : List (Path × Receipt)) :
    citations o p.cut read p.attempt receipts = some true ↔
      p.source = (o.scan p.attempt).source ∧
      ∀ row ∈ receipts, ∃ report,
        cursor.received.toList[row.2.job.ordinal]? = some report ∧
        citation m inspect direct report =
          some (row.1, row.2.job.derivation, row.2.job.output, row.2.artifact) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, cut, attempt, source, count, reports⟩ :=
    project_checked m p inspect direct success cursor ok
  rw [citations_iff]
  simp [Cited, fixed, cut, attempt, source, count, reports, List.getElem?_map, Option.map_eq_some_iff]

end Hydra.Controller.StandingEvaluation.Release
