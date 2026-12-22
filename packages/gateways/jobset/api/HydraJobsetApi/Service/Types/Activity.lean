module

public import HydraJobsetApi.Service.Types.Core
import HydraFoundation.Distinct

/-! History pagination, per-job observations, run details, declared inputs, and logs. -/

namespace Hydra.Jobset

/-- Maximum page width accepted by the jobset history interface. -/
public def maxHistoryPageSize : Nat := 256

/-- Continue after an invocation, retaining the inclusive end of this traversal. -/
public structure HistoryCursor where
  /-- The last invocation number on the preceding page. -/
  after : Nat
  /-- The inclusive upper bound fixed by the first page. -/
  through : RunHandle
  deriving BEq, ReflBEq, LawfulBEq, Repr, DecidableEq

/-- A slice in increasing invocation order. An empty first page has no
upper bound. A nonempty page ends at the bound or provides a continuation. -/
public structure HistoryPage where
  /-- The project whose history was requested. -/
  project : String
  /-- The jobset within that project. -/
  name : String
  /-- The retained handles on this page in increasing invocation order. -/
  runs : Array RunHandle
  /-- The exclusive lower bound, zero on the first page. -/
  after : Nat
  /-- The inclusive upper bound, absent for an empty first page. -/
  through : Option RunHandle
  /-- The continuation to request the next page, if one remains. -/
  next : Option HistoryCursor
  deriving Repr

/-- Check what the transport can verify from a single page. Completeness
and agreement with earlier observations require the provider's history. -/
public def HistoryPage.valid (page : HistoryPage) (cursor : Option HistoryCursor)
    (limit : Nat) : Bool := Id.run do
  unless 0 < limit && limit ≤ maxHistoryPageSize && page.runs.size ≤ limit do return false
  match cursor with
  | none => unless page.after == 0 do return false
  | some c =>
    unless 0 < c.after && page.after == c.after && page.through == some c.through do return false
  let some bound := page.through
    | return page.runs.isEmpty && page.next.isNone
  if bound.epoch.any (·.trimAscii.isEmpty) then return false
  let mut previous := page.after
  for row in page.runs do
    unless previous < row.id && row.id ≤ bound.id && !row.epoch.any (·.trimAscii.isEmpty) do return false
    previous := row.id
  let some last := page.runs.back? | return false
  if last.id == bound.id then return last == bound && page.next.isNone
  return page.runs.size == limit && page.next == some ⟨last.id, bound⟩

/-- Unknown scope, invalidated continuation or a successful history page. -/
public inductive HistoryResult where
  /-- The requested project and jobset are outside this scope. -/
  | unknown
  /-- The service can no longer honor the supplied continuation. -/
  | expired
  /-- The service returned a page of retained invocation handles. -/
  | page (history : HistoryPage)
  deriving Repr

/-- Exact attribute segments. A dotted segment remains one component. -/
public def validJob (job : List String) : Bool :=
  !job.isEmpty && !job.any String.isEmpty

/-- A single output accepted by the jobset selection interface. -/
public def validOutput (output : String) : Bool :=
  !output.trimAscii.isEmpty && !output.contains ',' && !output.contains '^' &&
    !output.contains '#' && output != "*"

/-- A build observed for this name. An output can be selected before
there is such an observation. -/
public structure JobBuild where
  /-- Selected output for this build. -/
  output : String
  /-- Observed status of the admitted build. -/
  status : Status
  /-- The service's observation interval for this dispatch. -/
  timing : Option Timing := none
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- The aggregate run and evaluation outcomes and just this job's builds. -/
public structure JobObservation where
  /-- Aggregate status of the enclosing run, including other jobs. -/
  status : Status
  /-- Status of the complete evaluation. -/
  evaluation : Status
  /-- Admitted builds observed at this name, possibly none. -/
  builds : Array JobBuild
  /-- The service's observation interval for the whole invocation. -/
  timing : Option Timing := none
  /-- The evaluation interval, which can overlap admitted builds. -/
  evaluationTiming : Option Timing := none
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- One registration, its original selections for the job and any available
observation. No selections and no observation are independent. -/
public structure JobRun where
  /-- Invocation and its link identity when available. -/
  handle : RunHandle
  /-- Output names selected at registration for this job. -/
  outputs : Array String
  /-- Build and run evidence when the page reader has it. -/
  observation : Option JobObservation
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- A page includes every invocation, even when the job was not selected. -/
public structure JobPage where
  /-- Requested attribute path as exact segments. -/
  job : List String
  /-- Outputs selected by the current configuration. -/
  configured : Array String
  /-- The retained page that supplied these invocations. -/
  history : HistoryPage
  /-- One observation per handle in the same order. -/
  rows : Array JobRun
  deriving Repr

/-- Absence concerns the jobset. Empty selections on this page cannot
establish that a job has never existed. -/
public inductive JobResult where
  /-- The jobset is outside this scope. -/
  | unknown
  /-- The continuation cannot be recovered. -/
  | expired
  /-- An observed page, including an empty initial page. -/
  | page (value : JobPage)
  deriving Repr

/-- Preserve the original selection order for one exact attribute path. -/
public def outputsFor (selections : Array Selection) (job : List String) : Array String :=
  (selections.filter (·.name == job)).map (·.output)

/-- Preserve each observed status without inferring a build from a selection. -/
public def Run.observeJob (run : Run) (job : List String) : JobObservation :=
  ⟨run.status, run.evaluation.status,
    ((run.builds.filter (·.selection.name == job)).map fun b => ⟨b.selection.output, b.status, b.timing⟩),
    run.timing, run.evaluationTiming⟩

private def distinct (outputs : Array String) : Bool :=
  outputs.allDistinct

/-- The rows must correspond in order to the complete page of handles.
Checking membership binds each displayed build to a selected output.
Attribution to committed registrations still depends on the provider. -/
public def JobPage.valid (page : JobPage) (cursor : Option HistoryCursor) (limit : Nat) : Bool :=
  validJob page.job && page.history.valid cursor limit &&
  page.rows.map (·.handle) == page.history.runs &&
  page.configured.all validOutput && distinct page.configured &&
  page.rows.all fun row =>
    row.outputs.all validOutput && distinct row.outputs &&
    row.observation.all fun observed =>
      let built := observed.builds.map (·.output)
      distinct built && built.all row.outputs.contains

/-- A configured or retained list contributes exactly the outputs selected
at this path. Segment boundaries matter even when the dotted text agrees. -/
public theorem outputsFor_mem_iff {selections : Array Selection} {job : List String} {out : String} :
    out ∈ outputsFor selections job ↔ ∃ s ∈ selections, s.name = job ∧ s.output = out := by
  simp [outputsFor, Array.mem_filter, Array.mem_map, and_assoc]

/-- Each projected status and timing pair comes from an observed build of this job and
output. A selection alone contributes no build, even an unconfirmed one. -/
public theorem Run.observeJob_mem_iff {run : Run} {job : List String} {b : JobBuild} :
    b ∈ (run.observeJob job).builds ↔
      ∃ actual ∈ run.builds, actual.selection.name = job ∧
        actual.selection.output = b.output ∧ actual.status = b.status ∧ actual.timing = b.timing := by
  cases b
  simp [Run.observeJob, Array.mem_map, Array.mem_filter, and_assoc]

/-- At each page position the handle matches the original page and any
displayed build belongs to the row's own output list. -/
public theorem JobPage.valid_row {page : JobPage} {cursor : Option HistoryCursor} {limit i : Nat}
    {row : JobRun} (valid : page.valid cursor limit) (atRow : page.rows[i]? = some row) :
    page.history.runs[i]? = some row.handle ∧
      ∀ ob, row.observation = some ob → ∀ b ∈ ob.builds, b.output ∈ row.outputs := by
  simp only [JobPage.valid, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at valid
  obtain ⟨⟨⟨⟨_, handles⟩, _⟩, _⟩, rows⟩ := valid
  constructor
  · rw [← handles, Array.getElem?_map, atRow]; rfl
  · intro ob seen b built
    have checked := (rows row (Array.mem_of_getElem? atRow)).2
    simp only [seen, Option.all_some, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at checked
    exact Array.mem_of_contains_eq_true (checked.2 _ (Array.mem_map_of_mem built))

/-- Retained invocation keys for one jobset. -/
public structure History where
  /-- The project whose history was requested. -/
  project : String
  /-- The jobset within that project. -/
  name : String
  /-- The retained invocation handles in this jobset history. -/
  runs : Array RunHandle

/-- One retained invocation and its original selection, independent of the
current configuration or a later invocation in the same history. -/
public structure RunDetail where
  /-- The project that contains the retained invocation. -/
  project : String
  /-- The jobset within that project. -/
  name : String
  /-- The history scope for this invocation number. -/
  epoch : String
  /-- The report names and outputs selected for this invocation. -/
  selections : Array Selection
  /-- The observed invocation, including its original source. -/
  run : Run
  /-- The explicit parent in this run's durable restart request, in the same jobset. -/
  parent : Option RunHandle := none

/-- An earlier invocation and a distinct public epoch are both required.
The provider is responsible for the retained relationship. -/
@[expose] public def RunDetail.validParent (detail : RunDetail) : Bool :=
  detail.parent.all fun parent =>
    0 < parent.id && parent.id < detail.run.id &&
      parent.epoch.any fun epoch => !epoch.trimAscii.isEmpty && epoch != detail.epoch

/-- A missing selection differs from a retained build without evidence.
An observed declaration can contain no edges. -/
public inductive InputResult where
  /-- No matching retained build. -/
  | missing
  /-- A unique build exists but no supported declaration was retained. -/
  | unavailable
  /-- Direct build-time inputs for the selected observation. -/
  | observed (inputs : DeclaredInputs)

/-- Resolve exactly one configured and reported selection. Recheck the
retained citation against this run, derivation and selected result. -/
public def RunDetail.inputs (detail : RunDetail) (key : InputKey) : InputResult :=
  if detail.project = key.project ∧ detail.name = key.name ∧ detail.epoch = key.epoch ∧
      ¬key.epoch.trimAscii.isEmpty ∧ detail.run.id = key.id ∧
      detail.selections.toList.filter (· == key.selection) = [key.selection] then
    match detail.run.builds.toList.filter (·.selection == key.selection) with
    | [build] =>
      match build.declaredInputs with
      | none => .unavailable
      | some inputs =>
        if inputs.key = key ∧ inputs.derivationPath = build.derivationPath ∧
            (build.status == .succeeded) ∧ build.outputPath = some inputs.outputPath then
          .observed inputs
        else .unavailable
    | _ => .missing
  else .missing

/-- A zero-based activity position and the subject the caller observed there. -/
public structure LogStep where
  /-- Position in the trace in start order. -/
  ordinal : Nat
  /-- Expected derivation subject at this position. -/
  subject : String
  deriving DecidableEq, Repr

/-- Address a build or a build activity within a retained invocation. -/
public structure LogKey where
  /-- Configured project. -/
  project : String
  /-- Jobset within the project. -/
  name : String
  /-- History containing the invocation. -/
  epoch : String
  /-- Invocation number within that history. -/
  id : Nat
  /-- Original segmented name and exact output. -/
  selection : Selection
  /-- Omit to request the admitted build itself. -/
  step : Option LogStep := none
  deriving DecidableEq, Repr

/-- Log content for a resolved derivation. The enclosing observation supplies
the scope. A build verdict requires independent evidence. -/
public structure BuildLog where
  /-- The requested build or activity. -/
  key : LogKey
  /-- The derivation resolved from retained evidence. -/
  derivationPath : String
  /-- Observed log text, possibly empty. -/
  text : String
  /-- Whether the provider omitted text. -/
  truncated : Bool
  /-- Provenance label supplied by the service. -/
  source : String
  deriving Repr

/-- An opaque physical attempt and its log stream in one provider namespace.
Neither the step ordinal nor the derivation path identifies this stream. -/
public structure LogAttempt where
  /-- Provider namespace for the attempt and stream identifiers. -/
  authority : String
  /-- Physical execution within that namespace. -/
  attempt : String
  /-- Log stream retained for this execution. -/
  stream : String
  deriving DecidableEq, Repr

/-- Evidence retained independently of the returned log bytes. -/
public structure LogBinding where
  /-- The invocation, selected output and optional activity. -/
  key : LogKey
  /-- Derivation resolved for this occurrence. -/
  derivationPath : String
  /-- The independently registered stream for this occurrence. -/
  identity : LogAttempt
  deriving DecidableEq, Repr

/-- An exact read with no retained evidence remains unresolved. -/
public inductive LogRequest where
  /-- Read the current log for the resolved derivation. -/
  | derivation
  /-- Require an exact stream even if its binding is unavailable. -/
  | attempt (retained : Option LogBinding)

/-- Which work the log text describes. Neither scope asserts a build result. -/
public inductive LogScope where
  /-- This text may describe another execution of the derivation. -/
  | derivation
  /-- The provider attributes the text to this execution and stream. -/
  | attempt (identity : LogAttempt)
  deriving DecidableEq, Repr

/-- Preserve the existing log payload while exposing its attribution. -/
public structure LogObservation where
  /-- The original log response and lookup key. -/
  log : BuildLog
  /-- How narrowly the provider attributes the returned text. -/
  logScope : LogScope
  deriving Repr

/-- Resolve the path from the retained observation. The supplied subject
is only a check against stale or misaddressed step links. -/
public def LogKey.resolve (key : LogKey) (detail : RunDetail) : Option String := do
  guard (!detail.epoch.trimAscii.isEmpty && detail.project == key.project &&
    detail.name == key.name && detail.epoch == key.epoch && detail.run.id == key.id)
  guard (detail.selections.toList.filter (· == key.selection) = [key.selection])
  let [build] := detail.run.builds.toList.filter (·.selection == key.selection) | none
  match key.step with
  | none =>
    guard (!build.derivationPath.isEmpty)
    return build.derivationPath
  | some step =>
    let trace ← build.activities
    let activity ← trace[step.ordinal]?
    guard (activity.kind == .build && !activity.subject.isEmpty && activity.subject == step.subject)
    return activity.subject

end Hydra.Jobset
