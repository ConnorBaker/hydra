module

public import Init.System.IO
public import HydraNixActivityApi.Activity.Types
import HydraFoundation.Distinct

/-! The caller-facing observations and operations of a configured jobset service. -/

namespace Hydra.Jobset

/-- A selected output, with the attribute path's segments preserved. -/
public structure Selection where
  /-- The reported attribute path. -/
  name : List String
  /-- The selected output name. -/
  output : String
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Reported progress of evaluation, a build, or the aggregate invocation. -/
public inductive Status where
  /-- The service has retained work and has yet to observe a terminal result. -/
  | pending
  /-- The operation remains open. -/
  | running
  /-- The operation reported success. -/
  | succeeded
  /-- The operation reported failure. -/
  | failed
  /-- Local observation ended without establishing the realization outcome. -/
  | unconfirmed
  /-- The completion authority explicitly cancelled this work. -/
  | cancelled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Evaluation status observed independently of realization. -/
public structure EvaluationStatus where
  /-- Status of the evaluator for this invocation. -/
  status : Status
  /-- Optional diagnostic from observing evaluation. -/
  message : Option String := none

/-- Current verification of a previously completed publication at the named
destination. `retained` describes this observation. -/
public structure Publication where
  /-- The destination named by the publication policy. -/
  destination : String
  /-- Whether the latest check confirmed retention there. -/
  retained : Bool
  /-- An optional diagnostic from the retention check. -/
  message : Option String := none

/-- Times observed by the service in one operation. Wall readings use
milliseconds since the Unix epoch and can move backwards. Elapsed time
comes from an independent clock and is available only for a closed sample. -/
public inductive Timing where
  /-- Only a starting observation is available. -/
  | started (startedAtMs : Int)
  /-- Both wall readings, with a duration when the local clock permits it. -/
  | finished (startedAtMs finishedAtMs : Int) (elapsedMs : Option Nat)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Exact retained build selection within one process history. -/
public structure InputKey where
  /-- Owning project. -/
  project : String
  /-- Jobset name within the project. -/
  name : String
  /-- Service lifetime of the retained run. -/
  epoch : String
  /-- Invocation within the epoch. -/
  id : Nat
  /-- Segmented job name and literal output name. -/
  selection : Selection
  deriving DecidableEq

/-- A direct derivation input and its required output names. -/
public structure InputDerivation where
  /-- Store path of this input derivation. -/
  path : String
  /-- Names required from the input. -/
  outputs : Array String

/-- Declared direct build inputs, independent of runtime references. -/
public structure DeclaredInputs where
  /-- Exact run and selection that retained this observation. -/
  key : InputKey
  /-- Derivation whose document supplied these inputs. -/
  derivationPath : String
  /-- The checked realization of this output. -/
  outputPath : String
  /-- Direct source paths in the derivation document. -/
  sources : Array String
  /-- Direct input derivations in that same document. -/
  derivations : Array InputDerivation

/-- Work admitted for one selected output, with its observed result. -/
public structure Build where
  /-- The admitted report name and selected output. -/
  selection : Selection
  /-- Status of this realization. -/
  status : Status
  /-- The derivation cited by the accepted report. -/
  derivationPath : String
  /-- The path supplied by a successful realization observation. -/
  outputPath : Option String := none
  /-- Optional diagnostic from observing realization. -/
  message : Option String := none
  /-- A reported worker label, when supplied. -/
  worker : Option String := none
  /-- The current publication observation when the service requires retention. -/
  publication : Option Publication := none
  /-- A literal path in the admitted report, without a current store observation. -/
  reportedPath : Option String := none
  /-- Observations from this realization in start order. Absence means no
  activity trace is available. An empty trace records zero observed starts. -/
  activities : Option (Array Hydra.Store.Realization.Activity) := none
  /-- The service's observation interval for this dispatch. -/
  timing : Option Timing := none
  /-- Optional retained evidence available only through the input query. -/
  declaredInputs : Option DeclaredInputs := none

/-- Combine a scheduled decision with its selected Nix report. A literal
beginning with a slash is shown verbatim without a store lookup. A floating
output remains unresolved. The report alone supplies neither realization
evidence nor a current publication observation. -/
public def Build.scheduled (selection : Selection) (status : Status) (derivationPath : String)
    (outputs : Array (String × Option String)) (message : Option String) : Build :=
  let reportedPath := match status, (outputs.filter (·.1 == selection.output)).toList.map Prod.snd with
    | .succeeded, [some path] => if path.front = '/' then some path else none
    | _, _ => none
  { selection, status, derivationPath, message, reportedPath }

/-- Show a literal beginning with a slash only on success with one matching
entry. Its provenance stays separate from the observed result and publication fields. -/
public theorem Build.scheduled_path (selection status drv outputs message) (path : String) :
    let build := scheduled selection status drv outputs message
    (build.reportedPath = some path ↔ status = .succeeded ∧
      (outputs.filter (·.1 == selection.output)).toList.map Prod.snd = [some path] ∧
      path.front = '/') ∧
    build.outputPath = none ∧ build.publication = none := by
  simp only [scheduled, and_true]
  generalize (outputs.filter (·.1 == selection.output)).toList.map Prod.snd = paths
  cases status <;> simp
  split <;> simp_all
  constructor
  · rintro ⟨valid, rfl⟩
    exact ⟨rfl, valid⟩
  · rintro ⟨rfl, valid⟩
    exact ⟨valid, rfl⟩

/-- One invocation as observed in the service's scope. -/
public structure Run where
  /-- The service's identity for this invocation. -/
  id : Nat
  /-- The configured source attributed to this invocation. -/
  source : String
  /-- The aggregate invocation status. -/
  status : Status := .running
  /-- The separately observed evaluation status. -/
  evaluation : EvaluationStatus := ⟨.running, none⟩
  /-- The observed realizations admitted from reports so far. -/
  builds : Array Build := #[]
  /-- Optional diagnostic for the overall invocation. -/
  message : Option String := none
  /-- The service's observation interval for the whole invocation. -/
  timing : Option Timing := none
  /-- The evaluation interval, which can overlap admitted builds. -/
  evaluationTiming : Option Timing := none

/-- One admitted output. A status does not establish a live worker or a held slot. -/
public structure BuildSummary where
  /-- The admitted report name and output. -/
  selection : Selection
  /-- The observed status of this realization. -/
  status : Status
  /-- The worker label supplied by the observation, if any. -/
  worker : Option String

/-- Latest observed progress, without paths, diagnostics or activity traces.
An empty build list says nothing about unreported selections. -/
public structure RunSummary where
  /-- The aggregate invocation status. -/
  status : Status
  /-- The separately observed evaluation status. -/
  evaluation : Status
  /-- The admitted builds in their original order. -/
  builds : Array BuildSummary

/-- Preserve the statuses and admitted outputs from one run observation. -/
public def Run.summary (run : Run) : RunSummary :=
  ⟨run.status, run.evaluation.status, run.builds.map fun b => ⟨b.selection, b.status, b.worker⟩⟩

/-- The summary at an index has exactly the selection, status and worker
of the build at that index, independent of the aggregate verdict. -/
public theorem Run.summary_build_iff (run : Run) (i : Nat) (row : BuildSummary) :
    run.summary.builds[i]? = some row ↔
      ∃ b, run.builds[i]? = some b ∧ row = ⟨b.selection, b.status, b.worker⟩ := by
  simp only [summary, Array.getElem?_map, Option.map_eq_some_iff]
  simp [eq_comm]

/-- A registration alone supplies no evaluation or build progress. Older
registrations may also lack a stable link. -/
public inductive Latest where
  /-- The service observed a registration without progress data. -/
  | registered (id : Nat) (epoch : Option String)
  /-- The service observed progress for this invocation in the given history. -/
  | observed (id : Nat) (epoch : String) (activity : RunSummary)

/-- One row in a jobset scope. -/
public structure Summary where
  /-- The configured project name. -/
  project : String
  /-- The configured jobset name. -/
  name : String
  /-- Whether the configuration enables ordinary triggers. -/
  enabled : Bool
  /-- No run, a registration, or progress for a particular run. -/
  latest : Option Latest

/-- The latest invocation in this jobset, when one is known. -/
public def Summary.runId (row : Summary) : Option Nat :=
  row.latest.map fun | .registered id _ | .observed id .. => id

/-- The history containing the latest invocation, when linkable. -/
public def Summary.epoch (row : Summary) : Option String :=
  row.latest.bind fun | .registered _ epoch => epoch | .observed _ epoch _ => some epoch

/-- The absence of an observation must not be counted as an empty build list. -/
public def Summary.activity (row : Summary) : Option RunSummary :=
  row.latest.bind fun | .registered .. => none | .observed _ _ activity => some activity

/-- Activities observed for one admitted selection. A missing trace is
distinct from a trace that records no starts. -/
public structure BuildSteps where
  /-- The admitted report name and output. -/
  selection : Selection
  /-- The activity trace in start order, when available. -/
  activities : Option (Array Hydra.Store.Realization.Activity)

/-- A configured jobset with its latest registration or observed builds.
The overview does not imply that earlier runs have stopped. -/
public structure StepSummary where
  private mk ::
  /-- The configured project name. -/
  project : String
  /-- The configured jobset name. -/
  name : String
  /-- Whether the configuration enables ordinary triggers. -/
  enabled : Bool
  /-- The latest visible invocation number, if any. -/
  runId : Option Nat
  /-- The history scope for a link to this invocation, when available. -/
  epoch : Option String
  /-- The observed builds in run order. A registration alone leaves this unknown. -/
  builds : Option (Array BuildSteps)

/-- A registry lookup alone cannot establish even an empty build list. -/
public def Summary.registrationSteps (row : Summary) : StepSummary :=
  ⟨row.project, row.name, row.enabled, row.runId, row.epoch, none⟩

/-- Project the latest run and its own traces without inferring a step
outcome from the enclosing build, run verdict or end of a trace. -/
public def StepSummary.ofLatest (project name : String) (enabled : Bool) (epoch : String)
    (latest : Option Run) : StepSummary :=
  ⟨project, name, enabled, latest.map (·.id), latest.map fun _ => epoch,
    latest.map fun run => run.builds.map fun b => ⟨b.selection, b.activities⟩⟩

/-- Each displayed position keeps the original segmented selection and
its exact optional trace, including repeated subjects and unknown outcomes. -/
public theorem StepSummary.ofLatest_build_iff (project name enabled epoch latest) (i : Nat)
    (steps : BuildSteps) :
    ((ofLatest project name enabled epoch latest).builds.bind (·[i]?)) = some steps ↔
      ∃ run, latest = some run ∧ ∃ b, run.builds[i]? = some b ∧
        steps = ⟨b.selection, b.activities⟩ := by
  cases latest with
  | none => simp [ofLatest]
  | some run =>
    simp [ofLatest, Option.map_eq_some_iff]
    simp [eq_comm]

/-- The configuration and latest observation for one jobset. -/
public structure Detail where
  /-- The configured project name. -/
  project : String
  /-- The configured jobset name. -/
  name : String
  /-- Whether the configuration enables ordinary triggers. -/
  enabled : Bool
  /-- The configured source for this jobset. -/
  source : String
  /-- The requested report names and outputs. -/
  selections : Array Selection
  /-- The latest run visible at this observation. -/
  latest : Option Run
  /-- The history scope used for links to retained runs, if supported. -/
  epoch : Option String := none

/-- An invocation key within one project and jobset. -/
public structure RunHandle where
  /-- The history scope, absent when the service cannot provide a stable link. -/
  epoch : Option String := none
  /-- The invocation number within the jobset history. -/
  id : Nat
  deriving BEq, Repr, DecidableEq, ReflBEq, LawfulBEq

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
public def RunDetail.validParent (detail : RunDetail) : Bool :=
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

/-- The authoritative reply to a jobset trigger. -/
public inductive TriggerResult where
  /-- The project and jobset were absent from this scope. -/
  | unknown
  /-- The trigger was refused by the enabled setting. -/
  | disabled
  /-- This service requires a caller-supplied identity to submit an occurrence. -/
  | identityRequired
  /-- The supplied identity already names an occurrence with a different request. -/
  | triggerConflict
  /-- The persistent registry cannot assign another invocation identity. -/
  | exhausted
  /-- Observe a new run, or the active run when `reused` is true. -/
  | accepted (runId : Nat) (reused : Bool)
  /-- Observe the durable registration of an explicit trigger or its exact replay. -/
  | registered (runId : Nat) (replayed : Bool)
  deriving Repr

/-- How this gateway delegates work. The mode does not assert controller health. -/
public inductive OperationMode where
  /-- The gateway manages runs in this process. -/
  | «local»
  /-- The gateway delegates evaluation to remote routes. -/
  | remote
  /-- Separate controllers reconcile the gateway’s durable registrations. -/
  | headless
  /-- The gateway registers work for an external scheduler. -/
  | scheduled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- The operation supported by one configured route. -/
public inductive MachineRole where
  /-- Evaluate an input and report jobs. -/
  | evaluation
  /-- Realize selected outputs. -/
  | realization
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- One configured role. Availability and physical host identity are unknown. -/
public structure Machine where
  /-- Work delegated to this route. -/
  role : MachineRole
  /-- Display label within this role. -/
  name : String
  /-- Configured systems, empty when unspecified. -/
  systems : Array String := #[]
  /-- Count of configured fixed profiles when known. -/
  profiles : Option Nat := none
  /-- Call limit in this gateway's direct worker pool. -/
  slots : Option Nat := none
  /-- Outstanding calls observed in the same pool. -/
  inUse : Option Nat := none
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- How a configured gateway delegates evaluation. -/
public inductive EvaluationPath where
  /-- Invoke the configured evaluator tool. -/
  | tool
  /-- Request evaluation from a configured service. -/
  | service
  /-- Enroll evaluation for a scheduler to dispatch. -/
  | scheduled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Where the gateway directs realization requests. -/
public inductive RealizationPath where
  /-- Invoke the configured store without a gateway worker pool. -/
  | store
  /-- Dispatch to one of the configured worker stores. -/
  | pool
  /-- Send work to a designated realization service. -/
  | worker
  /-- Leave dispatch to a separate scheduler. -/
  | scheduled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- How the service chooses a realization route. -/
public inductive Placement where
  /-- Use the configured destination directly. -/
  | direct
  /-- Apply the reference planner to the worker pool. -/
  | reference
  /-- Request and validate advice from a supplied planner. -/
  | advisory
  /-- Delegate placement to a separate scheduler. -/
  | scheduled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Execution paths configured for this service. They do not locate
physical execution or establish availability. -/
public structure Topology where
  /-- How inputs are evaluated. -/
  evaluation : EvaluationPath
  /-- How selected outputs are realized. -/
  realization : RealizationPath
  /-- Who selects the realization route. -/
  placement : Placement
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- One named dimension of a shared reservation pool. Holds count charged
units, regardless of which jobs are visible or currently executing. -/
public structure PoolResource where
  /-- Resource dimension within this pool. -/
  name : String
  /-- Maximum units the pool can reserve in this dimension. -/
  capacity : Nat
  /-- Units still held, including reservations awaiting release. -/
  charged : Nat
  /-- The total charge respects the pool limit. -/
  within : charged ≤ capacity

/-- Remaining quota at the observation, before any later grants. -/
public def PoolResource.free (r : PoolResource) : Nat := r.capacity - r.charged

public theorem PoolResource.accounted (r : PoolResource) :
    r.charged + r.free = r.capacity :=
  Nat.add_sub_of_le r.within

/-- Outcome of a single trusted worker route check during an operations read. -/
public inductive RouteResponse where
  /-- The pinned route replied within the check deadline. -/
  | answered
  /-- The check yielded no valid reply. The worker may still be available. -/
  | unconfirmed
  /-- The shared attempt or time budget was exhausted before this route was checked. -/
  | skipped
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- One configured scheduler claimant and the result of its route check. -/
public structure RouteObservation where
  /-- Claimant enrolled for this realization route in the scheduler roster. -/
  claimant : UInt64
  /-- Outcome of this read’s route check, including a skipped check. -/
  response : RouteResponse
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Unreleased grants attributed to one scheduled realization route. -/
public structure RouteHold where
  /-- Claimant ID in the disclosed scheduler roster. -/
  claimant : UInt64
  /-- Held assignments, including those awaiting settlement after completion. -/
  held : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- The measured population can include work unrelated to the route. -/
public inductive LoadDomain where
  /-- One process. -/
  | process
  /-- Processes attributed to a shared owner. -/
  | ownedProcesses
  /-- Aggregate accounting for a resource group. -/
  | resourceGroup
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Final gauge with the provider's meaning of bytes. -/
public inductive LoadMemory where
  /-- Memory charged to the population. -/
  | charged (bytes : Nat)
  /-- Physical footprint reported by the provider. -/
  | physicalFootprint (bytes : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- A stale endpoint gives timing evidence alone. Unavailable covers
transport, decoding or clock loss. Only accepted intervals supply quantities. -/
public inductive LoadSample where
  /-- No pair could be read or the guard or time source failed. -/
  | unavailable
  /-- Decoded data failed identity, time or counter checks. -/
  | rejected
  /-- Only the final UTC timestamp survives expiry. -/
  | stale (lastAtMs : Nat)
  /-- UTC endpoint, elapsed and charged CPU microseconds, rounded-up milli-threads and final gauge. -/
  | recent (lastAtMs elapsedUsec cpuUsec cpuMilli : Nat) (memory : Option LoadMemory)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Independently measured population at a UTC cut. The operator supplies
a public label separate from private meter coordinates. -/
public structure RouteLoad where
  /-- Scheduler route in the disclosed roster. -/
  claimant : UInt64
  /-- Public label for the measured population. -/
  population : String
  /-- Kind of population identified by the expected meter. -/
  domain : LoadDomain
  /-- UTC cut after sampling and rechecking activation, when available. -/
  cutMs : Option Nat
  /-- Independent result for this route at the indicated cut. -/
  sample : LoadSample
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Configured roles, shared limits and one jobset listing. Pool usage and
the listing are separate observations. No cross-provider snapshot is assumed. -/
public structure Operations where
  /-- Configured delegation mode. -/
  mode : OperationMode
  /-- Configured execution routes visible here. Tools and stores alone add no entries. -/
  machines : Array Machine
  /-- One summary per configured jobset. -/
  jobsets : Array Summary
  /-- Shared producer limit, if configured. -/
  evaluationSlots : Option Nat := none
  /-- Shared realization limit, if configured. -/
  realizationSlots : Option Nat := none
  /-- The delegation paths, absent when the runtime does not report them. -/
  topology : Option Topology := none
  /-- Whole-pool reservation units sampled independently of the jobset listing.
  When absent the gateway has no observation to publish. -/
  resources : Option (Array PoolResource) := none
  /-- Configured scheduler realization claimants in route order, when disclosed.
  This inventory supplies no placement, availability or capacity evidence. -/
  realizationRoutes : Option (Array UInt64) := none
  /-- Optional checks in the disclosed realization roster's order. -/
  realizationChecks : Option (Array RouteObservation) := none
  /-- One count per disclosed realization route in order. Missing means no
  reading. A successful reading includes routes with zero holds. -/
  realizationHolds : Option (Array RouteHold) := none
  /-- When enabled, one independent observation per route in order. -/
  realizationLoads : Option (Array RouteLoad) := none

/-- Reason a shared pool dimension or direct worker pool is currently saturated. -/
public inductive PoolBlockingReason where
  /-- A named shared reservation resource has zero remaining units. -/
  | resourceSaturated (name : String) (capacity : Nat)
  /-- A direct gateway worker pool has reached its concurrent call limit. -/
  | machinePoolSaturated (role : MachineRole) (name : String) (slots : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Reason an observed scheduler realization route has a pending concern or block. -/
public inductive RouteBlockingReason where
  /-- The route check did not return a valid reply within its deadline. -/
  | probeUnconfirmed
  /-- The route check was skipped because the shared probe budget expired. -/
  | probeSkipped
  /-- The route still holds unreleased assignment grants. -/
  | holdsActive (held : Nat)
  /-- Resource telemetry could not be collected for this route. -/
  | loadUnavailable
  /-- Resource telemetry failed validation checks. -/
  | loadRejected
  /-- Resource telemetry was older than the freshness threshold at `lastAtMs`. -/
  | loadStale (lastAtMs : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Derived readiness diagnostic for one disclosed scheduler realization route. -/
public structure RouteStatusSummary where
  /-- Claimant ID in the disclosed realization roster. -/
  claimant : UInt64
  /-- True iff no probe, hold, or telemetry blocking reason applies. -/
  ready : Bool
  /-- Structured reasons observed for this route. -/
  blockingReasons : Array RouteBlockingReason
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Collect all saturated shared resources and direct machine pools in `ops`. -/
@[expose] public def Operations.poolBlockingReasons (ops : Operations) :
    Array PoolBlockingReason :=
  let resReasons := (ops.resources.getD #[]).filterMap fun r =>
    if r.free == 0 then some (.resourceSaturated r.name r.capacity) else none
  let machReasons := ops.machines.filterMap fun m =>
    match m.slots, m.inUse with
    | some slots, some used =>
      if used ≥ slots then some (.machinePoolSaturated m.role m.name slots) else none
    | _, _ => none
  resReasons ++ machReasons

/-- Derive per-route blocking summaries aligned with `ops.realizationRoutes`. -/
@[expose] public def Operations.routeBlockingSummaries (ops : Operations) :
    Option (Array RouteStatusSummary) :=
  ops.realizationRoutes.map fun routes =>
    routes.map fun claimant =>
      let checkReasons :=
        match (ops.realizationChecks.getD #[]).find? (·.claimant == claimant) with
        | some ⟨_, .unconfirmed⟩ => #[RouteBlockingReason.probeUnconfirmed]
        | some ⟨_, .skipped⟩ => #[RouteBlockingReason.probeSkipped]
        | _ => #[]
      let holdReasons :=
        match (ops.realizationHolds.getD #[]).find? (·.claimant == claimant) with
        | some ⟨_, held⟩ => if held > 0 then #[RouteBlockingReason.holdsActive held] else #[]
        | none => #[]
      let loadReasons :=
        match (ops.realizationLoads.getD #[]).find? (·.claimant == claimant) with
        | some row =>
          match row.sample with
          | .unavailable => #[RouteBlockingReason.loadUnavailable]
          | .rejected => #[RouteBlockingReason.loadRejected]
          | .stale lastAtMs => #[RouteBlockingReason.loadStale lastAtMs]
          | .recent .. => #[]
        | none => #[]
      let reasons := checkReasons ++ holdReasons ++ loadReasons
      ⟨claimant, reasons.isEmpty, reasons⟩

/-- Every derived route summary marks `ready = true` iff its blocking reasons are empty. -/
public theorem Operations.routeBlockingSummaries_ready_iff (ops : Operations)
    (summaries : Array RouteStatusSummary) (row : RouteStatusSummary)
    (hsum : ops.routeBlockingSummaries = some summaries) (hmem : row ∈ summaries) :
    row.ready = true ↔ row.blockingReasons.isEmpty = true := by
  unfold routeBlockingSummaries at hsum
  cases hroutes : ops.realizationRoutes with
  | none => simp [hroutes] at hsum
  | some routes =>
    simp [hroutes] at hsum
    subst hsum
    obtain ⟨_, _, rfl⟩ := Array.mem_map.mp hmem
    rfl

/-- The evidence consulted for a cross-jobset observation. -/
public inductive CatalogSource where
  /-- Observations recorded by the invoking service. -/
  | direct
  /-- Registrations and available decisions from the scheduling authority. -/
  | scheduled
  /-- Only registrations are observable. -/
  | registry
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Progress of a single operation. A cancelled decision is distinct from
both failure and an observation that ended without a result. -/
public inductive WorkStatus where
  | running | pending | failed | succeeded | unconfirmed | cancelled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- An operation identity within one role and scheduling authority. -/
public structure WorkKey where
  /-- Request identifier within the authority. -/
  request : Nat
  /-- Generation of this request. -/
  generation : Nat
  deriving Repr

/-- The current winning assignment in this role's ledger. The reservation
belongs to that assignment alone, independently of the work's outcome. -/
public structure GrantObservation where
  /-- Operation that obtained the winning grant. -/
  operation : UInt64
  /-- Identity authorized by the grant, scoped to its role and authority. -/
  claimant : UInt64
  /-- Assignment number for this request and generation. -/
  assignment : Nat
  /-- Whether this assignment still reserves capacity at the time of the read. -/
  held : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Position in one observed proposal matching this grant's route.
The opaque batch identity permits comparison only within the same proposal. -/
public structure ProposalObservation where
  /-- Opaque identifier shared by selections from the same planning batch. -/
  batch : String
  /-- One-based position among matching selections visible on this page. -/
  position : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Registration alone supplies no decision. Assignment is a separate
observation on pending work and does not attest a live worker. -/
public structure Work where
  /-- Observed operation status, if established. -/
  status : Option WorkStatus := none
  /-- Whether a current assignment was observed for pending work. -/
  assigned : Option Bool := none
  /-- Scheduling identity when known. -/
  request : Option WorkKey := none
  /-- Optional disclosure of the winner, including after settlement. -/
  grant : Option GrantObservation := none
  /-- Separate proposal evidence, only for a disclosed grant. -/
  proposal : Option ProposalObservation := none
  deriving Repr

/-- One admitted realization, preserving the original selection. -/
public structure CatalogBuild where
  /-- Segmented name and output of this realization. -/
  selection : Selection
  /-- Registration ordinal within the attempt, if supplied. -/
  ordinal : Option Nat := none
  /-- Evidence for this build. -/
  work : Work
  deriving Repr

/-- A retained invocation. Realizations need not exhaust configured selections. -/
public structure CatalogRun where
  /-- Project at registration. -/
  project : String
  /-- Jobset within that project. -/
  name : String
  /-- Invocation identity for a history lookup. -/
  handle : RunHandle
  /-- Registered attempt number, if available. -/
  attempt : Option Nat := none
  /-- Progress of evaluation independent of any builds. -/
  evaluation : Work
  /-- Realizations known for this invocation. -/
  builds : Array CatalogBuild
  deriving Repr

/-- Continue strictly below an admission ID in the same catalog lifetime. -/
public structure CatalogCursor where
  /-- Opaque catalog lifetime, independent of individual history links. -/
  scope : String
  /-- Exclusive upper bound. -/
  id : Nat
  deriving BEq, ReflBEq, LawfulBEq, Repr, DecidableEq

/-- Request up to a positive number of invocations. -/
public structure CatalogQuery where
  /-- Omit on the first page. -/
  before : Option CatalogCursor
  /-- Requested width. Adapters may reject excessive requests. -/
  limit : Nat
  deriving BEq, ReflBEq, LawfulBEq, Repr, DecidableEq

/-- One page of visible registrations in decreasing invocation order.
Separate reads need not share a snapshot or a completion order. -/
public structure Catalog where
  /-- Evidence available to this observer. -/
  source : CatalogSource
  /-- Lifetime of the visible registration namespace. -/
  scope : String
  /-- One entry per visible invocation on this page. -/
  runs : Array CatalogRun
  /-- Optional continuation below the final invocation. It can return an empty page. -/
  next : Option CatalogCursor
  deriving Repr

/-- Missing capability, expired cursor and a successful empty page differ. -/
public inductive CatalogResult where
  | unsupported
  | expired
  | page (value : Catalog)
  deriving Repr

private def catalogScopeV1 (s : String) : Bool :=
  s.length ≤ 40 && s.toNat?.any fun n => 0 < n && toString n == s

/-- The v1 cursor carries a positive bound and a canonical decimal lifetime. -/
public def CatalogCursor.valid (cursor : CatalogCursor) : Bool :=
  0 < cursor.id && catalogScopeV1 cursor.scope

/-- Check the v1 cursor before a read. Adapters may also bound the width. -/
public def CatalogQuery.valid (query : CatalogQuery) : Bool :=
  0 < query.limit && query.before.all CatalogCursor.valid

private def Work.valid (work : Work) : CatalogSource → Bool
  | .direct => work.proposal.isNone && work.grant.isNone && work.request.isNone && work.assigned.isNone &&
      work.status.any (· != .cancelled)
  | .registry => work.proposal.isNone && work.grant.isNone && work.request.isNone && work.assigned.isNone && work.status.isNone
  | .scheduled => (work.proposal.all fun p =>
        work.grant.isSome && 0 < p.position && p.position ≤ 1024 && p.batch.length == 32 &&
        p.batch.toList.all (fun c => "0123456789abcdef".toList.contains c)) &&
      (work.assigned.isNone || work.status == some .pending) &&
      work.status.all (fun s => s != .running && work.request.isSome) &&
      (work.grant.isNone || work.assigned == some true ||
        work.status.any fun s => [.succeeded, .failed, .cancelled].contains s)

private def Catalog.checkRows (page : Catalog) (query : CatalogQuery) : Bool := Id.run do
  unless page.runs.size ≤ query.limit &&
      query.before.all (·.scope == page.scope) do return false
  let mut previous := query.before.map (·.id)
  let mut proposals : Array ProposalObservation := #[]
  for row in page.runs do
    unless 0 < row.handle.id && previous.all (row.handle.id < ·) &&
        !row.handle.epoch.any (·.trimAscii.isEmpty) && row.evaluation.valid page.source &&
        (page.source != .direct || row.attempt.isNone) do return false
    if let some p := row.evaluation.proposal then proposals := proposals.push p
    for build in row.builds do
      if let some p := build.work.proposal then proposals := proposals.push p
      unless validJob build.selection.name && validOutput build.selection.output &&
          build.work.valid page.source && (page.source != .direct || build.ordinal.isNone) do
        return false
    previous := some row.handle.id
  if let some first := proposals[0]? then
    unless proposals.size ≤ 1024 && proposals.all (·.batch == first.batch) &&
        (proposals.map (·.position)).qsort (· < ·) == (Array.range proposals.size).map (· + 1) do
      return false
  return page.next.all fun cursor =>
    page.runs.size == query.limit && cursor.scope == page.scope && some cursor.id == previous

/-- Compare a catalog observation with its request. Lifetimes are opaque
strings compared exactly. A continuation names the last row of a full page.
Only the provider can establish completeness and lifetime stability. -/
public def CatalogResult.matchesQuery (answer : CatalogResult) (query : CatalogQuery) : Bool :=
  0 < query.limit && query.before.all (0 < ·.id) && match answer with
    | .unsupported => true
    | .expired => query.before.isSome
    | .page value => value.checkRows query

/-- Check the v1 representation of the requested and returned lifetimes.
Use with `matchesQuery`, which checks the next cursor against the page. -/
public def CatalogResult.v1Scopes (answer : CatalogResult) (query : CatalogQuery) : Bool :=
  query.before.all (catalogScopeV1 ·.scope) && match answer with
    | .page value => catalogScopeV1 value.scope
    | _ => true

/-- A page suitable for the v1 gateway. -/
public def Catalog.valid (page : Catalog) (query : CatalogQuery) : Bool :=
  query.valid && catalogScopeV1 page.scope && page.checkRows query

/-- A fresh evaluation linked to an exact retained registration. The occurrence
identity belongs to the new run. A replay resubmits this entire request. -/
public structure Restart where
  epoch : String
  runId : Nat
  force : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

/-- A stale or missing public link cannot select an invocation by number alone. -/
public def Restart.valid (parent : Restart) : Bool :=
  !parent.epoch.trimAscii.isEmpty && 0 < parent.runId && parent.runId < UInt64.size

/-- A linked registration supplies its own stable public history key. -/
public inductive RestartResult where
  | unknown
  | disabled
  | conflict
  | exhausted
  | registered (runId : Nat) (epoch : String) (replayed : Bool)

/-- A decoded command for the configured jobset scope. -/
public inductive Command where
  /-- List configured jobsets in this scope. -/
  | list
  /-- Observe configured roles and latest queue summaries. -/
  | operations
  /-- Observe activities for the latest visible runs. -/
  | steps
  /-- Inspect retained registrations across visible jobsets. -/
  | catalog (query : CatalogQuery)
  /-- Read a provider log addressed through a retained invocation. -/
  | log (key : LogKey)
  /-- Read one named jobset's observation. -/
  | read (project name : String)
  /-- List the retained run identities for a jobset. -/
  | history (project name : String)
  /-- Traverse a bounded portion of a retained history. -/
  | historyPage (project name : String) (cursor : Option HistoryCursor) (limit : Nat)
  /-- Observe one segmented job across a bounded history page. -/
  | jobPage (project name : String) (job : List String) (cursor : Option HistoryCursor) (limit : Nat)
  /-- Read an exact invocation in one jobset history. -/
  | run (project name epoch : String) (runId : Nat)
  /-- Trigger one exact jobset with the supplied force request. -/
  | trigger (project name : String) (force : Bool) (triggerId : Option String := none)
  /-- Register independent work after observing a retained scheduled run. -/
  | restart (project name token : String) (request : Restart)

/-- Callables for one configured jobset scope. The caller establishes
authorization for a trigger. I/O failure can leave its effect uncertain.
Run retention and recovery depend on the service's own guarantees. -/
public structure Service where
  /-- Observe the configured jobsets. -/
  list : IO (Array Summary)
  /-- Observe the exact project and jobset, if configured. -/
  read : String → String → IO (Option Detail)
  /-- Submit a trigger for the exact project and jobset. A durable service correlates
  retries by the supplied identity. A process-local service can coalesce active runs. -/
  trigger : (project name : String) → (force : Bool) → (triggerId : Option String := none) → IO TriggerResult
  /-- Observe one scoped list of retained invocations. -/
  history : String → String → IO (Option History) := fun _ _ => throw (IO.userError "run history unavailable")
  /-- Observe one retained invocation by its full history key. -/
  run : String → String → String → Nat → IO (Option RunDetail) := fun _ _ _ _ => throw (IO.userError "run history unavailable")

  /-- Read at most the requested number of handles from a fixed upper cut. -/
  historyPage : String → String → Option HistoryCursor → Nat → IO HistoryResult :=
    fun _ _ _ _ => throw (IO.userError "history traversal unavailable")

  /-- Read operation settings and observations available to this gateway. -/
  operations : IO Operations := throw (IO.userError "operations unavailable")
  /-- Read step observations available for the latest runs. -/
  steps : IO (Array StepSummary) := throw (IO.userError "step observations unavailable")

  /-- Project the configured and retained selections for one job. -/
  jobPage : String → String → List String → Option HistoryCursor → Nat → IO JobResult :=
    fun _ _ _ _ _ => throw (IO.userError "job history unavailable")

  /-- Optional derivation log provider scoped to this service's observations. -/
  logReader : Option (LogKey → IO (Option LogObservation)) := none

  /-- Read one page of admission history with available work observations. -/
  catalog : CatalogQuery → IO CatalogResult := fun _ => pure .unsupported

  /-- Optional scheduled restart. The caller must authorize the new trigger. -/
  restart : Option (String → String → String → Restart → IO RestartResult) := none

/-- Capability alone says nothing about whether a particular log exists. -/
public def Service.logsEnabled (service : Service) : Bool :=
  service.logReader.isSome

/-- A missing provider or absent log supplies no text. A read can also fail. -/
public def Service.log (service : Service) (key : LogKey) : IO (Option LogObservation) :=
  service.logReader.elim (pure none) (· key)

end Hydra.Jobset
