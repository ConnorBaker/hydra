module

public import Init.System.IO
public import Lean.Data.Json
public import Hydra.Store.Realization.Activity

/-! The caller-facing observations and operations of a configured jobset service. -/

namespace Hydra.Jobset

open Lean

/-- A selected output, with the attribute path's segments preserved. -/
public structure Selection where
  /-- The reported attribute path. -/
  name : List String
  /-- The selected output name. -/
  output : String
  deriving FromJson, ToJson, BEq, Repr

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
  deriving BEq, ReflBEq, LawfulBEq, Repr

public instance : ToJson Status := ⟨fun status => toJson (match status with
  | .pending => "pending"
  | .running => "running"
  | .succeeded => "succeeded"
  | .failed => "failed"
  | .unconfirmed => "unconfirmed")⟩

/-- Evaluation status observed independently of realization. -/
public structure EvaluationStatus where
  /-- Status of the evaluator for this invocation. -/
  status : Status
  /-- Optional diagnostic from observing evaluation. -/
  message : Option String := none
  deriving ToJson

/-- Current verification of a previously completed publication at the named
destination. `retained` describes this observation. -/
public structure Publication where
  /-- The destination named by the publication policy. -/
  destination : String
  /-- Whether the latest check confirmed retention there. -/
  retained : Bool
  /-- An optional diagnostic from the retention check. -/
  message : Option String := none
  deriving ToJson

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
  deriving ToJson

/-- Combine a scheduled decision with its selected report. A floating output
remains unresolved. The report alone supplies neither realization evidence nor
a current publication observation. -/
public def Build.scheduled (selection : Selection) (status : Status) (derivationPath : String)
    (outputs : Array (String × Option String)) (message : Option String) : Build :=
  let reportedPath := match status, (outputs.filter (·.1 == selection.output)).toList.map Prod.snd with
    | .succeeded, [some path] => if (System.FilePath.mk path).isAbsolute then some path else none
    | _, _ => none
  { selection, status, derivationPath, message, reportedPath }

/-- Exactly one matching absolute literal can be shown after success. Its provenance
stays separate from the observed result and publication fields. -/
public theorem Build.scheduled_path (selection status drv outputs message) (path : String) :
    let build := scheduled selection status drv outputs message
    (build.reportedPath = some path ↔ status = .succeeded ∧
      (outputs.filter (·.1 == selection.output)).toList.map Prod.snd = [some path] ∧
      (System.FilePath.mk path).isAbsolute) ∧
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
  deriving ToJson

/-- One admitted output. A status does not establish a live worker or a held slot. -/
public structure BuildSummary where
  /-- The admitted report name and output. -/
  selection : Selection
  /-- The observed status of this realization. -/
  status : Status
  /-- The worker label supplied by the observation, if any. -/
  worker : Option String
  deriving ToJson

/-- Latest observed progress, without paths, diagnostics or activity traces.
An empty build list says nothing about unreported selections. -/
public structure RunSummary where
  /-- The aggregate invocation status. -/
  status : Status
  /-- The separately observed evaluation status. -/
  evaluation : Status
  /-- The admitted builds in their original order. -/
  builds : Array BuildSummary
  deriving ToJson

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

public instance : ToJson Summary := ⟨fun row => Json.mkObj [
  ("project", toJson row.project), ("name", toJson row.name), ("enabled", toJson row.enabled),
  ("runId", toJson row.runId), ("epoch", toJson row.epoch), ("activity", toJson row.activity)]⟩

/-- Activities observed for one admitted selection. A missing trace is
distinct from a trace that records no starts. -/
public structure BuildSteps where
  /-- The admitted report name and output. -/
  selection : Selection
  /-- The activity trace in start order, when available. -/
  activities : Option (Array Hydra.Store.Realization.Activity)
  deriving ToJson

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
  deriving ToJson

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
  deriving ToJson

/-- An invocation key within one project and jobset. -/
public structure RunHandle where
  /-- The history scope, absent when the service cannot provide a stable link. -/
  epoch : Option String := none
  /-- The invocation number within the jobset history. -/
  id : Nat
  deriving ToJson, BEq, Repr, DecidableEq

/-- Maximum requested page width, shared with the registry adapter. -/
public def maxHistoryPageSize : Nat := 256

/-- Continue after an invocation, retaining the inclusive end of this traversal. -/
public structure HistoryCursor where
  /-- The last invocation number on the preceding page. -/
  after : Nat
  /-- The inclusive upper bound fixed by the first page. -/
  through : RunHandle
  deriving ToJson, BEq, Repr, DecidableEq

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
  deriving ToJson, Repr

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

/-- Retained invocation keys for one jobset. -/
public structure History where
  /-- The project whose history was requested. -/
  project : String
  /-- The jobset within that project. -/
  name : String
  /-- The retained invocation handles in this jobset history. -/
  runs : Array RunHandle
  deriving ToJson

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
  deriving ToJson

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
  deriving BEq, Repr

public instance : ToJson OperationMode := ⟨fun mode => toJson (match mode with
  | .local => "local"
  | .remote => "remote"
  | .headless => "headless"
  | .scheduled => "scheduled")⟩

/-- The operation supported by one configured route. -/
public inductive MachineRole where
  /-- Evaluate an input and report jobs. -/
  | evaluation
  /-- Realize selected outputs. -/
  | realization
  deriving BEq, Repr

public instance : ToJson MachineRole := ⟨fun role => toJson (match role with
  | .evaluation => "evaluation"
  | .realization => "realization")⟩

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
  deriving ToJson, BEq, Repr

/-- Configured roles, shared limits and one jobset listing. Pool usage and
the listing are separate observations. No cross-provider snapshot is assumed. -/
public structure Operations where
  /-- Configured delegation mode. -/
  mode : OperationMode
  /-- Configured routes visible here. -/
  machines : Array Machine
  /-- One summary per configured jobset. -/
  jobsets : Array Summary
  /-- Shared producer limit, if configured. -/
  evaluationSlots : Option Nat := none
  /-- Shared realization limit, if configured. -/
  realizationSlots : Option Nat := none
  deriving ToJson

/-- A decoded command for the configured jobset scope. -/
public inductive Command where
  /-- List configured jobsets in this scope. -/
  | list
  /-- Observe configured roles and latest queue summaries. -/
  | operations
  /-- Observe activities for the latest visible runs. -/
  | steps
  /-- Read one named jobset's observation. -/
  | read (project name : String)
  /-- List the retained run identities for a jobset. -/
  | history (project name : String)
  /-- Traverse a bounded portion of a retained history. -/
  | historyPage (project name : String) (cursor : Option HistoryCursor) (limit : Nat)
  /-- Read an exact invocation in one jobset history. -/
  | run (project name epoch : String) (runId : Nat)
  /-- Trigger one exact jobset with the supplied force request. -/
  | trigger (project name : String) (force : Bool) (triggerId : Option String := none)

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

end Hydra.Jobset
