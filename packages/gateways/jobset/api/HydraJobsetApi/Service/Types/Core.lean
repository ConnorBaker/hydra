module

public import HydraNixActivityApi.Activity.Types

/-! Core caller-facing observations of a configured jobset service. -/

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
  deriving Repr

/-- Current verification of a previously completed publication at the named
destination. `retained` describes this observation. -/
public structure Publication where
  /-- The destination named by the publication policy. -/
  destination : String
  /-- Whether the latest check confirmed retention there. -/
  retained : Bool
  /-- An optional diagnostic from the retention check. -/
  message : Option String := none
  deriving Repr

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

end Hydra.Jobset
