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
  destination : String
  retained : Bool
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

/-- One row in a jobset scope. -/
public structure Summary where
  /-- The configured project name. -/
  project : String
  /-- The configured jobset name. -/
  name : String
  /-- Whether the configuration enables ordinary triggers. -/
  enabled : Bool
  /-- The latest run identity visible at this observation. -/
  runId : Option Nat
  deriving ToJson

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
  epoch : Option String := none
  id : Nat
  deriving ToJson, BEq, Repr

/-- Retained invocation keys for one jobset. -/
public structure History where
  project : String
  name : String
  runs : Array RunHandle
  deriving ToJson

/-- One retained invocation and its original selection, independent of the
current configuration or a later invocation in the same history. -/
public structure RunDetail where
  project : String
  name : String
  epoch : String
  selections : Array Selection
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

/-- A decoded command for the configured jobset scope. -/
public inductive Command where
  /-- List configured jobsets in this scope. -/
  | list
  /-- Read one named jobset's observation. -/
  | read (project name : String)
  /-- List the retained run identities for a jobset. -/
  | history (project name : String)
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

end Hydra.Jobset
