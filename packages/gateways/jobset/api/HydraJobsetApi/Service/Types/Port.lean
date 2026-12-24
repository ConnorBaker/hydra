module

public import Init.System.IO
public import HydraJobsetApi.Service.Types.Core
public import HydraJobsetApi.Service.Types.Activity
public import HydraJobsetApi.Service.Types.Scheduled
public import HydraJobsetApi.Service.Types.Catalog
public import HydraJobsetApi.Service.Types.Parity

/-! Restart requests, decoded gateway commands, and the jobset service interface. -/

namespace Hydra.Jobset

/-- A fresh evaluation linked to an exact retained registration. The occurrence
identity belongs to the new run. A replay resubmits this entire request. -/
public structure Restart where
  epoch : String
  runId : Nat
  force : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

/-- A stale or missing public link cannot select an invocation by number alone. -/
@[expose] public def Restart.valid (parent : Restart) : Bool :=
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
  /-- Read-only exact lookup of a previously registered durable trigger identity.
  Optional `force` checks agreement against the stored submission force bit. -/
  | lookupTrigger (project name triggerId : String) (force : Option Bool := none)
  /-- Register independent work after observing a retained scheduled run. -/
  | restart (project name token : String) (request : Restart)
  /-- Read-only parity query covering projects, config, diagnostics, analytics,
  queue/worker health, dependencies, reproduction, results, cache, and admin. -/
  | parityQuery (query : ParityQuery)
  /-- Mutating parity control covering project/jobset CRUD, build controls, and admin. -/
  | parityControl (control : ParityControl)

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

  /-- Optional read-only exact lookup of a previously registered durable trigger.
  Must never allocate a run or fall back to `.latest`. -/
  lookupTrigger : (project name triggerId : String) → (force : Option Bool := none) →
    IO (Option TriggerResult) := fun _ _ _ _ => pure none

  /-- Optional read-only parity query handler. Defaults to `.unsupported`. -/
  parityQuery : ParityQuery → IO ParityResponse := fun _ => pure .unsupported

  /-- Optional mutating parity control handler. Defaults to `.unsupported`. -/
  parityControl : ParityControl → IO ParityControlResult := fun _ => pure .unsupported

/-- Capability alone says nothing about whether a particular log exists. -/
public def Service.logsEnabled (service : Service) : Bool :=
  service.logReader.isSome

/-- A missing provider or absent log supplies no text. A read can also fail. -/
public def Service.log (service : Service) (key : LogKey) : IO (Option LogObservation) :=
  service.logReader.elim (pure none) (· key)

end Hydra.Jobset
