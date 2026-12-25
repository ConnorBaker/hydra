module

public import HydraWeb.Jobsets.Remote.Config
public import HydraWeb.Jobsets.Remote.Destination
public import HydraWeb.Jobsets.Remote.Journal
public import HydraWeb.Jobsets.DurableEvaluator
public import HydraWeb.Jobsets.IetsDurableEvaluator
public import HydraWeb.Jobsets.NamedPublication
import Std.Sync.Mutex

/-! Read-only run, build, evaluation, and registration inspection. -/

section
public section

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset
open Hydra.Evaluator.Journal (Attempt Terminal)
open Hydra.Completion (GuardedStore Key)
open Hydra.Controller.RealizationHandoff (SelectedIntent)

/-! Read-only run, build, evaluation, and registration inspection. -/

private def mapParallel (items : Array α) (f : α → IO β) : IO (Array β) := do
  if items.size <= 1 then
    return ← items.mapM f
  let tasks ← items.mapM fun item => IO.asTask (prio := .dedicated) (f item)
  let results ← tasks.mapM fun task => pure task.get
  results.mapM IO.ofExcept

def listRegistrations (durable : DurableService) (targets : Array Jobset) : IO (Array Summary) :=
  mapParallel targets fun jobset => do
    let latest ← durable.latest (jobset.project, jobset.name)
    -- Listing registrations must not start detail reads against evaluators or workers.
    return ⟨jobset.project, jobset.name, jobset.enabled, latest.map fun r =>
      .registered r.attempt.invocation.toNat r.binding.producer.historyEpoch⟩

def RemoteService.list (service : RemoteService) : IO (Array Summary) :=
  listRegistrations service.durable service.targets

abbrev EvaluationRead := Except IO.Error
  (DurableEvaluator.Session ByteArray × Except Remote.Error DurableEvaluation)

/-- A scheduled read that also resolves an optional successor attempt and source
for assignment-positive grants without altering ordinary assignment-zero reads. -/
@[expose] public def RemoteEvaluator.inspectAttemptWith (routes : Array RemoteEvaluator)
    (assignment : DurableReceipt → IO (Option (NamedQueue.EvaluationGrant × Array (SelectedIntent × Key))))
    (attempt : DurableReceipt → IO (Option Journal.Attempt))
    (run : DurableReceipt) (reconstructionBytes : Nat := Grpc.maxReportBytes)
    (producerSource : DurableReceipt → IO (Option ByteArray) := fun _ => pure none)
    (allowSuccessor : Bool := true) :
    IO (Option (NamedQueue.EvaluationGrant × Array (SelectedIntent × Key) × EvaluationRead)) := do
  let some (grant, rows) ← assignment run | return none
  let targetAttempt ← attempt run
  let targetSource ← producerSource run
  let resolver := DurableEvaluator.Resolver.combine <| routes.map fun (route : RemoteEvaluator) =>
    if !allowSuccessor || (targetAttempt.isNone && targetSource.isNone && grant.assignment == 0) then
      IetsDurableEvaluator.observer route.authority route.endpoint grant.authority
        (fun job _ => WorkEvidence.encode job.drvPath job.outputs) reconstructionBytes
    else
      IetsDurableEvaluator.observerAt route.authority route.endpoint grant.authority
        targetAttempt targetSource (grant.assignment > 0)
        (fun job _ => WorkEvidence.encode job.drvPath job.outputs) reconstructionBytes
  let result ← (do
    let session ← resolver.openAt run targetSource
    return (session, ← session.observe)).toBaseIO
  return some (grant, rows, result)

@[expose] public def RemoteEvaluator.inspectAttempt (routes : Array RemoteEvaluator)
    (assignment : DurableReceipt → IO (Option (NamedQueue.EvaluationGrant × Array (SelectedIntent × Key))))
    (attempt : DurableReceipt → IO (Option Journal.Attempt))
    (run : DurableReceipt) (reconstructionBytes : Nat := Grpc.maxReportBytes)
    (producerSource : DurableReceipt → IO (Option ByteArray) := fun _ => pure none) :
    IO (Option (NamedQueue.EvaluationGrant × Array (SelectedIntent × Key) × EvaluationRead)) :=
  RemoteEvaluator.inspectAttemptWith routes assignment attempt run reconstructionBytes producerSource true

/-- A scheduled read is a pull, never a start request. Resolve only after
grant recovery and report citation checks have both succeeded. -/
@[expose] public def RemoteEvaluator.inspect (routes : Array RemoteEvaluator)
    (assignment : DurableReceipt → IO (Option (NamedQueue.EvaluationGrant × Array (SelectedIntent × Key))))
    (run : DurableReceipt) (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    IO (Option (NamedQueue.EvaluationGrant × Array (SelectedIntent × Key) × EvaluationRead)) :=
  RemoteEvaluator.inspectAttemptWith routes assignment (fun _ => pure none) run reconstructionBytes
    (allowSuccessor := false)

@[expose] public def classifyEvaluation (result : EvaluationRead) :
    EvaluationStatus × Option (Terminal EvaluationOutcome × DurableEvaluator.Session ByteArray) :=
  match result with
  | .ok (session, .ok (.sealed terminal)) =>
    let status : EvaluationStatus := match terminal.outcome with
      | .succeeded => ⟨.succeeded, none⟩
      | .refused message | .failed message => ⟨.failed, some message⟩
    (status, some (terminal, session))
  | .ok (_, .ok .registered) => (⟨.pending, some "Registered with no observed evaluator binding"⟩, none)
  | .ok (_, .ok .boundOpen) => (⟨.pending, some "The evaluator journal remains open"⟩, none)
  | .ok (_, .error cause) => (⟨.pending, some s!"Cannot validate evaluator journal: {repr cause}"⟩, none)
  | .error cause => (⟨.pending, some s!"Cannot read evaluator journal: {cause}"⟩, none)

def RemoteService.evaluation (service : RemoteService) (run : DurableReceipt) :
    IO (EvaluationStatus × Option (Terminal EvaluationOutcome × DurableEvaluator.Session ByteArray)) := do
  if run.binding.producer.shards.isSome then
    let some (sqlite, database) := service.shardDatabase
      | return (⟨.pending, some "The retained shard registry is unavailable"⟩, none)
    match ← (Sharded.evaluation sqlite database service.stores.intents run).toBaseIO with
    | .ok observation => return (observation, none)
    | .error cause => return (⟨.pending, some s!"Cannot observe the retained shard parent: {cause}"⟩, none)
  return classifyEvaluation (← (do
    let session ← service.evaluator.open run
    return (session, ← session.observe)).toBaseIO)

/-- Only a successful decision with a matching direct result supplies a
historical path and worker label. No path is inferred from the report. -/
@[expose] public def Realized.confirm (outputs : Array (String × Option String)) (name : String)
    (status : Status) (candidate : Option Realized) : Option Realized :=
  candidate.filter fun r => status == .succeeded && OutputPath.agrees outputs name r.path

/-- Select the source of an output at the same time as its historical read.
An unavailable shared receipt is distinct from an ordinary local read. -/
inductive DirectResult where
  /-- Use the process-local observation for this work. -/
  | ordinary
  /-- Use only the shared result of the winning assignment. -/
  | shared (winner : Option Realized)
  /-- The native worker supplies a result and an optional publication observation. -/
  | native (observed : Option Realized) (publication : Option (Hydra.Jobset.Publication × Option String))
  /-- Check the retained publication against the report and any cached path. -/
  | retained (publication : Option (Hydra.Jobset.Publication × Option String))

/-- Construct the caller's build from the selected authority. A configured
publication supplies its own path independently of historical success. -/
@[expose] public def directBuild (selection : Selection) (job : Iets.Job) (history : Hydra.Completion.Observation)
    (active : Bool) (cached : Option (Except String Realized)) (source : DirectResult) : Build :=
  let status := directStatus history active
  let previous := cached.bind Except.toOption
  let message := cached.bind fun value => match value with | .error cause => some cause | .ok _ => none
  let build : Build := { selection, status, derivationPath := job.drvPath, message }
  let showResult := fun candidate =>
    let result := Realized.confirm job.outputs selection.output status candidate
    { build with outputPath := result.map (·.path), worker := result.bind (·.worker) }
  match source with
  | .ordinary => showResult previous
  | .shared winner => showResult winner
  | .native observed publication =>
    { build with
      outputPath := if publication.isSome then publication.bind Prod.snd else observed.map (·.path)
      worker := observed.bind (·.worker)
      publication := publication.map Prod.fst }
  | .retained publication =>
    let checked := publication.map
      (OutputPath.checkRetained job.outputs selection.output (previous.map (·.path)))
    { build with
      outputPath := checked.bind Prod.snd
      worker := previous.bind (·.worker)
      publication := checked.map Prod.fst }

@[expose] public def RemoteService.readUnreserved (service : RemoteService) (observed : Option RunObservation)
    (intent : SelectedIntent) (key : Key) : IO Build := do
  let evidence ← WorkEvidence.decode intent
  let localWork := observed.bind (fun run => run.builds[buildKey key]?)
  let job : Iets.Job := ⟨evidence.derivationPath, evidence.outputs⟩
  let selection : Selection := ⟨intent.origin.name, intent.origin.selection⟩
  let (history, source) ←
    if let some worker := service.stores.worker then do
      let (history, result, publication) ← worker.observePublication key job selection.output
      pure (history, DirectResult.native result publication)
    else if let some shared := service.stores.shared then do
      let (_, store) ← service.dispatcher
      let (history, winner) ← SharedResult.observe shared key (sharedWork store intent evidence)
      pure (history, .shared winner)
    else do
      match service.stores.publication with
      | some gateway =>
        let (history, publication) ← gateway.read key
        pure (history, .retained publication)
      | none => pure (← service.stores.completion.read key, .ordinary)
  return directBuild selection job history (localWork.any (·.active)) (localWork.bind (·.result)) source

@[expose] public def scheduledBuild (scheduled : NamedQueue.Gateway) (observer : Option NamedPublication.Observer)
    (started : Nat) (intent : SelectedIntent) (key : Key)
    (context : Option (DurableReceipt × NamedQueue.EvaluationGrant)) : IO NamedPublication.Pending := do
  let (entry, message) ← scheduled.progress key
  let evidence ← WorkEvidence.decode intent
  let selection : Selection := ⟨intent.origin.name, intent.origin.selection⟩
  match entry with
  | .terminal winner .succeeded =>
    let query : NamedResult.Query := ⟨key, winner, selection, evidence.derivationPath, evidence.outputs⟩
    let some result ← scheduled.results started query | return ⟨fun _ => pure (query.build none), none⟩
    let publication := do
      let observe ← observer
      let (receipt, grant) ← context
      return observe.read receipt grant intent query result
    let some (scope, route) := scheduled.activityRoute result.handle.dispatch.claimant
      | return ⟨fun _ => pure (query.build (some result)), publication⟩
    return { observe := publication, finish := fun deadline => do
      let untilMs := min deadline ((← IO.monoMsNow) + route.timeoutMs)
      return query.build (some (← result.withActivities scope route untilMs)) }
  | .terminal _ outcome =>
    return { finish := fun _ => pure (Build.scheduled selection
      (directStatus (.terminal outcome) false) evidence.derivationPath evidence.outputs none) }
  | .unknown | .pending _ =>
    -- An assignment describes the scheduler's decision, independently of
    -- physical execution. Prefer any more specific provider observation.
    let diagnostic := message.getD (if entry == .unknown then
        "No scheduler entry was observed for this realization."
      else if entry.assignment.isNone then
        "The scheduler reports a pending realization without an assignment."
      else "The scheduler reports an assignment. Execution is unconfirmed.")
    return { finish := fun _ => pure (Build.scheduled selection .pending evidence.derivationPath
      evidence.outputs (some diagnostic)) }

@[expose] public def RemoteService.readBuild (service : RemoteService) (observed : Option RunObservation) (started : Nat)
    (intent : SelectedIntent) (key : Key) (context : Option (DurableReceipt × NamedQueue.EvaluationGrant)) :
    IO NamedPublication.Pending := do
  if let some scheduled := service.scheduled then
    return ← scheduledBuild scheduled service.namedPublication started intent key context
  let build ← service.readUnreserved observed intent key
  return { finish := fun _ => pure build }

@[expose] public def readNative (worker : NativeWorker.Observer) (observed : Option RunObservation)
    (row : SelectedIntent × Key) : IO NativeFamily.Row := do
  let (intent, key) := row
  let evidence ← WorkEvidence.decode intent
  let localWork := observed.bind (fun run => run.builds[buildKey key]?)
  let job : Iets.Job := ⟨evidence.derivationPath, evidence.outputs⟩
  let selection : Selection := ⟨intent.origin.name, intent.origin.selection⟩
  let ((history, result, publication), member) ← worker.inspect key job selection.output
  let build := directBuild selection job history (localWork.any (·.active))
    (localWork.bind (·.result)) (.native result publication)
  return ⟨intent, key, build, member⟩

@[expose, reducible] def classifyScheduled
    (found : Option (NamedQueue.EvaluationGrant × Array (SelectedIntent × Key) × EvaluationRead)) :
    Option NamedQueue.EvaluationGrant × Array (SelectedIntent × Key) × EvaluationStatus ×
      Option (Terminal EvaluationOutcome × DurableEvaluator.Session ByteArray) :=
  match found with
  | none => (none, #[], ⟨.pending, some "Awaiting an evaluator grant"⟩, none)
  | some (winner, rows, result) =>
    let (evaluation, marker) := classifyEvaluation result
    (some winner, rows, evaluation, marker)

@[expose, reducible] def finishRun (accounts : Std.Mutex (Std.HashMap Scope AccountingCache))
    (recovery : Recovery) (receipt : DurableReceipt) (grant : Option NamedQueue.EvaluationGrant)
    (evaluation : EvaluationStatus)
    (marker : Option (Terminal EvaluationOutcome × DurableEvaluator.Session ByteArray))
    (observed : Option RunObservation) (selected : Array (SelectedIntent × Key))
    (pending : Array NamedPublication.Pending) (observer : Option NamedPublication.Observer) :
    IO (DurableService.Displayed receipt) := do
  let sharded := receipt.binding.producer.shards.isSome
  let evaluation := if sharded && evaluation.status == .pending then
    { evaluation with message := (observed.bind (·.message)).or evaluation.message }
  else evaluation
  let calcAccounting : IO DurableEvaluator.Accounting :=
    if sharded then
      pure (if evaluation.status == .succeeded || evaluation.status == .failed then .accounted
        else .pending evaluation.message)
    else match marker, observed.bind (·.reportConflict) with
      | some _, some message => pure (.rejected message)
      | some (terminal, session), none =>
        readAccounting accounts recovery receipt grant session terminal selected
      | none, message => pure (.pending message)
  let accounting ← calcAccounting
  -- All primary observations precede the separate page budget for diagnostics.
  let deadline := (← IO.monoMsNow) + 1000
  let builds ← pending.mapM fun row => row.finish deadline
  let builds ← match observer with
    | none => pure builds
    | some o => NamedPublication.enrich o.deadlineMs pending builds
  return displayRun receipt evaluation builds accounting (observed.bind (·.message))

@[expose, reducible] public def finalizePendingBuilds (receipt : DurableReceipt)
    (status : EvaluationStatus) (accounting : DurableEvaluator.Accounting)
    (observed : Option RunObservation) (pending : Array NamedPublication.Pending)
    (observer : Option NamedPublication.Observer) : IO (DurableService.Displayed receipt) := do
  let deadline := (← IO.monoMsNow) + 1000
  let builds ← pending.mapM fun row => row.finish deadline
  let builds ← match observer with
    | none => pure builds
    | some o => NamedPublication.enrich o.deadlineMs pending builds
  return displayRun receipt status builds accounting (observed.bind (·.message))

@[expose, reducible] def finishAbandoned (receipt : DurableReceipt)
    (abandonedStatus : EvaluationStatus) (observed : Option RunObservation)
    (pending : Array NamedPublication.Pending) (observer : Option NamedPublication.Observer) :
    IO (DurableService.Displayed receipt) :=
  finalizePendingBuilds receipt abandonedStatus .accounted observed pending observer

@[expose, reducible] public def readScheduledRunWith (routes : Array RemoteEvaluator)
    (reconstructionBytes : Nat) (scheduled : NamedQueue.Gateway)
    (observer : Option NamedPublication.Observer)
    (accounts : Std.Mutex (Std.HashMap Scope AccountingCache)) (recovery : Recovery)
    (observed : Option RunObservation) (receipt : DurableReceipt)
    (fallbackOnError : Bool) : IO (DurableService.Displayed receipt) := do
  let found ← if fallbackOnError then
    RemoteEvaluator.inspectAttempt routes scheduled.evaluation
      scheduled.evaluationAttempt receipt reconstructionBytes scheduled.evaluationSource
  else
    RemoteEvaluator.inspect routes scheduled.evaluation receipt reconstructionBytes
  let (grant, selected, evaluation, marker) ← pure (classifyScheduled found)
  let started ← IO.monoMsNow
  let pending ← selected.mapM fun (intent, key) =>
    scheduledBuild scheduled observer started intent key (grant.map (receipt, ·))
  if let some abandonedStatus ← scheduled.abandonedEvaluation receipt then
    return ← finishAbandoned receipt abandonedStatus observed pending observer
  if fallbackOnError then
    if let some (_, _, .error _) := found then
      if let some settledStatus ← scheduled.settledEvaluation receipt then
        return ← finalizePendingBuilds receipt settledStatus
          (.pending (some "Evaluator journal offline; terminal status read from evaluator ledger"))
          observed pending observer
  finishRun accounts recovery receipt grant evaluation marker observed selected pending observer

@[expose, reducible] def readScheduledRun (routes : Array RemoteEvaluator) (reconstructionBytes : Nat)
    (scheduled : NamedQueue.Gateway) (observer : Option NamedPublication.Observer)
    (accounts : Std.Mutex (Std.HashMap Scope AccountingCache)) (recovery : Recovery)
    (observed : Option RunObservation) (receipt : DurableReceipt) :
    IO (DurableService.Displayed receipt) :=
  readScheduledRunWith routes reconstructionBytes scheduled observer accounts recovery observed receipt false

@[expose, reducible] def readScheduledRunAttempt (routes : Array RemoteEvaluator)
    (reconstructionBytes : Nat) (scheduled : NamedQueue.Gateway)
    (observer : Option NamedPublication.Observer)
    (accounts : Std.Mutex (Std.HashMap Scope AccountingCache)) (recovery : Recovery)
    (observed : Option RunObservation) (receipt : DurableReceipt) :
    IO (DurableService.Displayed receipt) :=
  readScheduledRunWith routes reconstructionBytes scheduled observer accounts recovery observed receipt true

@[expose, reducible] def readUnscheduledPending (service : RemoteService)
    (observed : Option RunObservation) (receipt : DurableReceipt)
    (selected : Array (SelectedIntent × Key)) (started : Nat)
    (grant : Option NamedQueue.EvaluationGrant) : IO (Array NamedPublication.Pending) :=
  match service.stores.reservedPublication with
  | none => match service.scheduled, service.stores.worker with
    | none, some worker => do
      let rows ← selected.mapM (readNative worker observed)
      let withheld ← NativeFamily.unavailable worker.destination receipt.binding.selections rows
      pure (rows.map fun row => { finish := fun _ => pure (NativeFamily.display withheld row.build) })
    | _, _ => selected.mapM fun (intent, key) =>
      service.readBuild observed started intent key (grant.map (receipt, ·))
  | some reserved => do
    let (_, store) ← service.dispatcher
    let requests ← selected.mapM fun (intent, key) => do
      let evidence ← WorkEvidence.decode intent
      let localWork := observed.bind (fun run => run.builds[buildKey key]?)
      return ({
        key, work := sharedWork store intent evidence, outputs := evidence.outputs
        active := localWork.any (·.active), cached := localWork.bind (·.result) } : Publication.Request)
    let builds ← reserved.destination.readSelected reserved.pool receipt.binding.selections requests
    pure (builds.map fun build => { finish := fun _ => pure build })

@[expose] public def RemoteService.readRun (service : RemoteService) (receipt : DurableReceipt) :
    IO (DurableService.Displayed receipt) := do
  let observed ← service.observations.atomically do
    return ((← get)[receipt.scope]?).filter (·.attempt == receipt.attempt)
  match service.scheduled, service.stores.reservedPublication with
  | some scheduled, none =>
    let routes := service.remote.evaluator.toList.toArray ++ service.remote.retainedEvaluators
    readScheduledRun routes service.remote.reconstructionBytes scheduled service.namedPublication
      service.accounting service.recovery observed receipt
  | _, _ =>
    let (grant, selected, evaluation, marker) ← match service.scheduled with
      | none => do
        let (evaluation, marker) ← service.evaluation receipt
        let selected := (← service.stores.intents.observe).filter (·.1.origin.attempt == receipt.attempt)
        pure (none, selected, evaluation, marker)
      | some scheduled =>
        let routes := service.remote.evaluator.toList.toArray ++ service.remote.retainedEvaluators
        let found ← RemoteEvaluator.inspect routes scheduled.evaluation receipt service.remote.reconstructionBytes
        pure (classifyScheduled found)
    let started ← IO.monoMsNow
    let pending ← readUnscheduledPending service observed receipt selected started grant
    if let some scheduled := service.scheduled then
      if let some abandonedStatus ← scheduled.abandonedEvaluation receipt then
        return ← finishAbandoned receipt abandonedStatus observed pending service.namedPublication
    finishRun service.accounting service.recovery receipt grant evaluation marker observed selected
      pending (service.scheduled.bind fun _ => service.namedPublication)

-- A retained run link allows an explicit detail read without probing
-- every worker or evaluator to serve the overview.

def RemoteService.steps (service : RemoteService) : IO (Array StepSummary) := do
  return (← service.list).map Summary.registrationSteps

def RemoteService.read (service : RemoteService) : String → String → IO (Option Detail) :=
  -- Only the historical run route requests a receiver observation.
  service.durable.readDetail service.targets service.withoutNamedPublication.readRun

end Hydra.Web.Jobsets

end
