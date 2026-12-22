module

public import HydraRegistry.EvaluationWork
public import HydraQueue.ReportMaterialization.Core
public import HydraWeb.Jobsets.Durable

/-! Start, stream, and replay one evaluation issued by the durable jobset
registry. A resolver attaches to the exact receipt. The provider owns the
typed journal interpretation and any launch or settlement policy. -/

namespace Hydra.Web.Jobsets

open Hydra.Controller
open Hydra.Controller.ReportMaterialization.Core
open Hydra.Evaluator.Journal (Attempt Reader Terminal)
open Hydra.Realization.Registration (Intent)

open Hydra.Evaluator

/-- The terminal producer observation exposed by this jobset workflow. -/
public inductive EvaluationOutcome where
  | succeeded
  | refused (diagnostic : String)
  | failed (diagnostic : String)
  deriving DecidableEq, BEq, Repr

/-- Observations of the authoritative journal for a previously registered invocation. -/
public inductive DurableEvaluation where
  | registered
  | boundOpen
  | sealed (terminal : Terminal EvaluationOutcome)

/-- An evaluator's operations for the same exact retained jobset receipt.
The I/O actions may fail or return an uncertain acknowledgement. Only the
reader supplies report contents and the producer's outcome. -/
public structure DurableEvaluator (Event Job Diagnostic Observation Evidence : Type) where
  /-- Expected immutable binding from the receipt, independently of read replies. -/
  source : ByteArray
  /-- Read committed events and the counted terminal marker for the retained attempt. -/
  reader : Reader ByteArray Event EvaluationOutcome
  /-- Recover the segmented name and its job or diagnostic from a journal event. -/
  interpret : Event → List String × Except Diagnostic Job
  /-- Compare answers at one name. Equal observations must justify the same work. -/
  observeJob : Job → Observation
  /-- Names available to the receipt's output selection policy. -/
  outputs : Job → Array String
  /-- Supply the registration evidence for a selected output of the first accepted report. -/
  evidence : AcceptedReport Nat String (Array String) Job → String → Evidence
  /-- Start or recover admission of this exact attempt. -/
  start : IO Unit
  /-- Validate any deployment admission required to consume an already-open attempt. -/
  checkOpen : IO Unit := pure ()
  /-- Reconcile the observed terminal marker with deployment admission, if needed. -/
  confirmTerminal : IO Unit := pure ()

namespace DurableEvaluator

variable {Event Job Diagnostic Observation Evidence : Type}

public abbrev Register (Evidence : Type) := RealizationHandoff.Registry Attempt (List String) String Evidence

public abbrev OnReceipt (Evidence : Type) :=
  Intent Attempt (List String) String Evidence → Hydra.Completion.Key → IO Unit

/-- The result of replaying a journal against recorded selections. -/
public inductive Accounting where
  | pending (diagnostic : Option String := none) (retry : Bool := false)
  | rejected (diagnostic : String)
  | accounted

public def reportConflictMessage (ordinal : Nat) (name : List String) : String :=
  s!"Conflicting evaluation report at ordinal {ordinal} for {repr name}"

/-- Operations attached to one committed receipt. The constructor retains the
provider's typed events internally, including exact event comparison on replay. -/
public structure Session (Evidence : Type) where
  private mk ::
  receipt : DurableReceipt
  source : ByteArray
  observe : IO (Except Remote.Error DurableEvaluation)
  coordinate : Register Evidence → Nat → Remote.Polling → OnReceipt Evidence →
    IO (Except ReadError (Terminal EvaluationOutcome))
  account : Register Evidence → Nat → Terminal EvaluationOutcome → Nat → IO Accounting

/-- Resolve against the trusted owner of the receipt, including on restart.
`available` can rule out a receipt outside the configured authority scope. -/
public structure Resolver (Evidence : Type) where
  available : DurableReceipt → Bool
  connect : DurableReceipt → IO (Session Evidence)

/-- Attach to a retained run without modifying its trigger or requesting launch. -/
public def Resolver.open (resolver : Resolver Evidence) (receipt : DurableReceipt) : IO (Session Evidence) := do
  unless resolver.available receipt do throw (IO.userError "The retained evaluator authority is unavailable")
  let attached ← resolver.connect receipt
  unless attached.receipt == receipt && attached.source == receipt.binding.producer.reportSource do
    throw (IO.userError "The evaluator session differs from the retained receipt or input")
  return attached

/-- Attach to a retained run using an explicit expected report source when observing
a successor attempt (`assignment > 0`). When `expectedSource` is `none`, this matches `open`. -/
public def Resolver.openAt (resolver : Resolver Evidence) (receipt : DurableReceipt)
    (expectedSource : Option ByteArray := none) : IO (Session Evidence) := do
  unless resolver.available receipt do throw (IO.userError "The retained evaluator authority is unavailable")
  let attached ← resolver.connect receipt
  unless attached.receipt == receipt &&
      attached.source == expectedSource.getD receipt.binding.producer.reportSource do
    throw (IO.userError "The evaluator session differs from the retained receipt or input")
  return attached

/-- Route by retained ownership. Missing and overlapping claims both refuse
the receipt before any connection is opened. There is no fallback to a
different evaluator after a failed connection. -/
public def Resolver.combine (providers : Array (Resolver Evidence)) : Resolver Evidence where
  available := fun receipt => (providers.filter (·.available receipt)).size == 1
  connect := fun receipt => do
    let #[provider] := providers.filter (·.available receipt)
      | throw (IO.userError "Expected exactly one owner of the retained evaluator receipt")
    provider.connect receipt

private abbrev Checkpoint (Event Job Diagnostic : Type) :=
  State ByteArray Nat String (Array String) Event Job Diagnostic EvaluationOutcome

private abbrev AppliedPage (Event Job Diagnostic Evidence : Type) :=
  Progress ByteArray Nat String (Array String) Event Job Diagnostic EvaluationOutcome String Evidence

/-- Reconstruct the original input and restart report accounting at ordinal zero. -/
private def initial (run : DurableReceipt) (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence) :
    Checkpoint Event Job Diagnostic :=
  let source : Invocation := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
  State.initial run.attempt source (fun _ => evaluator.source)

/-- Observe a bound producer. A mismatched source or I/O failure cannot stand
in for an absent attempt or terminal observation. -/
private def observe [DecidableEq Event] (run : DurableReceipt)
    (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence) :
    IO (Except Remote.Error DurableEvaluation) := ExceptT.run do
  match ← ExceptT.lift (EvaluationWork.observe evaluator.reader ⟨run.attempt, evaluator.source⟩) with
  | .error .unknownAttempt => return .registered
  | .error cause => throw cause
  | .ok .pending => return .boundOpen
  | .ok (.sealed evidence) => return .sealed evidence.terminal

/-- Apply the exact report and output-selection policy for the retained receipt. -/
private def applyPage [DecidableEq Event] [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (run : DurableReceipt) (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence)
    (checkpoint : Checkpoint Event Job Diagnostic) (registry : Register Evidence) (limit : Nat)
    (onReceipt : OnReceipt Evidence := fun _ _ => pure ()) :
    IO (Except ReadError (AppliedPage Event Job Diagnostic Evidence)) := do
  let progress ← ReportMaterialization.Core.stepBatch
    evaluator.reader evaluator.interpret evaluator.observeJob registry checkpoint limit
    (fun report => run.selectedOutputs report.name (evaluator.outputs report.job))
    evaluator.evidence onReceipt
  return progress.mapError .materialization

/-- Attach launch and settlement to report consumption. Confirm each durable
selection as soon as it registers, including while the evaluator stays open. -/
private def coordinate [DecidableEq Event] [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (run : DurableReceipt) (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence)
    (registry : Register Evidence) (limit : Nat) (polling : Remote.Polling) (onReceipt : OnReceipt Evidence) :
    IO (Except ReadError (Terminal EvaluationOutcome)) := ExceptT.run do
  let closedAtStart ← match ← ExceptT.lift (observe run evaluator) with
    | .ok .registered =>
      if ← polling.cancelled then throw (.polling .cancelled)
      evaluator.start
      pure false
    | .ok .boundOpen =>
      evaluator.checkOpen
      pure false
    | .ok (.sealed _) =>
      evaluator.confirmTerminal
      pure true
    | .error cause => throw (.polling cause)
  let (checkpoint, consumed) ← consume (initial run evaluator)
    (fun state => applyPage run evaluator state registry limit onReceipt) polling
  let settlement ← (unless closedAtStart do evaluator.confirmTerminal).toBaseIO
  let _ ← ExceptT.mk (pure consumed)
  ExceptT.lift (IO.ofExcept settlement)
  let some marker := checkpoint.cursor.terminal
    | ExceptT.lift (throw (IO.userError "No producer marker after accounting for the complete report prefix"))
  return marker

private def accountFrom [DecidableEq Event] [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (run : DurableReceipt) (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence)
    (registry : Register Evidence) (limit : Nat) (marker : Terminal EvaluationOutcome) (registered : Nat)
    (initialState : Checkpoint Event Job Diagnostic) : IO Accounting := do
  let mut checkpoint := initialState
  let mut matched := 0
  repeat
    if ← IO.checkCanceled then return .pending (some "Report accounting was interrupted") true
    let result ← (applyPage run evaluator checkpoint registry limit).toBaseIO
    let page ← match result with
      | .error cause => return .pending (some s!"Cannot account for the evaluator reports: {cause}") true
      | .ok (.error (.materialization (.conflictingReport ordinal name))) =>
        return .rejected (reportConflictMessage ordinal name)
      | .ok (.error (.materialization (.registrationIO _ cause))) => return .pending (some cause.toString)
      | .ok (.error (.materialization (.remote _))) =>
        return .pending (some "The retained evaluator reports could not be accounted for") true
      | .ok (.error _) => return .pending (some "The retained evaluator reports could not be accounted for")
      | .ok (.ok page) => pure page
    matched := matched + page.registrations.size
    if let some outcome := page.state.cursor.outcome then
      if page.state.cursor.next == marker.reportCount && outcome == marker.outcome && matched == registered then
        return .accounted
      return .pending (some "The retained report seal or work registrations changed during observation") true
    if page.state.cursor.next <= checkpoint.cursor.next || marker.reportCount < page.state.cursor.next then
      return .pending (some "The evaluator journal has not supplied its complete sealed prefix") true
    checkpoint := page.state

private def account [DecidableEq Event] [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (run : DurableReceipt) (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence)
    (registry : Register Evidence) (limit : Nat) (marker : Terminal EvaluationOutcome) (registered : Nat) :
    IO Accounting :=
  accountFrom run evaluator registry limit marker registered (initial run evaluator)

private def initialAt (target : Attempt) (run : DurableReceipt)
    (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence) :
    Checkpoint Event Job Diagnostic :=
  let source : Invocation := ⟨target.invocation.toNat, run.binding.source, run.binding.arguments⟩
  State.initial target source (fun _ => evaluator.source)

private def observeAt [DecidableEq Event] (target : Attempt)
    (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence) :
    IO (Except Remote.Error DurableEvaluation) := ExceptT.run do
  match ← ExceptT.lift (EvaluationWork.observe evaluator.reader ⟨target, evaluator.source⟩) with
  | .error .unknownAttempt => return .registered
  | .error cause => throw cause
  | .ok .pending => return .boundOpen
  | .ok (.sealed evidence) => return .sealed evidence.terminal

private def coordinateAt [DecidableEq Event] [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (target : Attempt) (run : DurableReceipt) (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence)
    (registry : Register Evidence) (limit : Nat) (polling : Remote.Polling) (onReceipt : OnReceipt Evidence) :
    IO (Except ReadError (Terminal EvaluationOutcome)) := ExceptT.run do
  let closedAtStart ← match ← ExceptT.lift (observeAt target evaluator) with
    | .ok .registered =>
      if ← polling.cancelled then throw (.polling .cancelled)
      evaluator.start
      pure false
    | .ok .boundOpen =>
      evaluator.checkOpen
      pure false
    | .ok (.sealed _) =>
      evaluator.confirmTerminal
      pure true
    | .error cause => throw (.polling cause)
  let (checkpoint, consumed) ← consume (initialAt target run evaluator)
    (fun state => applyPage run evaluator state registry limit onReceipt) polling
  let settlement ← (unless closedAtStart do evaluator.confirmTerminal).toBaseIO
  let _ ← ExceptT.mk (pure consumed)
  ExceptT.lift (IO.ofExcept settlement)
  let some marker := checkpoint.cursor.terminal
    | ExceptT.lift (throw (IO.userError "No producer marker after accounting for the complete report prefix"))
  return marker

private def accountAt [DecidableEq Event] [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (target : Attempt) (run : DurableReceipt) (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence)
    (registry : Register Evidence) (limit : Nat) (marker : Terminal EvaluationOutcome) (registered : Nat) :
    IO Accounting :=
  accountFrom run evaluator registry limit marker registered (initialAt target run evaluator)

/-- Bind a typed evaluator, including its exact report identity and original-evidence
projection, to the same durable jobset receipt used for launch and replay. -/
public def session [DecidableEq Event] [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (run : DurableReceipt) (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence) : Session Evidence :=
  ⟨run, evaluator.source, observe run evaluator, coordinate run evaluator, account run evaluator⟩

/-- Bind a typed evaluator at an explicit successor attempt while keeping the
original durable jobset receipt identity for registration and status display. -/
public def sessionAt [DecidableEq Event] [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (run : DurableReceipt) (target : Attempt)
    (evaluator : DurableEvaluator Event Job Diagnostic Observation Evidence) : Session Evidence :=
  ⟨run, evaluator.source, observeAt target evaluator, coordinateAt target run evaluator,
    accountAt target run evaluator⟩

end DurableEvaluator

open Hydra.Jobset
open DurableEvaluator (Accounting)

/-- Historical status for the original selections. A contradictory inventory
cannot establish success. A missing admission after accounting for a sealed
journal is conclusive. Publication and live availability are separate reads. -/
public def verdict (selections : Array Selection) (evaluation : EvaluationStatus)
    (builds : Array Build) (accounting : Accounting) : Status × Option String :=
  let unfinished := builds.any fun build => build.status == .pending || build.status == .running
  match accounting with
  | .pending diagnostic _ => (.pending, diagnostic)
  | .rejected diagnostic => (if unfinished then .pending else .failed, some diagnostic)
  | .accounted =>
    if evaluation.status == .succeeded && builds.all (·.status == .succeeded) &&
        exactSelections selections builds then (.succeeded, none)
    else if evaluation.status == .succeeded && builds.any (·.status == .cancelled) &&
        builds.all (fun b => b.status == .succeeded || b.status == .cancelled) &&
        exactSelections selections builds then (.cancelled, none)
    else
      let missing := builds.size < selections.size
      let failed := evaluation.status == .failed || builds.any (·.status == .failed)
      let status := if unfinished then Status.pending else if failed || missing then .failed else .pending
      let diagnostic := if missing then some "Some selected outputs have no accepted admission"
        else if !failed && !unfinished then some "Cannot confirm the registered selections and their outcomes"
        else none
      (status, diagnostic)

/-- Attach the verdict to the registered invocation and its original source. -/
public def displayRun (receipt : DurableReceipt) (evaluation : EvaluationStatus)
    (builds : Array Build) (accounting : Accounting) (message : Option String) :
    DurableService.Displayed receipt :=
  let (status, diagnostic) := verdict receipt.binding.selections evaluation builds accounting
  ⟨{ id := receipt.attempt.invocation.toNat, source := receipt.binding.source,
      status, evaluation, builds, message := diagnostic.or message }, rfl, rfl⟩

end Hydra.Web.Jobsets
