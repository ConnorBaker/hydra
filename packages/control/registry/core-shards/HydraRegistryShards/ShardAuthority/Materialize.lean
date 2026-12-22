module

public import HydraEvaluationShards.ParallelEvaluation
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraEvaluationShards.ShardAuthority.JournalBinding
public import HydraEvaluationShards.ShardAuthority.Registry
public import HydraEvaluation.IetsJournal.Reader
import HydraFoundation.Hex

/-!
# Materialization of accepted shard reports

One committed positive report can admit realization requests while other
reports are still being produced. The parent names each selection and the
first accepted producer supplies its immutable evidence.
-/

namespace Hydra.Controller.ShardAuthority.Materialize

open Lean
open Hydra.Controller
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Realization.Registration (Intent Result)

/-- The logical evaluation attempt owns the realization selections of all
its authorized producers. -/
public def parentId (attempt : Attempt) : String :=
  (toJson (attempt.invocation, attempt.number)).compress

/-- Bind the source spelling, exact snapshot, and evaluation context of the
parent request. The controller is responsible for authenticating this binding
before placing work. -/
public def parentInput (input : ParallelEvaluation.Input) : String :=
  let snapshot := Hex.encode input.snapshot
  let context := Hex.encode input.context
  if let some limit := input.inventoryRowLimit then
    (toJson (input.source, snapshot, context, input.operation.map Hex.encode, "branchInventory-v1", limit)).compress
  else match input.operation with
  | none => (toJson (input.source, snapshot, context)).compress
  | some operation => (toJson (input.source, snapshot, context, Hex.encode operation)).compress

/-- The immutable shard authority record for the accepted parent. -/
public def parentFor (attempt : Attempt) (input : ParallelEvaluation.Input) (root : Ledger.Obligation) :
    Ledger.Parent :=
  ⟨parentId attempt, parentInput input, root⟩

/-- The exact producer namespace, attempt, origin store, and evaluator
binding. A worker name can be reused across distinct producer journals. -/
public abbrev JournalIdentity := JournalBinding.Identity

/-- Encode the producer assigned to a scope. The full evaluator binding
includes the source, context, selected partition, and effective profile. -/
public def workerIdentity (origin : ParallelEvaluation.Attribution) : String :=
  (JournalBinding.Identity.ofAttempt origin.authority origin.attempt origin.originStore origin.binding).worker

/-- Find the exact producer and artifact origin retained with a citation. -/
public def Report.producer (report : Ledger.Report) : Except String JournalIdentity :=
  JournalBinding.Identity.parse report.assignment.worker

/-- Canonical positive fact. Object fields give outputs name-based identity,
including the distinction between a known path and an unknown path. -/
public def positiveFact (job : Iets.Job) : String :=
  (Json.mkObj [
    ("drvPath", toJson job.drvPath),
    ("outputs", Json.mkObj (job.outputs.toList.map fun (name, path) => (name, toJson path)))
  ]).compress

/-- Interpret each positive job identically during streaming and terminal replay. -/
public def positiveProjection (report : Iets.Report) : Option (List String × String) :=
  report.result.toOption.map fun job => (report.name, positiveFact job)

/-- Interpret a canonical positive fact for selection or realization. -/
public def Report.job (report : Ledger.Report) : Except String Iets.Job := do
  let fact ← (← Json.parse report.fact).getObj?
  let record := Json.mkObj (("attrPath", toJson report.name) :: fact.toList)
  let .ok job := (← Iets.decodeReport record).result | throw "expected an accepted positive report"
  unless positiveFact job == report.fact do throw "noncanonical positive fact"
  return job

/-- The scheduled operation names the parent, segmented job name, and whole
selected request. Ordinal, assignment, and store belong to its first citation. -/
public abbrev SelectedIntent := Intent Attempt (List String) String ByteArray

public def intentFor (parentAttempt : Attempt) (canonical : Ledger.Report) (selection : String) :
    Except String SelectedIntent := do
  unless canonical.parent.id == parentId parentAttempt do
    throw "accepted report belongs to a different parent attempt"
  return ⟨⟨parentAttempt, canonical.name, selection⟩, canonical.ordinal, (toJson canonical).compress.toUTF8⟩

/-- Recover the first citation stored with a shard realization request. -/
public def SelectedIntent.report? (intent : SelectedIntent) : Except String Ledger.Report := do
  let some text := String.fromUTF8? intent.evidence | throw "report citation is not UTF-8"
  let report : Ledger.Report ← Json.parse text >>= fromJson?
  let reconstructed ← intentFor intent.origin.attempt report intent.origin.selection
  unless reconstructed = intent do throw "retained citation does not match the realization intent"
  return report

/-- A provisioned journal and the policy assigning job names to its original
obligation. The lookup supplying these must bind the exact assigned journal
to the stated scope and epoch. Provisioning attests the effective evaluation
context, source contents, and origin store of the worker. -/
public structure ReportReader where
  input : ParallelEvaluation.Input
  origin : ParallelEvaluation.Attribution
  owns : Ledger.Obligation → List String → Bool
  reader : Journal.Reader ByteArray ParallelEvaluation.Row IetsJournal.TerminalOutcome

/-- Check that the provisioned route names this exact parent and journal. -/
public def ReportReader.matches (journal : ReportReader) (parent : Ledger.Parent)
    (assignment : Ledger.Assignment) : Bool :=
  let origin := journal.origin
  journal.input.invocation == parent.id && origin.invocation == parent.id &&
    parentInput journal.input == parent.input && origin.snapshot == journal.input.snapshot &&
    origin.context == journal.input.context && workerIdentity origin == assignment.worker

/-- Verify the committed report at the cited ordinal before accepting a fresh
submission. An unavailable row leaves verification uncertain. The registry
performs the current epoch comparison with the eventual write. -/
public def checkReport (resolve : Ledger.Parent → Ledger.Obligation → Ledger.Assignment →
    IO (Option ReportReader)) : Ledger.CheckReport := fun obligation report => do
  let some journal ← resolve report.parent obligation report.assignment | return false
  let origin := journal.origin
  unless obligation.id == report.shard && journal.matches report.parent report.assignment &&
      journal.owns obligation report.name do
    return false
  let .page page ← journal.reader.readPage origin.attempt report.ordinal 1
    | throw (IO.userError "cited evaluator journal row is unavailable")
  unless page.attempt == origin.attempt && page.source == origin.binding && page.start == report.ordinal do
    return false
  if page.terminal.any (fun terminal => terminal.reportCount ≤ report.ordinal) then return false
  let #[row] := page.reports | throw (IO.userError "expected one committed evaluator journal row")
  return row.ordinal == report.ordinal &&
    (row.report.report?.bind (positiveProjection ∘ Prod.fst)) == some (report.name, report.fact)

/-- Durable policy selects the whole realization request for each committed
job, including any requested outputs, destination, and verification policy.
Both online handling and recovery use the same configured policy. -/
public abbrev Select := List String → Iets.Job → Array String

public abbrev RegistrationRegistry := RealizationHandoff.Registry Attempt (List String) String ByteArray

/-- Registration attempts preserve an uncertain reply alongside the intent
that can be retried. -/
public structure Materialized where
  canonical : Ledger.Report
  registrations : Except String (Array (SelectedIntent × Except IO.Error Result))

private def register (realizations : RegistrationRegistry) (parentAttempt : Attempt)
    (select : Select) (canonical : Ledger.Report) : IO Materialized := do
  let intents : Except String (Array SelectedIntent) := do
    let job ← Report.job canonical
    (select canonical.name job).mapM (intentFor parentAttempt canonical)
  match intents with
  | .error message => return ⟨canonical, .error message⟩
  | .ok intents =>
    if intents.isEmpty then
      return ⟨canonical, .ok #[]⟩
    match ← (realizations.ensureBatch intents).toBaseIO with
    | .ok results =>
      if results.size == intents.size then
        return ⟨canonical, .ok (intents.zip (results.map .ok))⟩
      else
        let registrations ← intents.mapM fun intent => do
          return (intent, ← (realizations.ensure intent).toBaseIO)
        return ⟨canonical, .ok registrations⟩
    | .error _ =>
      let registrations ← intents.mapM fun intent => do
        return (intent, ← (realizations.ensure intent).toBaseIO)
      return ⟨canonical, .ok registrations⟩

/-- Rejected or invalid live input. Durable materialization is recoverable
after I/O failures raised while accepting or reconciling a report. -/
public inductive Failure where
  | mismatchedBinding
  | invalidEvent
  | unauthorized
  | conflict
  deriving DecidableEq, Repr

public inductive Observation where
  | diagnostic (diagnostic : Iets.Diagnostic)
  | accepted (result : Materialized)

/-- Accept a positive event at the current assignment and register selected
realizations from the authority's canonical citation. A diagnostic is returned
as an observation. Parent coverage has its own certificate and authority. -/
public def accept (authority : Ledger.Registry) (realizations : RegistrationRegistry) (select : Select)
    (parentAttempt : Attempt) (input : ParallelEvaluation.Input) (root : Ledger.Obligation)
    (shard : String) (assignment : Ledger.Assignment) (event : ParallelEvaluation.Event) :
    IO (Except Failure Observation) := ExceptT.run do
  let parent := parentFor parentAttempt input root
  let origin := event.origin
  unless input.invocation == parent.id && origin.invocation == parent.id && origin.snapshot == input.snapshot &&
      origin.context == input.context && workerIdentity origin == assignment.worker do
    throw .mismatchedBinding
  unless Iets.parseLine event.original = .ok event.report do throw .invalidEvent
  match event.report.result with
  | .error diagnostic => return .diagnostic diagnostic
  | .ok job =>
    let report : Ledger.Report := ⟨parent, shard, assignment, event.ordinal, event.report.name, positiveFact job⟩
    match ← authority.acceptReport report with
    | .unauthorized => throw .unauthorized
    | .conflict => throw .conflict
    | .recorded canonical | .replayed canonical =>
      return .accepted (← register realizations parentAttempt select canonical)

/-- Rebuild realization registrations from the parent's retained positives.
Recovery needs neither a live producer nor a parent coverage certificate. -/
public def reconcile (authority : Ledger.Registry) (realizations : RegistrationRegistry) (select : Select)
    (parentAttempt : Attempt) : IO (Option (Array Materialized)) := do
  let some reports ← authority.reports (parentId parentAttempt) | return none
  return some (← reports.mapM (register realizations parentAttempt select))

end Hydra.Controller.ShardAuthority.Materialize
