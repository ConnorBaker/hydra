module

public import Hydra.Controller.RemoteEvaluationWork.NamedCapacity
import Hydra.Agent.LaunchDescriptor
import Hydra.Completion.Sql
import Hydra.Controller.DurableQueue.Capacity
import Hydra.Controller.DurableQueue.SQLiteCursor
import Hydra.Controller.DurableQueue.SQLiteIdentity
import Hydra.Controller.NamedEvaluationMaterialization.SQLite
import Hydra.Controller.ReportMaterialization
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Evaluator.DerivationEvidence
import Hydra.Controller.SQLiteJobsetRunRegistry

/-! Materialize selected positive answers in a headless evaluation stream.
The report cursor and its durable receipts are independent of physical
reservation release. The realization registry owns the resulting intent. -/

namespace Hydra.Controller.NamedEvaluationMaterialization

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Charge Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)
open Lean (FromJson Json ToJson toJson)

/-- A configured alternative for a selected realization. -/
public structure Placement where
  /-- Stable identifier within this realization request. -/
  id : String
  /-- The eligible worker named to the planner. -/
  worker : String
  /-- The trusted operation identity for attaching this placement. -/
  operation : UInt64
  /-- The authorized claimant. -/
  claimant : UInt64
  /-- The worker profile that interprets this exact realization. -/
  profile : String
  /-- The target store configured for this placement. -/
  targetStore : String
  /-- The placement's exact named demand. -/
  demand : Array Charge
  deriving FromJson, ToJson

/-- Select one output at an exact segmented name in a provisioned stream. -/
public structure Rule where
  /-- The stable evaluator journal authority. -/
  authority : String
  /-- The attributed evaluator profile. -/
  profile : String
  /-- The segmented name selected in the evaluation. -/
  name : List String
  /-- The named output sought in its positive report. -/
  output : String
  /-- The provisioned artifact origin of this evaluator. -/
  originStore : String
  /-- The absolute logical store directory used by the reported derivation. -/
  storeDir : String := "/nix/store"
  /-- Immutable eligible workers, in order of preference. -/
  placements : Array Placement
  deriving FromJson, ToJson

/-- The fixed selection rule and one reader-side page bound. -/
public structure Config where
  /-- Select only these named outputs in matching evaluator streams. -/
  selections : Array Rule
  /-- Maximum number of journal reports considered per evaluation visit. -/
  reportPage : Option Nat := none
  deriving FromJson

private abbrev Registry := RealizationHandoff.Registry Attempt (List String) String ByteArray
private abbrev Accepted := ReportMaterialization.AcceptedReport GrantCall ByteArray String

private def validStore (value : String) : Bool :=
  !value.trimAscii.isEmpty && !value.startsWith "-" && !value.startsWith "ssh://" &&
    !value.startsWith "ssh-ng://"

private def rulesFor (rules : Array Rule) (work : Descriptor) : Array Rule :=
  rules.filter fun rule => rule.authority == work.authority && rule.profile == work.profile

private def encodeOffer (limits : Array Limit) (rule : Rule) (job : Iets.Job)
    (placement : Placement) : Except String Json := do
  let selected ← DerivationEvidence.request rule.storeDir job rule.output
  let work ← Hydra.Agent.LaunchDescriptor.encode {
    profile := placement.profile
    derivationPath := job.drvPath
    outputName := rule.output
    outputPath := selected.reportedPath
    storeDir := some rule.storeDir
    originStore := some rule.originStore
    targetStore := some placement.targetStore }
  let offer := Json.mkObj [("id", toJson placement.id), ("worker", toJson placement.worker),
    ("operation", toJson (toString placement.operation)), ("claimant", toJson (toString placement.claimant)),
    ("descriptor", toJson work), ("demand", toJson placement.demand)]
  discard <| (DurableQueue.Capacity.Mode.named limits).descriptor offer
  return offer

private def validation (limits : Array Limit) (config : Config) : Except String Unit := do
  let identities := config.selections.toList.map fun rule =>
    (rule.authority, rule.profile, rule.name, rule.output)
  unless !identities.isEmpty && identities.eraseDups.length == identities.length do
    throw "configure distinct, nonempty headless report selections"
  let reportPage := config.reportPage.getD 32
  unless 0 < reportPage && reportPage ≤ 256 do
    throw "headless reportPage must be in 1 through 256"
  for rule in config.selections do
    unless !rule.authority.trimAscii.isEmpty && Profiles.validKey rule.profile &&
        validStore rule.originStore && !rule.placements.isEmpty do
      throw "headless report selection requires an authority, profile, provisioned origin, and placements"
    let ids := rule.placements.toList.map (·.id)
    let operations := rule.placements.toList.map (·.operation)
    unless ids.eraseDups.length == ids.length && operations.eraseDups.length == operations.length do
      throw "headless report placements require distinct ids and operations"
    let job : Iets.Job := ⟨(System.FilePath.mk rule.storeDir / "selection.drv").toString,
      #[(rule.output, none)]⟩
    for placement in rule.placements do
      unless !placement.id.trimAscii.isEmpty && !placement.worker.trimAscii.isEmpty &&
          validStore placement.targetStore do
        throw "headless report placements require a named worker and provisioned target"
      discard <| encodeOffer limits rule job placement

private def evidence (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (report : Accepted) (selection : String) : Except String ByteArray := do
  let some rule := rules.find? (fun rule => rule.name == report.name && rule.output == selection)
    | throw "the selected output has no retained placement rule"
  let placements ← rule.placements.mapM (encodeOffer limits rule report.job)
  let reference := Json.mkObj [
    ("authority", toJson report.source.provenance),
    ("invocation", toJson (toString report.attempt.invocation)),
    ("attempt", toJson (toString report.attempt.number)),
    ("binding", toJson (Sql.encodeBlob report.source.effectiveInputs)),
    ("operation", toJson (toString grant.call.operation)),
    ("assignment", toJson (toString grant.assignment)),
    ("ordinal", toJson (toString report.ordinal)),
    ("name", toJson report.name), ("output", toJson selection),
    ("derivation", toJson report.job.drvPath), ("outputs", toJson report.job.outputs),
    ("originStore", toJson rule.originStore)]
  return (Json.mkObj [("headlessReport", reference), ("placements", toJson placements)]).compress.toUTF8

private def attributedRegistry (registry : Registry) (parent producer : Attempt) :
    RealizationHandoff.Registry Attempt (List String) String (Except String ByteArray) where
  ensure := fun intent => do
    unless intent.origin.attempt == producer do throw (IO.userError "the report belongs to another producer")
    registry.ensure ⟨{ intent.origin with attempt := parent }, intent.ordinal, ← IO.ofExcept intent.evidence⟩
  observe := do
    return (← registry.observe).filterMap fun (intent, key) =>
      if intent.origin.attempt == parent then
        some (⟨{ intent.origin with attempt := producer }, intent.ordinal, .ok intent.evidence⟩, key)
      else none

private structure Selection where
  name : List String
  output : String
  deriving FromJson, BEq

-- Browser enrollments fix the exact selections at trigger time. Explicit
-- queue placements without a selection field use the pinned queue policy.
private def checkSelections (sqlite registrations : System.FilePath) (grant : RecordedGrant)
    (rules : Array Rule) : IO Unit := do
  let some (_, run) ← SQLiteJobsetRunRegistry.byInvocation sqlite registrations grant.call.key.request
    | throw (IO.userError "the evaluator grant has no retained enrollment")
  let some text := String.fromUTF8? run.binding
    | throw (IO.userError "the retained evaluator binding is not UTF-8")
  let fields ← IO.ofExcept (Json.parse text >>= Json.getObj?)
  let some selected := fields.get? "selections" | do
    if fields.contains "evaluationPlacement" || fields.contains "evaluationPlacements" then
      throw (IO.userError "scheduled evaluator enrollment omitted its selections")
    return
  let requested : Array Selection ← IO.ofExcept (Lean.fromJson? selected)
  unless requested.size == rules.size && rules.all (fun rule => requested.contains ⟨rule.name, rule.output⟩) do
    throw (IO.userError "report policy does not match the retained evaluation selections")

/-- Select the configured outputs present in the first accepted positive
answer at this exact segmented name. An unresolved path still names an output. -/
public def selectedOutputs (rules : Array Rule) (name : List String) (job : Iets.Job) : Array String :=
  rules.filterMap fun rule =>
    if rule.name == name && job.outputs.any (·.1 == rule.output) then some rule.output else none

private def advance (sqlite registrations : System.FilePath) (store : ResourceReservation.Store)
    (resolve : String → Option (Endpoint StartFailure))
    (journal : SQLite.Journal) (registry : Registry) (limits : Array Limit) (config : Config)
    (grant : RecordedGrant) : IO Unit := do
  let work ← IO.ofExcept (NamedCapacity.interpret grant.call.request.descriptor)
  let rules := rulesFor config.selections work
  checkSelections sqlite registrations grant rules
  if rules.isEmpty then
    journal.finishUnselected grant
    return
  let some endpoint := resolve work.authority | throw (IO.userError "the report authority has no route")
  let .ok (work, assignment) ← NamedCapacity.confirm store endpoint grant.call
    | throw (IO.userError "the report journal has no exact evaluator grant")
  unless assignment == grant.assignment do
    throw (IO.userError "the report grant changed its retained assignment")
  let mode ← IO.ofExcept (IetsInventoryProfile.ofBinding work.profileBinding)
  unless mode.isNone do throw (IO.userError "headless report selection currently requires ordinary Iets reports")
  let attributed := attributedRegistry registry ⟨grant.call.key.request, grant.call.key.generation⟩ work.attempt
  let position ← journal.position grant
  let page ← match ← Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      position.next position.terminal (config.reportPage.getD 32) with
    | .error .unknownAttempt => return
    | .error cause => throw (IO.userError s!"could not read the next evaluator report page: {repr cause}")
    | .ok page => pure page
  if page.reports.isEmpty && page.terminal.isNone then return
  let mut table : Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic
      IetsJournal.TerminalOutcome := .initial ⟨grant.call, work.source, work.authority⟩
  for row in ← journal.prior grant page.reports do
    unless row.ordinal < position.next do throw (IO.userError "another consumer advanced the report cursor")
    table := (table.offer row.report.1.name row.report.1.result).2
  let select := fun (report : Accepted) => selectedOutputs rules report.name report.job
  match ← ReportMaterialization.Core.registerRows
      (fun (report, _) => (report.name, report.result)) ReportMaterialization.observeJob
      attributed work.attempt table page.reports select (evidence limits rules grant) with
  | .error (.registrationIO _ cause) => throw cause
  | .error (.conflictingReport ordinal name) =>
    throw (IO.userError s!"conflicting evaluator binding at ordinal {ordinal} for {toJson name}")
  | .error _ => throw (IO.userError "could not materialize the next exact evaluator report page")
  | .ok _ => journal.append grant position page.reports page.terminal

/-- Open report materialization for the queue's protected registration source
and its established named ledger. The returned operation processes one
bounded round of report pages, including after evaluator capacity release. -/
public def openSweep (sqlite ledger registrations : System.FilePath) (store : ResourceReservation.Store)
    (limits : Array Limit) (maximumEvaluation : UInt64) (batch : Nat) (config : Config)
    (resolve : String → Option (Endpoint StartFailure)) : IO (IO Bool) := do
  IO.ofExcept (validation limits config)
  unless registrations.isAbsolute && config.selections.all (fun rule => (resolve rule.authority).isSome) do
    throw (IO.userError "configure the queue registration path and provision every selected report authority")
  unless maximumEvaluation.toNat + 1 < UInt64.size do
    throw (IO.userError "the evaluation request range leaves no realization allocation space")
  DurableQueue.SQLiteIdentity.bind sqlite registrations ledger true
  let registry ← SQLiteRealizationRegistration.openRegistration sqlite registrations (maximumEvaluation + 1)
    (UInt64.ofNat (UInt64.size - 1))
  let journal ← SQLite.openJournal sqlite ledger maximumEvaluation (toJson config.selections).compress.toUTF8
  let observe ← DurableQueue.SQLiteCursor.openReportSweep sqlite ledger
  return do
    let cursor ← observe
    let rows ← journal.page cursor.after batch
    let rows ← if rows.isEmpty && cursor.after.isSome then journal.page none batch else pure rows
    let workers ← rows.mapM fun grant => IO.asTask (prio := .dedicated)
      (advance sqlite registrations store resolve journal registry limits config grant)
    let mut failed := false
    for (grant, worker) in rows.zip workers do
      if let .error cause ← IO.wait worker then
        failed := true
        IO.eprintln s!"hydra-scheduler: evaluation reports {grant.anchor}: {cause}"
    if let some last := rows.back? then discard <| cursor.advance last.anchor
    return failed

end Hydra.Controller.NamedEvaluationMaterialization
