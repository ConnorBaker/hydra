module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraQueue.NamedEvaluationMaterialization.Selection
public import HydraQueueNix.NamedPlacement.Offer
import HydraCompletionSql.Codec
import HydraEvaluation.IetsInventoryProfile.Binding
import HydraQueueSQLite.DurableQueue.Cursor
import all HydraQueueSQLite.DurableQueue.Pins.Core
import HydraSqlSQLite.Client
import HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import HydraQueue.ReportMaterialization
import all HydraRegistrySQLite.RealizationRegistration
import HydraRegistrySQLite.JobsetRunRegistry

/-! Materialize selected positive answers in a headless evaluation stream.
The report cursor and its durable receipts are independent of physical
reservation release. The realization registry owns the resulting intent. -/

namespace Hydra.Controller.NamedEvaluationMaterialization

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)
open Lean (FromJson Json ToJson toJson)

public section

deriving instance FromJson, ToJson for Rule

end

/-- The fixed selection rule and one reader-side page bound. -/
public structure Config where
  /-- Select only these named outputs in matching evaluator streams. -/
  selections : Array Rule
  /-- Maximum number of journal reports considered per evaluation visit. -/
  reportPage : Option Nat := none
  deriving FromJson

private abbrev Registry := RealizationHandoff.Registry Attempt (List String) String ByteArray
private abbrev Accepted := ReportMaterialization.AcceptedReport GrantCall ByteArray String

private def rulesFor (rules : Array Rule) (work : Descriptor) : Array Rule :=
  rules.filter fun rule => rule.authority == work.authority && rule.profile == work.profile

private def maxReportPage := 256

private def validation (limits : Array Limit) (config : Config) : Except String Unit := do
  let identities := config.selections.toList.map fun rule =>
    (rule.authority, rule.profile, rule.name, rule.output)
  unless !identities.isEmpty && identities.eraseDups.length == identities.length do
    throw "configure distinct, nonempty headless report selections"
  let reportPage := config.reportPage.getD 32
  unless 0 < reportPage && reportPage ≤ maxReportPage do
    throw "headless reportPage must be in 1 through 256"
  for rule in config.selections do
    unless !rule.authority.trimAscii.isEmpty && Profiles.validKey rule.profile do
      throw "headless report selection requires an authority, profile, provisioned origin, and placements"
    NamedPlacement.validate limits rule.storeDir rule.originStore rule.output rule.placements

private def evidence (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (report : Accepted) (selection : String) : Except String ByteArray := do
  let some rule := rules.find? (fun rule => rule.name == report.name && rule.output == selection)
    | throw "the selected output has no retained placement rule"
  let placements ← rule.placements.mapM
    (NamedPlacement.encodeOffer limits rule.storeDir rule.originStore rule.output report.job)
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

/-- The configured source and its transaction predicate, retained by every
worker for this report consumer. Only the queue provisions the registry. -/
public structure RegistrationSource where
  private mk ::
  path : System.FilePath
  private guardSql : String

private def RegistrationSource.read (source : RegistrationSource) (sqlite : System.FilePath)
    (sql : String) : IO String :=
  Sql.readOnlySQLite sqlite source.path s!"
    BEGIN;
    {source.guardSql}
    {sql}
    COMMIT;"

private def openSource (sqlite ledger path : System.FilePath) (pool : String)
    (limits : Array Limit) (maximumEvaluation : UInt64) (lineage : LedgerLineage) :
    IO RegistrationSource := do
  let (identity, expected, observed) ← DurableQueue.Pins.readBound sqlite path ledger pool limits
  unless identity.domain == lineage.domain && identity.history == lineage.identity do
    throw (IO.userError "the report source belongs to another reservation history")
  -- An unpinned source may acquire the matching worker pin after startup.
  -- An already pinned source may never lose it. The deployment still fences
  -- copies with identical identities and keeps the ledger binding stable.
  let first := SQLiteRealizationRegistration.encodeRequest (maximumEvaluation + 1)
  let last := SQLiteRealizationRegistration.encodeRequest (UInt64.ofNat (UInt64.size - 1))
  let condition := DurableQueue.Pins.provisioned observed expected first last
  let source : RegistrationSource := ⟨path, DurableQueue.Pins.sourceGuard condition⟩
  discard <| source.read sqlite "SELECT 1 FROM hydra_realization_intents LIMIT 0;"
  return source

private def RegistrationSource.registry (source : RegistrationSource) (sqlite : System.FilePath) :
    Registry where
  ensure := SQLiteRealizationRegistration.ensure sqlite source.path source.guardSql
  observe := do
    SQLiteRealizationRegistration.decodeSelections
      (← source.read sqlite (SQLiteRealizationRegistration.selectionRows ++ " ORDER BY request_id;"))

private structure Selection where
  name : List String
  output : String
  deriving FromJson, BEq

-- Browser enrollments fix the exact selections at trigger time. Explicit
-- queue placements without a selection field use the pinned queue policy.
private def checkSelections (sqlite : System.FilePath) (registrations : RegistrationSource) (grant : RecordedGrant)
    (rules : Array Rule) : IO Unit := do
  let some (_, run) ← SQLiteJobsetRunRegistry.byInvocationUsing (registrations.read sqlite) grant.call.key.request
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

-- Only an acknowledged append of a nonempty, unfinished prefix warrants
-- another visit. A lost reply leaves the next sweep to recover the position.
private def advance (sqlite : System.FilePath) (registrations : RegistrationSource) (store : ResourceReservation.Store)
    (resolve : String → Option (Endpoint StartFailure))
    (journal : SQLite.Journal) (registry : Registry) (limits : Array Limit) (config : Config)
    (grant : RecordedGrant) : IO Bool := do
  let work ← IO.ofExcept (NamedCapacity.interpret grant.call.request.descriptor)
  let rules := rulesFor config.selections work
  checkSelections sqlite registrations grant rules
  if rules.isEmpty then
    journal.finishUnselected grant
    return false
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
    | .error .unknownAttempt => return false
    | .error cause => throw (IO.userError s!"could not read the next evaluator report page: {repr cause}")
    | .ok page => pure page
  if page.reports.isEmpty && page.terminal.isNone then return false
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
  | .ok _ =>
    journal.append grant position page.reports page.terminal
    return !page.reports.isEmpty && page.terminal.all (position.next + page.reports.size < ·.reportCount)

/-- The outcome of one fixed inventory batch. Time spent draining a busy
grant can count toward the normal poll delay. -/
public structure Round where
  failed : Bool
  busyMs : Nat

-- Every worker visits its grant once. Subsequent page starts require an
-- acknowledged advance and both time and work remaining in this round.
private def drain (visit : IO Bool) (starts deadline : Nat) : IO Bool := do
  for _ in [:starts] do
    if ← IO.checkCanceled then return false
    unless ← visit do return false
    if (← IO.monoMsNow) ≥ deadline then return true
  return true

/-- Open a report round with a caller-supplied time slice in milliseconds.
Zero gives one visit per grant. Even a full slice cannot start requests for
more report positions per grant than one maximum-sized page. -/
public def openRounds (sqlite ledger registrations : System.FilePath) (pool : String)
    (store : ResourceReservation.Store)
    (limits : Array Limit) (maximumEvaluation : UInt64) (batch : Nat) (config : Config)
    (resolve : String → Option (Endpoint StartFailure)) : IO (Nat → IO Round) := do
  IO.ofExcept (validation limits config)
  unless registrations.isAbsolute && config.selections.all (fun rule => (resolve rule.authority).isSome) do
    throw (IO.userError "configure the queue registration path and provision every selected report authority")
  unless maximumEvaluation.toNat + 1 < UInt64.size do
    throw (IO.userError "the evaluation request range leaves no realization allocation space")
  let some lineage := store.authority.lineage
    | throw (IO.userError "report materialization requires a pinned reservation history")
  let registrations ← openSource sqlite ledger registrations pool limits maximumEvaluation lineage
  let registry := registrations.registry sqlite
  let policy := (toJson config.selections).compress.toUTF8
  let journal ← SQLite.openJournal sqlite ledger ⟨lineage, policy⟩ maximumEvaluation
  let observe ← DurableQueue.SQLiteCursor.openReportSweep sqlite ledger lineage policy
  let starts := maxReportPage / config.reportPage.getD 32
  return fun sliceMs => do
    let cursor ← observe
    let (rows, marker) ← journal.readRound cursor batch
    let start ← IO.monoMsNow
    let workers ← rows.mapM fun grant => IO.asTask (prio := .dedicated) <|
      drain (advance sqlite registrations store resolve journal registry limits config grant)
        (if sliceMs == 0 then 1 else starts) (start + sliceMs)
    let mut failed := false
    let mut busy := false
    for (grant, worker) in rows.zip workers do
      match ← IO.wait worker with
      | .ok pending => busy := busy || pending
      | .error cause =>
        failed := true
        IO.eprintln s!"hydra-scheduler: evaluation reports {grant.anchor}: {cause}"
    if let some next := marker then discard <| cursor.advance next
    let elapsed := (← IO.monoMsNow) - start
    return ⟨failed, if busy then min sliceMs elapsed else 0⟩

/-- Open report materialization for the queue's protected registration source
and its established named ledger. The returned operation processes one
bounded round of report pages, including after evaluator capacity release. -/
public def openSweep (sqlite ledger registrations : System.FilePath) (pool : String)
    (store : ResourceReservation.Store)
    (limits : Array Limit) (maximumEvaluation : UInt64) (batch : Nat) (config : Config)
    (resolve : String → Option (Endpoint StartFailure)) : IO (IO Bool) := do
  let run ← openRounds sqlite ledger registrations pool store limits maximumEvaluation batch config resolve
  return do return (← run 0).failed

end Hydra.Controller.NamedEvaluationMaterialization
