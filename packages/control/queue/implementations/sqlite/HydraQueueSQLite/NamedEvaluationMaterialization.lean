module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraQueue.NamedEvaluationMaterialization.Selection
public import HydraQueueNix.NamedPlacement.Offer
public import HydraQueue.NamedEvaluationMaterialization.Codec
import HydraEvaluation.IetsInventoryProfile.Binding
import HydraQueueSQLite.DurableQueue.Cursor
import all HydraQueueSQLite.DurableQueue.Pins.Core
import HydraSqlSQLite.Client
public import HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import HydraQueue.ReportMaterialization
import HydraRegistrySQLite.RealizationRegistration
import HydraRegistrySQLite.JobsetRunRegistry
import HydraFoundation.Distinct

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
  let identities := config.selections.toList.map fun rule => (rule.authority, rule.profile, rule.name, rule.output)
  unless !identities.isEmpty && identities.allDistinct do
    throw "configure distinct, nonempty headless report selections"
  let reportPage := config.reportPage.getD 32
  unless 0 < reportPage && reportPage ≤ maxReportPage do throw "headless reportPage must be in 1 through 256"
  for rule in config.selections do
    unless !rule.authority.trimAscii.isEmpty && Profiles.validKey rule.profile do
      throw "headless report selection requires an authority, profile, provisioned origin, and placements"
    NamedPlacement.validate limits rule.storeDir rule.originStore rule.output rule.placements

private def evidence (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (report : Accepted) (selection : String) : Except String ByteArray :=
  renderEvidence (NamedPlacement.encodeOffer limits) rules grant.call.operation grant.assignment report selection

private def attributedRegistry (registry : Registry) (parent producer : Attempt) :
    RealizationHandoff.Registry Attempt (List String) String (Except String ByteArray) where
  ensure := fun intent => do
    unless intent.origin.attempt == producer do throw (IO.userError "the report belongs to another producer")
    registry.ensure ⟨{ intent.origin with attempt := parent }, intent.ordinal, ← IO.ofExcept intent.evidence⟩
  ensureBatch? := some fun intents => do
    let translated ← intents.mapM fun intent => do
      unless intent.origin.attempt == producer do throw (IO.userError "the report belongs to another producer")
      return ⟨{ intent.origin with attempt := parent }, intent.ordinal, ← IO.ofExcept intent.evidence⟩
    registry.ensureBatch translated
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

private def RegistrationSource.read (source : RegistrationSource) (sqlite : System.FilePath) (sql : String) : IO String :=
  Sql.readOnlySQLite sqlite source.path s!"BEGIN;\n{source.guardSql}\n{sql}\nCOMMIT;"

private def openSource (sqlite ledger path : System.FilePath) (pool : String)
    (limits : Array Limit) (maximumEvaluation : UInt64) (lineage : LedgerLineage) (requirePin := false) :
    IO RegistrationSource := do
  let (identity, expected, observed) ← DurableQueue.Pins.readBound sqlite path ledger pool limits
  if requirePin && observed != expected then throw (IO.userError "expected a pinned registration source")
  DurableQueue.ensure (identity.domain == lineage.domain && identity.history == lineage.identity)
    "the report source belongs to another reservation history"
  -- An unpinned source may acquire the matching worker pin after startup.
  -- An already pinned source may never lose it. The deployment still fences
  -- copies with identical identities and keeps the ledger binding stable.
  let first := SQLiteRealizationRegistration.encodeRequest (maximumEvaluation + 1)
  let last := SQLiteRealizationRegistration.encodeRequest (UInt64.ofNat (UInt64.size - 1))
  let source : RegistrationSource := ⟨path, DurableQueue.Pins.sourceGuard (DurableQueue.Pins.provisioned observed expected first last)⟩
  discard <| source.read sqlite "SELECT 1 FROM hydra_realization_intents LIMIT 0;"
  return source

private def RegistrationSource.registry (source : RegistrationSource) (sqlite : System.FilePath) : Registry where
  ensure := SQLiteRealizationRegistration.ensure sqlite source.path source.guardSql
  ensureBatch? := some (SQLiteRealizationRegistration.ensureBatch sqlite source.path source.guardSql)
  observe := do
    SQLiteRealizationRegistration.decodeSelections
      (← source.read sqlite (SQLiteRealizationRegistration.selectionRows ++ " ORDER BY request_id;"))

private def receipt (item : RealizationHandoff.SelectedIntent) (key : Key) : SQLite.Receipt :=
  ⟨item.origin.name, item.origin.selection, item.ordinal, Sql.encodeBlob item.evidence, key.request, key.generation⟩

-- Use one guarded inventory snapshot for this parent, independent of the
-- producer attempt named inside its citation.
private def RegistrationSource.items (source : RegistrationSource) (sqlite : System.FilePath)
    (grant : RecordedGrant) : IO (Array (RealizationHandoff.SelectedIntent × Key)) := do
  let parent := grant.call.key
  SQLiteRealizationRegistration.decodeSelections (← source.read sqlite (SQLiteRealizationRegistration.selectionRows ++
    s!" WHERE invocation = '{parent.request}' AND attempt_number = '{parent.generation}';"))

private def RegistrationSource.inventory (source : RegistrationSource) (sqlite : System.FilePath) (grant : RecordedGrant) :
    IO (Array SQLite.Receipt) :=
  (·.map fun (item, key) => receipt item key) <$> source.items sqlite grant

private def coverage (source : RegistrationSource) (sqlite : System.FilePath) (grant : RecordedGrant)
    (pairs : Array (Hydra.Realization.Registration.Intent Attempt (List String) String (Except String ByteArray) × Key)) :
    SQLite.Coverage where
  observe := source.inventory sqlite grant
  fresh := pairs.mapM fun (item, key) =>
    let parent : Attempt := ⟨grant.call.key.request, grant.call.key.generation⟩
    return receipt ⟨{item.origin with attempt := parent}, item.ordinal, ← item.evidence⟩ key

-- Browser enrollments fix the exact selections at trigger time. Explicit
-- queue placements without a selection field use the pinned queue policy.
private def checkSelections (sqlite : System.FilePath) (registrations : RegistrationSource) (grant : RecordedGrant)
    (rules : Array Rule) : IO Unit := do
  let some (_, run) ← SQLiteJobsetRunRegistry.byInvocationUsing (registrations.read sqlite) grant.call.key.request
    | throw (IO.userError "the evaluator grant has no retained enrollment")
  IO.ofExcept (verifySelections run.binding rules)

-- A conflicting producer answer must not poison a durable retry. Classify
-- the complete page before accepting any of it, without issuing children.
private def checkRows (journal : SQLite.Journal) (grant : RecordedGrant) (work : Descriptor)
    (position : SQLite.Position) (rows : SQLite.Rows) : IO Unit := do
  let mut table : Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic
      IetsJournal.TerminalOutcome := .initial ⟨grant.call, work.source, work.authority⟩
  for row in ← journal.prior grant rows do
    DurableQueue.ensure (row.ordinal < position.next) "another consumer advanced the report cursor"
    table := (table.offer row.report.1.name row.report.1.result).2
  for row in rows do
    let answer := row.report.1
    let .ok (next, _) := ReportMaterialization.Core.selectRow ReportMaterialization.observeJob
      work.attempt table ⟨row.ordinal, answer.name, answer.result⟩
      | throw (IO.userError s!"conflicting evaluator binding at ordinal {row.ordinal} for {toJson answer.name}")
    table := next

/-- Pass the work and endpoint checked by NamedCapacity.confirm for this
grant, and poll at exactly the supplied position. A pending page already passed admission, so a
retry neither contacts the producer nor extends the page with a later seal.
For a fresh answer preserve invalid replies for rejection by pollFresh.
Only a successful, active poll can yield work to the registration loop. -/
public def admittedReader (journal : SQLite.Journal) (grant : RecordedGrant) (work : Descriptor)
    (position : SQLite.Position) (reader : Journal.Reader ByteArray ByteArray ByteArray) :
    Journal.Reader ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome where
  readPage := fun attempt start limit => do
    if let some (rows, terminal) ← journal.pending grant position then
      return .page ⟨work.attempt, work.source, position.next, rows.take limit, terminal⟩
    let reply ← (IetsJournal.reader reader).readPage attempt start limit
    let .page page := reply | return reply
    if page.start != position.next then return reply
    let .ok terminal := Remote.validatePage work.attempt work.source position.next position.terminal page limit
      | return reply
    if page.reports.isEmpty && terminal.isNone then return reply
    checkRows journal grant work position page.reports
    journal.accept grant position page.reports terminal
    return reply

-- Only an acknowledged append of a nonempty, unfinished prefix warrants
-- another visit. A lost reply leaves the next sweep to recover the position.
private def advanceUsing {α : Type} (sqlite : System.FilePath) (registrations : RegistrationSource)
    (store : ResourceReservation.Store) (resolve : String → Option (Endpoint StartFailure))
    (journal : SQLite.Journal) (registry : Registry) (width : Nat)
    (matching : Descriptor → Array α) (check : RecordedGrant → Array α → IO Unit)
    (select : Array α → Accepted → Array String)
    (render : Array α → RecordedGrant → Accepted → String → Except String ByteArray)
    (grant : RecordedGrant) : IO Bool := do
  let work ← IO.ofExcept (NamedCapacity.interpret grant.call.request.descriptor)
  let rules := matching work
  check grant rules
  if rules.isEmpty then
    journal.finishUnselected grant
    return false
  let some endpoint := resolve work.authority | throw (IO.userError "the report authority has no route")
  let .ok (work, assignment) ← NamedCapacity.confirm store endpoint grant.call | throw (IO.userError "the report journal has no exact evaluator grant")
  unless assignment == grant.assignment do throw (IO.userError "the report grant changed its retained assignment")
  let mode ← IO.ofExcept (IetsInventoryProfile.ofBinding work.profileBinding)
  unless mode.isNone do throw (IO.userError "headless report selection currently requires ordinary Iets reports")
  let attributed := attributedRegistry registry ⟨grant.call.key.request, grant.call.key.generation⟩ work.attempt
  let position ← journal.position grant
  let page ← match ← Remote.pollFresh (admittedReader journal grant work position endpoint.reader) work.attempt work.source position.next position.terminal width with
    | .error .unknownAttempt => return false
    | .error cause => throw (IO.userError s!"could not read the next evaluator report page: {repr cause}")
    | .ok page => pure page
  if page.reports.isEmpty && page.terminal.isNone then return false
  let mut table : Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome := .initial ⟨grant.call, work.source, work.authority⟩
  for row in ← journal.prior grant page.reports do
    unless row.ordinal < position.next do throw (IO.userError "another consumer advanced the report cursor")
    table := (table.offer row.report.1.name row.report.1.result).2
  match ← ReportMaterialization.Core.registerRows (fun (report, _) => (report.name, report.result)) ReportMaterialization.observeJob
      attributed work.attempt table page.reports (select rules) (render rules grant) with
  | .error (.registrationIO _ cause) => throw cause
  | .error (.conflictingReport ordinal name) => throw (IO.userError s!"conflicting evaluator binding at ordinal {ordinal} for {toJson name}")
  | .error _ => throw (IO.userError "could not materialize the next exact evaluator report page")
  | .ok (_, pairs) =>
    journal.append grant position page.reports page.terminal (coverage registrations sqlite grant pairs)
    return !page.reports.isEmpty && page.terminal.all (position.next + page.reports.size < ·.reportCount)

private def advance (sqlite : System.FilePath) (registrations : RegistrationSource) (store : ResourceReservation.Store)
    (resolve : String → Option (Endpoint StartFailure)) (journal : SQLite.Journal) (registry : Registry)
    (limits : Array Limit) (config : Config) (grant : RecordedGrant) : IO Bool :=
  advanceUsing sqlite registrations store resolve journal registry (config.reportPage.getD 32)
    (rulesFor config.selections) (checkSelections sqlite registrations) (fun rules report => selectedOutputs rules report.name report.job) (evidence limits) grant

private def advanceBatchUsing {α : Type} (sqlite : System.FilePath) (registrations : RegistrationSource)
    (store : ResourceReservation.Store) (resolve : String → Option (Endpoint StartFailure))
    (journal : SQLite.Journal) (registry : Registry) (width : Nat)
    (matching : Descriptor → Array α) (check : RecordedGrant → Array α → IO Unit)
    (select : Array α → Accepted → Array String)
    (render : Array α → RecordedGrant → Accepted → String → Except String ByteArray)
    (grant : RecordedGrant) : IO Bool := do
  let work ← IO.ofExcept (NamedCapacity.interpret grant.call.request.descriptor)
  let rules := matching work
  check grant rules
  if rules.isEmpty then
    journal.finishUnselected grant
    return false
  let some endpoint := resolve work.authority | throw (IO.userError "the report authority has no route")
  let .ok (work, assignment) ← NamedCapacity.confirm store endpoint grant.call | throw (IO.userError "the report journal has no exact evaluator grant")
  unless assignment == grant.assignment do throw (IO.userError "the report grant changed its retained assignment")
  let mode ← IO.ofExcept (IetsInventoryProfile.ofBinding work.profileBinding)
  unless mode.isNone do throw (IO.userError "headless report selection currently requires ordinary Iets reports")
  let attributed := attributedRegistry registry ⟨grant.call.key.request, grant.call.key.generation⟩ work.attempt
  let position ← journal.position grant
  let page ← match ← Remote.pollFresh (admittedReader journal grant work position endpoint.reader) work.attempt work.source position.next position.terminal width with
    | .error .unknownAttempt => return false
    | .error cause => throw (IO.userError s!"could not read the next evaluator report page: {repr cause}")
    | .ok page => pure page
  if page.reports.isEmpty && page.terminal.isNone then return false
  let mut table : Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome := .initial ⟨grant.call, work.source, work.authority⟩
  for row in ← journal.prior grant page.reports do
    unless row.ordinal < position.next do throw (IO.userError "another consumer advanced the report cursor")
    table := (table.offer row.report.1.name row.report.1.result).2
  match ← ReportMaterialization.Core.registerRowsBatch (fun (report, _) => (report.name, report.result)) ReportMaterialization.observeJob
      attributed work.attempt table page.reports (select rules) (render rules grant) with
  | .error (.registrationIO _ cause) => throw cause
  | .error (.conflictingReport ordinal name) => throw (IO.userError s!"conflicting evaluator binding at ordinal {ordinal} for {toJson name}")
  | .error _ => throw (IO.userError "could not materialize the next exact evaluator report page")
  | .ok (_, pairs) =>
    journal.append grant position page.reports page.terminal (coverage registrations sqlite grant pairs)
    return !page.reports.isEmpty && page.terminal.all (position.next + page.reports.size < ·.reportCount)

private def advanceBatch (sqlite : System.FilePath) (registrations : RegistrationSource) (store : ResourceReservation.Store)
    (resolve : String → Option (Endpoint StartFailure)) (journal : SQLite.Journal) (registry : Registry)
    (limits : Array Limit) (config : Config) (grant : RecordedGrant) : IO Bool :=
  advanceBatchUsing sqlite registrations store resolve journal registry (config.reportPage.getD 32)
    (rulesFor config.selections) (checkSelections sqlite registrations) (fun rules report => selectedOutputs rules report.name report.job) (evidence limits) grant

/-- The outcome of one fixed inventory batch. Time spent draining a busy
grant can count toward the normal poll delay. -/
public structure Round where
  failed : Bool
  busyMs : Nat

-- Every worker visits its grant once. Subsequent page starts require an
-- acknowledged advance and both time and work remaining in this round.
private def drain (visit resume : IO Bool) (starts deadline : Nat) : IO Bool := do
  for i in [:starts] do
    if ← IO.checkCanceled then return false
    if i > 0 then unless ← resume do return false
    unless ← visit do return false
    if (← IO.monoMsNow) ≥ deadline then return true
  return true

private def openRoundsUsing (sqlite ledger registrations : System.FilePath) (pool : String)
    (store : ResourceReservation.Store) (limits : Array Limit) (maximumEvaluation : UInt64) (batch : Nat)
    (requirePin : Bool) (validate : Except String Unit) (routed : Bool) (policy : ByteArray) (width : Nat)
    (visit : RegistrationSource → SQLite.Journal → Registry → RecordedGrant → IO Bool) :
    IO (Nat → IO Round) := do
  IO.ofExcept validate
  unless registrations.isAbsolute && routed do
    throw (IO.userError "configure the queue registration path and provision every selected report authority")
  unless maximumEvaluation.toNat + 1 < UInt64.size do
    throw (IO.userError "the evaluation request range leaves no realization allocation space")
  let some lineage := store.authority.lineage
    | throw (IO.userError "report materialization requires a pinned reservation history")
  let registrations ← openSource sqlite ledger registrations pool limits maximumEvaluation lineage requirePin
  let registry := registrations.registry sqlite
  let journal ← SQLite.openJournal sqlite ledger ⟨lineage, policy⟩ maximumEvaluation
  let observe ← DurableQueue.SQLiteCursor.openReportSweep sqlite ledger lineage policy
  let starts := maxReportPage / width
  return fun sliceMs => do
    let cursor ← observe
    let (rows, marker) ← journal.readRound cursor batch
    let start ← IO.monoMsNow
    let workers ← rows.mapM fun grant => IO.asTask (prio := .dedicated) <|
      let guarded := { registry with
        ensure := fun item => do
          journal.verify grant (registrations.inventory sqlite grant)
          registry.ensure item
        ensureBatch? := some fun items => do
          journal.verify grant (registrations.inventory sqlite grant)
          registry.ensureBatch items }
      drain (visit registrations journal guarded grant) (journal.resume grant)
        (if sliceMs == 0 then 1 else starts) (start + sliceMs)
    let mut failed := false
    let mut busy := false
    for (grant, worker) in rows.zip workers do
      match ← IO.wait worker with
      | .ok pending => busy := busy || pending
      | .error cause => failed := true; IO.eprintln s!"hydra-scheduler: evaluation reports {grant.anchor}: {cause}"
    if let some next := marker then discard <| cursor.advance next
    let elapsed := (← IO.monoMsNow) - start
    return ⟨failed, if busy then min sliceMs elapsed else 0⟩

/-- Open a report round with a caller-supplied time slice in milliseconds.
Zero gives one visit per grant. Even a full slice cannot start requests for
more report positions per grant than one maximum-sized page. -/
public def openRounds (sqlite ledger registrations : System.FilePath) (pool : String)
    (store : ResourceReservation.Store) (limits : Array Limit) (maximumEvaluation : UInt64) (batch : Nat)
    (config : Config) (resolve : String → Option (Endpoint StartFailure)) : IO (Nat → IO Round) :=
  openRoundsUsing sqlite ledger registrations pool store limits maximumEvaluation batch false (validation limits config)
    (config.selections.all (fun rule => (resolve rule.authority).isSome))
    (toJson config.selections).compress.toUTF8 (config.reportPage.getD 32)
    (fun source journal registry => advanceBatch sqlite source store resolve journal registry limits config)

/-- Open report materialization for the queue's protected registration source
and its established named ledger. The returned operation processes one
bounded round of report pages, including after evaluator capacity release. -/
public def openSweep (sqlite ledger registrations : System.FilePath) (pool : String)
    (store : ResourceReservation.Store) (limits : Array Limit) (maximumEvaluation : UInt64) (batch : Nat)
    (config : Config) (resolve : String → Option (Endpoint StartFailure)) : IO (IO Bool) := do
  let run ← openRounds sqlite ledger registrations pool store limits maximumEvaluation batch config resolve
  return (·.failed) <$> run 0

end Hydra.Controller.NamedEvaluationMaterialization
