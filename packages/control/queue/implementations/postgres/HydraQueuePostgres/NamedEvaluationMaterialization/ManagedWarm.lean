module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Early
public import HydraWorker.NamedAuthority
import HydraWorker.ReservationScope.Core
import HydraQueuePostgres.Cursor
import Std.Data.HashMap
import Std.Data.HashSet

/-! The evaluator owns the checkpoint. Only the warm destination registers
and enrolls a child. Supply the route and live native pin from the same
authenticated managed fleet, with protected histories at both endpoints. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open Lean (toJson)

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- One source-bound reservation history. -/
public structure Ledger where
  /-- Protected registration writer. -/
  source : Tx
  /-- Protected reservation writer. -/
  writer : Tx
  /-- Independently retained lineage and roster. -/
  config : PostgresAdmission.Identity.Config

/-- Source-bound reservation ledger transaction without an admission lock. -/
public abbrev Ledger.readTx (e : Ledger) : Tx :=
  PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer e.config)

/-- One shared wire history and execution scope. A worker is chosen only by the ledger. -/
public structure Fleet where
  history : String
  scope : String

/-- A single worker and a whole fleet are disjoint audiences. -/
public abbrev Audience : Bool → Type
  | false => Hydra.Agent.NamedAuthority.Route
  | true => Fleet

/-- Realization child handle: single-worker transfers return the enrolled call,
while grouped transfers return the logical child key. -/
public abbrev ChildHandle : Bool → Type
  | false => Call
  | true => Key

/-- A configured transfer from an ordinary evaluator to a managed destination. -/
public structure Transfer (grouped : Bool) where
  /-- Owner of the original grant and report checkpoint. -/
  evaluator : Ledger
  /-- Sole owner of the realization registration and proposal. -/
  destination : Ledger
  /-- Audience bound to the report policy before the first registration. -/
  route : Audience grouped
  /-- Selected name, output and complete ordered placement policy. -/
  rule : Rule

/-- Existing single-worker policy and wire encoding. -/
public abbrev Link := Transfer false
/-- Ordered alternatives in a dedicated managed pool. -/
public abbrev GroupLink := Transfer true

private def Transfer.tx (l : Transfer grouped) := Early.ledger l.evaluator.source l.evaluator.writer l.evaluator.config
private def Transfer.target (l : Transfer grouped) :=
  PostgresAdmission.Identity.scope l.destination.source l.destination.writer l.destination.config .managedWarm
private def Transfer.policy (l : Transfer grouped) : Scope :=
  let e := l.evaluator
  let fromKey := (PostgresAdmission.Identity.scope e.source e.writer e.config).identity
  let bytes := match grouped, l with
    | false, link => toJson ("managed-first-report-v1", fromKey,
        (link.target.identity, link.route.history, link.route.scope, link.route.claimant), link.rule)
    | true, link => toJson ("managed-first-report-group-v2", fromKey,
        (link.target.identity, link.route.history, link.route.scope), link.rule)
  ⟨e.config.pin, e.config.pool, e.config.limits, .ordinary, bytes.compress.toUTF8⟩
/-- Exact policy bytes bound on the evaluator ledger for this transfer. -/
public def Transfer.policyBytes (l : Transfer grouped) : ByteArray :=
  l.policy.policy

/-- JSON-serializable snapshot of a checkpoint page carried inside an accepted
successor selection ticket. -/
public structure SavedPage where
  start : Nat
  rows : Array (Nat × String)
  marker : Option (Nat × String)
  deriving Lean.ToJson, Lean.FromJson

/-- Snapshot a checkpoint `Page` into its ticket wire representation. -/
public def SavedPage.save (p : Page) : SavedPage :=
  ⟨p.start, p.reports.map fun row => (row.ordinal, row.report.2),
    p.terminal.map fun m => (m.reportCount, Hydra.Sql.encodeBlob (IetsJournal.encodeTerminal m.outcome))⟩

/-- Restore a checkpoint `Page` from its ticket wire representation for `work`. -/
public def SavedPage.restore (p : SavedPage) (work : Descriptor) : Except String Page := do
  let rows ← p.rows.mapM fun (ordinal, raw) =>
    return Journal.ReportAt.mk ordinal (← IetsJournal.decodeReport raw.toUTF8)
  let marker ← p.marker.mapM fun (count, encoded) =>
    return Journal.Terminal.mk count
      (← IetsJournal.decodeTerminal (← Hydra.Sql.decodeHex "invalid successor marker" encoded))
  return ⟨work.attempt, work.source, p.start, rows, marker⟩

/-- Canonical wire payload for an accepted assignment-1 successor selection ticket. -/
public structure SuccessorTicket where
  version : String
  parent : UInt64 × UInt64
  trigger : String × String × String × String
  policy : String
  original : UInt64 × String
  successor : UInt64 × String
  retained : SavedPage
  compared : SavedPage
  suffix : SavedPage
  citation : String
  deriving Lean.ToJson, Lean.FromJson

/-- Encode a canonical successor selection ticket to UTF-8 JSON bytes. -/
public def encodeRawTicket (scope : String) (token request binding : ByteArray)
    (policy : ByteArray) (prior succ : Call) (retained compared suffix : Page)
    (evidence : ByteArray) : ByteArray :=
  let launch := (scope, Hydra.Sql.encodeBlob token, Hydra.Sql.encodeBlob request,
    Hydra.Sql.encodeBlob binding)
  (toJson (⟨"successor-selection-v1", (prior.key.request, prior.key.generation),
    launch, Hydra.Sql.encodeBlob policy, (prior.operation, prior.request.descriptor),
    (succ.operation, succ.request.descriptor), SavedPage.save retained,
    SavedPage.save compared, SavedPage.save suffix,
    Hydra.Sql.encodeBlob evidence⟩ : SuccessorTicket)).compress.toUTF8

private def Transfer.verify (l : Link) : IO Unit := do
  let #[offer] := l.rule.placements | throw (IO.userError "expected one warm placement")
  unless JournalAuthority.valid l.rule.authority && Profiles.validKey l.rule.profile &&
      l.destination.config.scopes.isEmpty && l.route.claimant == offer.claimant &&
      Hydra.Agent.ReservationScope.valid l.route.scope && Hydra.Agent.ReservationScope.valid l.route.history &&
      l.evaluator.config.pin.identity != l.destination.config.pin.identity do
    throw (IO.userError "expected a distinct managed realization destination")
  l.destination.config.pin.verify
  l.target.binding.verify

/-- Pin a single destination and selection before admitting the evaluator. -/
public def install (l : Link) : IO Unit := do
  l.verify
  let e := l.evaluator
  (PostgresAdmission.Identity.scope e.source e.writer e.config).binding.verify
  provision l.tx l.policy

/-- Extend the ordinary citation and raw selected line with both immutable
rosters, the Start audience and the original parent request and generation.
The ordinary citation already includes the operation and assignment, and
its firstEvaluation field contains the claimant and charged descriptor. -/
public def classify (l : Transfer grouped) (render : Render) (g : Grant) (page : Page) :
    Except String SelectedIntent := do
  let item ← Early.classifyAt page.start g l.rule render page
  let citation ← Lean.Json.parse (← PostgresSql.decodeUtf8 "invalid warm citation" item.evidence)
  let parent := toJson (Hydra.Sql.encodeBlob l.policy.policy, g.call.key.request, g.call.key.generation)
  return {item with evidence := (citation.setObjVal! "managedEvaluation" parent).compress.toUTF8}

private def prepare (l : Link) (g : Grant) {id : JournalAuthority.Id} (route : Protected ε id) : IO Descriptor := do
  l.verify
  let e := l.evaluator
  Early.prepareAgainst e.source e.writer e.config l.rule l.policy g route

local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String
private def proposal (key : Key) (offer : Offer) : Call := ⟨key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩
private def expected (item : SelectedIntent) (offer : Offer) : PostgresAdmission.Expected := ⟨.realization item, offer.id, offer.worker⟩
private def writer (l : Link) :=
  PostgresAdmission.Identity.scopedLedger l.destination.source l.destination.writer l.destination.config .managedWarm
private def check (l : Link) (child : Call) (original : PostgresAdmission.Expected) : IO Unit := do
  let read := PostgresAdmission.Identity.read l.destination.source l.destination.config
  unless (← PostgresAdmission.Enrollment.recover (writer l) l.target child) = some original do
    throw (IO.userError "missing original managed enrollment")
  unless ← PostgresEnrollment.check (PostgresAdmission.atKey read child) l.target.binding
      l.target.limits original.entry original.id original.worker child do
    throw (IO.userError "changed managed registration")
private def lastPage (work : Descriptor) (snapshot : Snapshot) : Except String Page := do
  let [(ordinal, bytes)] := snapshot.rows | throw "missing original report"
  unless snapshot.position.next == ordinal + 1 do throw "unconfirmed report"
  return ⟨work.attempt, work.source, ordinal, #[⟨ordinal, ← IetsJournal.decodeReport bytes⟩], snapshot.position.terminal⟩

/-- Recover by child key without polling the producer, registering another
child or inserting a missing enrollment. Reconstruct the proposal from the
last retained raw row on the grant-bound checkpoint. -/
public def recover (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) (key : Key) : IO (SelectedIntent × Call) := do
  let work ← prepare l g route
  let snapshot ← IO.ofExcept (parse (← l.tx (← IO.ofExcept (latestStatement l.policy g)) true))
  let item ← IO.ofExcept (classify l render g (← IO.ofExcept (lastPage work snapshot)))
  let offer ← Early.validateOffer l.destination.config l.rule item
  let child := proposal key offer
  check l child (expected item offer)
  return (item, child)

private def inventory (l : Transfer grouped) (work : Descriptor) :=
  let d := l.destination
  PostgresRealizationRegistration.byAttemptUsing (PostgresAdmission.Identity.read d.source d.config) work.attempt

/-- Recover the single registered selection matching the latest report row. -/
public def registeredSelection (l : Transfer grouped) (render : Render) (g : Grant)
    (work : Descriptor) (snapshot : Snapshot) (missingMsg changedMsg : String) : IO (SelectedIntent × Key) := do
  let item ← IO.ofExcept (classify l render g (← IO.ofExcept (lastPage work snapshot)))
  let [(saved, key)] := (← inventory l work).toList | throw (IO.userError missingMsg)
  unless saved = item do throw (IO.userError changedMsg)
  return (item, key)

private def prior (l : Transfer grouped) (g : Grant) (work : Descriptor) (p : Position) (name : List String) :
    IO (Option (Journal.ReportAt (Iets.Report × String))) := do
  let snapshot ← IO.ofExcept (parse (← l.tx (← IO.ofExcept (priorStatement l.policy g name)) true))
  unless snapshot.position = p do throw (IO.userError "changed report frontier")
  if snapshot.rows.isEmpty then return none
  let [(ordinal, bytes)] := snapshot.rows | throw (IO.userError "ambiguous prior report")
  let event ← IO.ofExcept (IetsJournal.decodeReport bytes)
  unless ordinal < p.next && event.1.name == name do throw (IO.userError "crossed report index")
  let row := Journal.ReportAt.mk ordinal event
  unless (← readback l.tx l.policy g ⟨⟨ordinal, none⟩, ⟨work.attempt, work.source, ordinal, #[row], none⟩⟩) = some p do
    throw (IO.userError "changed prior report")
  return some row

private def compatibleBatch (g : Grant) (work : Descriptor)
    (priors : Std.HashMap (List String) (Journal.ReportAt (Iets.Report × String)))
    (rows : Array (Journal.ReportAt (Iets.Report × String))) : Except String Unit := do
  let mut table : Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic
      IetsJournal.TerminalOutcome := .initial ⟨g.call, work.source, work.authority⟩
  let mut seeded : Std.HashSet (List String) := {}
  for row in rows do
    let name := row.report.1.name
    if !seeded.contains name then
      seeded := seeded.insert name
      if let some first := priors[name]? then
        let .ok (next, _) := ReportMaterialization.Core.selectRow ReportMaterialization.observeJob
          work.attempt table ⟨first.ordinal, first.report.1.name, first.report.1.result⟩
          | throw "conflicting managed evaluation report"
        table := next
    let .ok (next, _) := ReportMaterialization.Core.selectRow ReportMaterialization.observeJob
      work.attempt table ⟨row.ordinal, row.report.1.name, row.report.1.result⟩
      | throw "conflicting managed evaluation report"
    table := next

/-- Check report compatibility assuming `first` (when present) matches `row.report.1.name`. -/
private def compatible (g : Grant) (work : Descriptor)
    (first : Option (Journal.ReportAt (Iets.Report × String)))
    (row : Journal.ReportAt (Iets.Report × String)) : Except String Unit :=
  let priors := match first with
    | some f => ({} : Std.HashMap _ _).insert f.report.1.name f
    | none => {}
  compatibleBatch g work priors #[row]

/-- The last retained selection is replayed in place. An unselected
prefix continues at its exclusive frontier. -/
public def resume (l : Transfer grouped) (work : Descriptor) (snapshot : Snapshot) : Except String Nat := do
  if snapshot.position.next == 0 then
    unless snapshot.rows.isEmpty do throw "unexpected initial report"
    return 0
  let [row] := (← lastPage work snapshot).reports.toList | throw "missing frontier report"
  return if row.report.1.name == l.rule.name then row.ordinal else snapshot.position.next

private def advance (l : Transfer grouped) (g : Grant) (work : Descriptor) (before : Position) (page : Page) : IO Unit := do
  let [row] := page.reports.toList | throw (IO.userError "expected one report")
  unless row.report.1.name != l.rule.name && page.start == before.next && (← inventory l work).isEmpty do
    throw (IO.userError "cannot skip a managed selection")
  IO.ofExcept (compatible g work (← prior l g work before row.report.1.name) row)
  preflight l.tx l.policy g true
  append l.tx l.policy g ⟨before, page⟩
  unless (← readback l.tx l.policy g ⟨before, page⟩).isSome do throw (IO.userError "unconfirmed managed prefix")

private def nextPage (l : Transfer grouped) (work : Descriptor) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (Option Page) := do
  let snapshot ← IO.ofExcept (parse (← l.tx (← IO.ofExcept (latestStatement l.policy g)) true))
  let start ← IO.ofExcept (resume l work snapshot)
  let .ok page ← Remote.pollFresh (IetsJournal.reader route.reader.reader) work.attempt work.source start snapshot.position.terminal 1
    | throw (IO.userError "failed managed report lookup")
  if page.reports.isEmpty && page.terminal.isNone && start == snapshot.position.next then return none
  let some row := page.reports[0]? | throw (IO.userError "missing selected report")
  if row.report.1.name != l.rule.name then advance l g work snapshot.position page; return none
  return some page

private def earlier (l : Transfer grouped) (g : Grant) (work : Descriptor) (p : Position) :=
  if p.next == 0 then pure none else prior l g work p l.rule.name

/-- Use the exact checkpoint predecessor for a new selection. A completed
producer may have emitted more reports. Only the prefix through this
positive answer is needed for build admission. Replay always requires
the original destination registration, even after a lost reply. -/
public def appendFrom (l : Transfer grouped) (g : Grant) (item : SelectedIntent) (page : Page) :
    IO (Option Position) := do
  let work ← IO.ofExcept g.work
  let p ← position l.tx l.policy g
  unless (p.terminal.isNone || decide (p.terminal = page.terminal)) && page.terminal.all (fun m => page.start < m.reportCount) do
    throw (IO.userError "invalid producer marker")
  if p.next == page.start then
    unless (← earlier l g work p).isNone do throw (IO.userError "earlier selected name")
    let rows ← inventory l work
    unless rows.any (fun pair => decide (pair.1 = item)) || (rows.isEmpty && page.terminal.all (fun m => decide (m.outcome = .completed))) do
      throw (IO.userError "unconfirmed managed selection")
    return some p
  unless (← inventory l work).any (fun pair => decide (pair.1 = item)) do throw (IO.userError "missing managed registration")
  unless p.next == page.start + 1 do throw (IO.userError "changed managed selection")
  if page.start != 0 then
    let some original ← prior l g work p l.rule.name | throw (IO.userError "missing retained selection")
    unless original.ordinal == page.start do throw (IO.userError "changed selected ordinal")
  unless (← readback l.tx l.policy g ⟨⟨page.start, none⟩, {page with terminal := none}⟩) = some p do
    throw (IO.userError "different retained selection")
  return none

private def deliverTransferWith {Choice Out : Type}
    (poll : Descriptor → IO (Option Page))
    (l : Transfer grouped) (render : Render) (g : Grant)
    (prepare : IO Descriptor)
    (validate : SelectedIntent → IO Choice) (verifyMsg : String) (retain : SelectedIntent → Choice → Key → IO Out)
    (afterConfirm : SelectedIntent → Key → IO Unit := fun _ _ => pure ()) :
    IO (Option Out) :=
  let d := l.destination
  Delivery.deliverM {
    prepare := prepare, poll := poll
    classify := fun page => IO.ofExcept (classify l render g page), validate := validate
    originalPage := fun page item => originalPage l.tx l.policy g page item.evidence, ticket := appendFrom l g
    accept := fun before page item => accept l.tx l.policy g before page item.evidence
    confirm := fun item => do
      let key ← Early.confirm d.source d.config item
      afterConfirm item key
      return key
    finish := fun before page item => finish l.tx l.policy g before page item.evidence
    verify := fun page => do
      unless (← readback l.tx l.policy g ⟨⟨page.start, none⟩, {page with terminal := none}⟩).isSome do throw (IO.userError verifyMsg)
    retain := retain }

private def deliverIfReadyWith (poll : (work : Descriptor) → IO (Option Page))
    (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (Option (SelectedIntent × Call)) :=
  let d := l.destination
  deliverTransferWith poll l render g (prepare l g route) (Early.validateOffer d.config l.rule)
    "unconfirmed managed first report" fun item offer key => do
      let child := proposal key offer
      PostgresAdmission.Identity.retainUsing .managedWarm d.source d.writer d.config child (expected item offer)
      return (item, child)

/-- Transfer the selected positive report. Retry uncertain registration
on the same destination and keep the citation independent of the seal. -/
public def deliverIfReady (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (Option (SelectedIntent × Call)) :=
  deliverIfReadyWith (fun work => nextPage l work g route) l render g route

private def priorBatchStatement (scope : Scope) (g : Grant) (names : Array (List String)) : Except String String := do
  let table := ResourceReservedPostgres.table
  let identity ← PostgresSql.verifyLineage scope.lineage table "invalid report ledger"
  let w := ResourceReservedPostgres.HeldPage.window scope.lineage scope.pool scope.limits 0 0 scope.mode
  let _ ← g.work
  let keyExpr := s!"{g.call.key.request}, {g.call.key.generation}, {g.call.operation}"
  let atKeyExpr (q : String) := s!"({q}.request_id, {q}.generation, {q}.operation) = ({keyExpr})"
  let guard := s!"EXISTS (SELECT 1 FROM {table}.pool p JOIN {table}.report_policy b
      ON b.singleton AND b.lineage = p.lineage AND b.binding = p.binding
      CROSS JOIN {table}.recoverable_grants g
      WHERE p.singleton AND uuid_send(p.lineage) = {PostgresSql.sqlBytes identity} AND p.binding = {PostgresSql.sqlBytes w.binding}
        AND b.policy = {PostgresSql.sqlBytes scope.policy} AND {atKeyExpr "g"}
        AND g.claimant = {g.call.request.claimant} AND g.expected IS NULL
        AND g.descriptor = {PostgresSql.sqlBytes g.call.request.descriptor.toUTF8} AND g.assignment = {g.assignment})"
  let values := String.intercalate "," (names.toList.mapIdx fun i name =>
    let encoded := PostgresSql.sqlBytes (Lean.toJson name).compress.toUTF8
    s!"({i}, {encoded})")
  return s!"WITH wanted(idx, name) AS (VALUES {values})
    SELECT json_build_array(
      json_build_array(coalesce(c.frontier::text,'0'), c.total::text, encode(c.outcome,'hex'), '[]'::json),
      coalesce((SELECT json_agg(json_build_array(w.idx, r.ordinal::text, encode(r.report,'hex')) ORDER BY w.idx)
        FROM wanted w
        JOIN LATERAL (
          SELECT i.ordinal, i.report FROM {table}.report_rows i
          WHERE {atKeyExpr "i"} AND sha256(i.name) = sha256(w.name) AND i.name = w.name AND i.ordinal < c.frontier
          ORDER BY i.ordinal LIMIT 1) r ON true), '[]'::json))
    FROM (SELECT 1) singleton LEFT JOIN {table}.report_cursor c ON {atKeyExpr "c"} WHERE {guard}"

private def priorBatch (l : Transfer grouped) (g : Grant) (p : Position) (names : Array (List String)) :
    IO (Std.HashMap (List String) (Journal.ReportAt (Iets.Report × String))) := do
  if p.next == 0 || names.isEmpty then return {}
  let sql ← IO.ofExcept (priorBatchStatement l.policy g names)
  let #[cursorJson, rowsJson] ← Hydra.Sql.decodeJsonArr "missing prior report batch" (← l.tx sql true)
    | throw (IO.userError "missing prior report batch")
  let snapshot ← IO.ofExcept (parse cursorJson.compress)
  unless snapshot.position = p do throw (IO.userError "changed report frontier")
  let entries ← IO.ofExcept rowsJson.getArr?
  let mut result : Std.HashMap (List String) (Journal.ReportAt (Iets.Report × String)) := {}
  for entry in entries do
    let #[idxJson, ordinalJson, reportJson] ← IO.ofExcept entry.getArr?
      | throw (IO.userError "invalid prior report entry")
    let idx ← IO.ofExcept (Lean.fromJson? (α := Nat) idxJson)
    let some name := names[idx]? | throw (IO.userError "crossed prior report index")
    if result.contains name then throw (IO.userError "ambiguous prior report")
    let ordinal ← IO.ofExcept (PostgresSql.parseCanonicalNat "invalid checkpoint ordinal"
      "noncanonical checkpoint ordinal" (← IO.ofExcept (Lean.fromJson? ordinalJson)))
    let bytes ← IO.ofExcept (PostgresSql.decodeHex "invalid report bytes" (← IO.ofExcept (Lean.fromJson? reportJson)))
    let event ← IO.ofExcept (IetsJournal.decodeReport bytes)
    unless ordinal < p.next && event.1.name == name do throw (IO.userError "crossed report index")
    result := result.insert name (Journal.ReportAt.mk ordinal event)
  return result

private def advancePrefix (l : Transfer grouped) (g : Grant) (work : Descriptor)
    (before : Position) (page : Page) : IO Unit := do
  unless !page.reports.isEmpty && page.reports.size ≤ 256 &&
      page.reports.all (fun row => row.report.1.name != l.rule.name) &&
      page.start == before.next && (← inventory l work).isEmpty do
    throw (IO.userError "cannot skip a managed selection")
  let mut seen : Std.HashSet (List String) := {}
  let mut distinctNames : Array (List String) := #[]
  for row in page.reports do
    let name := row.report.1.name
    unless seen.contains name do
      seen := seen.insert name
      distinctNames := distinctNames.push name
  let priors ← priorBatch l g before distinctNames
  IO.ofExcept (compatibleBatch g work priors page.reports)
  preflight l.tx l.policy g true
  append l.tx l.policy g ⟨before, page⟩
  unless (← readback l.tx l.policy g ⟨before, page⟩).isSome do
    throw (IO.userError "unconfirmed managed prefix")

private def nextPageBatched (l : Transfer grouped) (work : Descriptor) (g : Grant)
    {id : JournalAuthority.Id} (route : Protected ε id) : IO (Option Page) := do
  let pageLimit := 128
  let snapshot ← IO.ofExcept (parse (← l.tx (← IO.ofExcept (latestStatement l.policy g)) true))
  let mut before := snapshot.position
  let mut start ← IO.ofExcept (resume l work snapshot)
  if start == before.next && before.exhausted then return none
  repeat
    let page ← match ← Remote.pollFresh (IetsJournal.reader route.reader.reader)
        work.attempt work.source start before.terminal pageLimit with
      | .ok page => pure page
      | .error .unknownAttempt =>
        if start == 0 && before.next == 0 && before.terminal.isNone then return none
        throw (IO.userError "failed managed report lookup")
      | .error _ => throw (IO.userError "failed managed report lookup")
    if page.reports.isEmpty && page.terminal.isNone && start == before.next then return none
    if page.reports.isEmpty && start == before.next && before.terminal.isNone &&
        page.terminal.any (fun m => m.reportCount == before.next) then
      unless (← inventory l work).isEmpty do
        throw (IO.userError "cannot skip a managed selection")
      preflight l.tx l.policy g true
      append l.tx l.policy g ⟨before, page⟩
      unless (← readback l.tx l.policy g ⟨before, page⟩).isSome do
        throw (IO.userError "unconfirmed managed prefix")
      return none
    if page.reports.isEmpty then throw (IO.userError "missing selected report")
    match page.reports.findIdx? (fun row => row.report.1.name == l.rule.name) with
    | some idx =>
      let some selected := page.reports[idx]? | throw (IO.userError "missing selected report")
      if idx > 0 then
        let prefixPage : Page :=
          ⟨page.attempt, page.source, page.start, page.reports.extract 0 idx, before.terminal⟩
        advancePrefix l g work before prefixPage
      return some ⟨page.attempt, page.source, selected.ordinal, #[selected], page.terminal⟩
    | none =>
      advancePrefix l g work before page
      let nextPos : Position := ⟨before.next + page.reports.size, page.terminal⟩
      if page.reports.size < pageLimit || nextPos.exhausted then
        return none
      before := nextPos
      start := nextPos.next
  return none

/-- Batched fast-forward delivery parameterized on `grouped`: single-worker
transfers validate and retain one offer (`Call`), while grouped transfers
validate and enroll the full placement set (`Key`). -/
public def deliverTransferBatched {Choice : Type} (l : Transfer grouped) (render : Render)
    (g : Grant) {id : JournalAuthority.Id} (route : Protected ε id)
    (prepare : IO Descriptor) (validate : SelectedIntent → IO Choice)
    (verifyMsg : String) (retain : SelectedIntent → Choice → Key → IO (ChildHandle grouped))
    (afterConfirm : SelectedIntent → Key → IO Unit := fun _ _ => pure ()) :
    IO (Option (SelectedIntent × ChildHandle grouped)) :=
  deliverTransferWith (fun work => nextPageBatched l work g route) l render g
    prepare validate verifyMsg
    (fun item choice key => return (item, ← retain item choice key))
    afterConfirm

/-- Batched fast-forward variant of `deliverIfReady`: skips contiguous leading
prefixes of unselected rows (up to 128 reports per poll) in a single multi-row
checkpoint append while passing any selected row through the exact single-row
confirmation path. -/
public def deliverIfReadyBatched (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (Option (SelectedIntent × Call)) :=
  deliverIfReadyWith (fun work => nextPageBatched l work g route) l render g route

/-- Require the selected report, including when replaying a retained transfer. -/
public def deliver (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (SelectedIntent × Call) := do
  let some result ← deliverIfReady l render g route | throw (IO.userError "expected one evaluation report")
  return result

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm
