module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Early
public import HydraWorker.NamedAuthority
import HydraWorker.ReservationScope.Core
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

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

/-- One shared wire history and execution scope. A worker is chosen only by the ledger. -/
public structure Fleet where
  history : String
  scope : String

/-- A single worker and a whole fleet are disjoint audiences. -/
public abbrev Audience : Bool → Type
  | false => Hydra.Agent.NamedAuthority.Route
  | true => Fleet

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

private def Transfer.tx (l : Transfer grouped) :=
  Early.ledger l.evaluator.source l.evaluator.writer l.evaluator.config

private def Transfer.target (l : Transfer grouped) :=
  PostgresAdmission.Identity.scope l.destination.source l.destination.writer l.destination.config .managedWarm

private def Transfer.policy (l : Transfer grouped) : Scope :=
  let e := l.evaluator
  let fromKey := (PostgresAdmission.Identity.scope e.source e.writer e.config).identity
  let bytes := match grouped, l with
    | false, link =>
      let target := (link.target.identity, link.route.history, link.route.scope, link.route.claimant)
      toJson ("managed-first-report-v1", fromKey, target, link.rule)
    | true, link =>
      let target := (link.target.identity, link.route.history, link.route.scope)
      toJson ("managed-first-report-group-v2", fromKey, target, link.rule)
  ⟨e.config.pin, e.config.pool, e.config.limits, .ordinary, bytes.compress.toUTF8⟩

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
  let some text := String.fromUTF8? item.evidence | throw "invalid warm citation"
  let citation ← Lean.Json.parse text
  let parent := toJson (Hydra.Sql.encodeBlob l.policy.policy, g.call.key.request, g.call.key.generation)
  return {item with evidence := (citation.setObjVal! "managedEvaluation" parent).compress.toUTF8}

private def prepare (l : Link) (g : Grant) {id : JournalAuthority.Id} (route : Protected ε id) :
    IO Descriptor := do
  l.verify
  let e := l.evaluator
  Early.prepareAgainst e.source e.writer e.config l.rule l.policy g route

local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String

private def proposal (key : Key) (offer : Offer) : Call :=
  ⟨key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩

private def expected (item : SelectedIntent) (offer : Offer) : PostgresAdmission.Expected :=
  ⟨.realization item, offer.id, offer.worker⟩

private def writer (l : Link) := PostgresAdmission.Identity.ledger l.destination.writer l.target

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
  let row ← IetsJournal.decodeReport bytes
  return ⟨work.attempt, work.source, ordinal, #[⟨ordinal, row⟩], snapshot.position.terminal⟩

/-- Recover by child key without polling the producer, registering another
child or inserting a missing enrollment. Reconstruct the proposal from the
last retained raw row on the grant-bound checkpoint. -/
public def recover (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) (key : Key) : IO (SelectedIntent × Call) := do
  let work ← prepare l g route
  let sql ← IO.ofExcept (latestStatement l.policy g)
  let snapshot ← IO.ofExcept (parse (← l.tx sql true))
  let page ← IO.ofExcept (lastPage work snapshot)
  let item ← IO.ofExcept (classify l render g page)
  let offer ← Early.validateOffer l.destination.config l.rule item
  let child := proposal key offer
  check l child (expected item offer)
  return (item, child)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- An exact observation of the grant-bound row and its attribution,
followed by the immutable enrollment and the independent by-key answer. -/
public def Confirmed (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) (item : SelectedIntent) (child : Call) (s t : Token) : Prop :=
  let read := PostgresAdmission.Identity.read l.destination.source l.destination.config
  ∃ work a sql reply snapshot page offer u v w x,
    prepare l g route s = .ok work a ∧
    latestStatement l.policy g = .ok sql ∧ l.tx sql true a = .ok reply u ∧
    parse reply = .ok snapshot ∧ lastPage work snapshot = .ok page ∧
    classify l render g page = .ok item ∧ Early.validateOffer l.destination.config l.rule item u = .ok offer v ∧
    child = proposal child.key offer ∧
    PostgresAdmission.Enrollment.recover (writer l) l.target child v = .ok (some (expected item offer)) w ∧
    PostgresEnrollment.lookup (PostgresAdmission.atKey read child) child.key none w =
      .ok (some (.realization item)) x ∧
    ∃ offers y, (PostgresEnrollment.Entry.realization item).offers l.target.limits x = .ok offers y ∧
      (∃ p ∈ offers, p.id = offer.id ∧ p.worker = offer.worker ∧ p.operation = child.operation ∧
        p.claimant = child.request.claimant ∧ p.descriptor = child.request.descriptor) ∧
      ∃ view z, l.target.binding.observe y = .ok view z ∧ l.target.binding.permitted view ∧
        l.target.binding.authorize z = .ok l.target.binding.expected t

/-- The retained proposal and current registration agree on exactly the
intent reconstructed from the evaluator checkpoint, at the requested key. -/
public theorem recovered {l : Link} {render g} {id : JournalAuthority.Id} {route : Protected ε id}
    {key s item child t}
    (ok : recover l render g route key s = .ok (item, child) t) :
    child.key = key ∧ child.request.expected = none ∧
    Confirmed l render g route item child s t := by
  unfold recover at ok
  obtain ⟨work, _, ready, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, query, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨formed, rfl⟩ := PostgresCursor.ofExcept_ok.mp query
  obtain ⟨_, _, ran, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, decoded, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨parsed, rfl⟩ := PostgresCursor.ofExcept_ok.mp decoded
  obtain ⟨_, _, first, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨page, rfl⟩ := PostgresCursor.ofExcept_ok.mp first
  obtain ⟨_, _, bound, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨selected, rfl⟩ := PostgresCursor.ofExcept_ok.mp bound
  obtain ⟨_, _, checked, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨⟩, _, joined, done⟩ := Hydra.EST.bind_ok.mp ok
  cases done
  unfold check at joined
  obtain ⟨_, _, saved, joined⟩ := Hydra.EST.bind_ok.mp joined
  split at joined
  case isFalse => contradiction
  rename_i same
  rw [same] at saved
  obtain ⟨b, _, validated, done⟩ := Hydra.EST.bind_ok.mp joined
  cases b
  · contradiction
  simp only [↓reduceIte] at done
  cases done
  obtain ⟨_, _, _, _, _, found, offers, fresh, exactOffer, observed, permitted, authorized⟩ :=
    PostgresEnrollment.checked validated
  exact ⟨rfl, fresh, work, _, _, _, _, _, _, _, _, _, _, ready, formed, ran, parsed, page, selected,
    checked, rfl, saved, found, _, _, offers, exactOffer, _, _, observed, permitted, authorized⟩

private def inventory (l : Transfer grouped) (work : Descriptor) :=
  let d := l.destination
  PostgresRealizationRegistration.byAttemptUsing (PostgresAdmission.Identity.read d.source d.config)
    work.attempt

/-- Recheck the first occurrence by raw bytes and ordinal, including a
second point read independent of the name index. -/
private def prior (l : Transfer grouped) (g : Grant) (work : Descriptor) (p : Position) (name : List String) :
    IO (Option (Journal.ReportAt (Iets.Report × String))) := do
  let sql ← IO.ofExcept (priorStatement l.policy g name)
  let snapshot ← IO.ofExcept (parse (← l.tx sql true))
  unless snapshot.position = p do throw (IO.userError "changed report frontier")
  if snapshot.rows.isEmpty then return none
  let [(ordinal, bytes)] := snapshot.rows | throw (IO.userError "ambiguous prior report")
  let event ← IO.ofExcept (IetsJournal.decodeReport bytes)
  unless ordinal < p.next && event.1.name == name do throw (IO.userError "crossed report index")
  let row := Journal.ReportAt.mk ordinal event
  let page : Page := ⟨work.attempt, work.source, ordinal, #[row], none⟩
  unless (← readback l.tx l.policy g ⟨⟨ordinal, none⟩, page⟩) = some p do
    throw (IO.userError "changed prior report")
  return some row

/-- Preserve the first accepted job or diagnostic for this name.
An unrelated conflicting report still blocks advancement. -/
private def compatible (g : Grant) (work : Descriptor)
    (first : Option (Journal.ReportAt (Iets.Report × String)))
    (row : Journal.ReportAt (Iets.Report × String)) : Except String Unit := do
  let mut table : Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic
      IetsJournal.TerminalOutcome := .initial ⟨g.call, work.source, work.authority⟩
  for event in first.toList ++ [row] do
    let .ok (next, _) := ReportMaterialization.Core.selectRow ReportMaterialization.observeJob
      work.attempt table ⟨event.ordinal, event.report.1.name, event.report.1.result⟩
      | throw "conflicting managed evaluation report"
    table := next

/-- The last retained selection is replayed in place. An unselected
prefix continues at its exclusive frontier. -/
public def resume (l : Transfer grouped) (work : Descriptor) (snapshot : Snapshot) : Except String Nat := do
  if snapshot.position.next == 0 then
    unless snapshot.rows.isEmpty do throw "unexpected initial report"
    return 0
  let page ← lastPage work snapshot
  let [row] := page.reports.toList | throw "missing frontier report"
  return if row.report.1.name == l.rule.name then row.ordinal else snapshot.position.next

/-- Confirm one unrelated row without granting permission to pass a
previously selected child, including after a lost registration reply. -/
private def advance (l : Transfer grouped) (g : Grant) (work : Descriptor) (before : Position)
    (page : Page) : IO Unit := do
  let [row] := page.reports.toList | throw (IO.userError "expected one report")
  unless row.report.1.name != l.rule.name && page.start == before.next &&
      (← inventory l work).isEmpty do throw (IO.userError "cannot skip a managed selection")
  let first ← prior l g work before row.report.1.name
  IO.ofExcept (compatible g work first row)
  preflight l.tx l.policy g true
  append l.tx l.policy g ⟨before, page⟩
  unless (← readback l.tx l.policy g ⟨before, page⟩).isSome do
    throw (IO.userError "unconfirmed managed prefix")

private def nextPage (l : Transfer grouped) (work : Descriptor) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (Option Page) := do
  let sql ← IO.ofExcept (latestStatement l.policy g)
  let snapshot ← IO.ofExcept (parse (← l.tx sql true))
  let start ← IO.ofExcept (resume l work snapshot)
  let .ok page ← Remote.pollFresh (IetsJournal.reader route.reader.reader)
    work.attempt work.source start snapshot.position.terminal 1
    | throw (IO.userError "failed managed report lookup")
  if page.reports.isEmpty && page.terminal.isNone && start == snapshot.position.next then return none
  let some row := page.reports[0]? | throw (IO.userError "missing selected report")
  if row.report.1.name != l.rule.name then
    advance l g work snapshot.position page
    return none
  return some page

/-- Keep ordinal-zero recovery independent of the later name index. -/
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
  unless (p.terminal.isNone || decide (p.terminal = page.terminal)) &&
      page.terminal.all (fun m => page.start < m.reportCount) do
    throw (IO.userError "invalid producer marker")
  if p.next == page.start then
    unless (← earlier l g work p).isNone do throw (IO.userError "earlier selected name")
    let rows ← inventory l work
    unless rows.any (fun pair => decide (pair.1 = item)) ||
        (rows.isEmpty && page.terminal.all (fun m => decide (m.outcome = .completed))) do
      throw (IO.userError "unconfirmed managed selection")
    return some p
  unless (← inventory l work).any (fun pair => decide (pair.1 = item)) do
    throw (IO.userError "missing managed registration")
  unless p.next == page.start + 1 do throw (IO.userError "changed managed selection")
  if page.start != 0 then
    let some original ← prior l g work p l.rule.name | throw (IO.userError "missing retained selection")
    unless original.ordinal == page.start do throw (IO.userError "changed selected ordinal")
  unless (← readback l.tx l.policy g ⟨⟨page.start, none⟩, {page with terminal := none}⟩) = some p do
    throw (IO.userError "different retained selection")
  return none

/-- Transfer the selected positive report. Retry uncertain registration
on the same destination and keep the citation independent of the seal. -/
public def deliverIfReady (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (Option (SelectedIntent × Call)) := do
  let work ← prepare l g route
  let some page ← nextPage l work g route | return none
  let item ← IO.ofExcept (classify l render g page)
  let d := l.destination
  let offer ← Early.validateOffer d.config l.rule item
  let page ← originalPage l.tx l.policy g page item.evidence
  let before ← appendFrom l g item page
  accept l.tx l.policy g before page item.evidence
  let key ← Early.confirm d.source d.config item
  finish l.tx l.policy g before page item.evidence
  unless (← readback l.tx l.policy g ⟨⟨page.start, none⟩, {page with terminal := none}⟩).isSome do
    throw (IO.userError "unconfirmed managed first report")
  let child := proposal key offer
  PostgresAdmission.Identity.retainUsing .managedWarm d.source d.writer d.config child (expected item offer)
  return some (item, child)

/-- Require the selected report, including when replaying a retained transfer. -/
public def deliver (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (SelectedIntent × Call) := do
  let some result ← deliverIfReady l render g route
    | throw (IO.userError "expected one evaluation report")
  return result

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm
