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

/-- A single configured transfer from an ordinary evaluator to a managed worker. -/
public structure Link where
  /-- Owner of the original grant and report checkpoint. -/
  evaluator : Ledger
  /-- Sole owner of the realization registration and proposal. -/
  destination : Ledger
  /-- Wire history, reservation scope and claimant for eventual Start. -/
  route : Hydra.Agent.NamedAuthority.Route
  /-- First name, output and single charged placement. -/
  rule : Rule

private def Link.tx (l : Link) :=
  Early.ledger l.evaluator.source l.evaluator.writer l.evaluator.config

private def Link.target (l : Link) :=
  PostgresAdmission.Identity.scope l.destination.source l.destination.writer l.destination.config .managedWarm

private def Link.policy (l : Link) : Scope :=
  let e := l.evaluator
  let fromKey := (PostgresAdmission.Identity.scope e.source e.writer e.config).identity
  let target := (l.target.identity, l.route.history, l.route.scope, l.route.claimant)
  ⟨e.config.pin, e.config.pool, e.config.limits, .ordinary,
    (toJson ("managed-first-report-v1", fromKey, target, l.rule)).compress.toUTF8⟩

private def Link.verify (l : Link) : IO Unit := do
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

/-- Extend the ordinary citation and raw first line with both immutable
rosters, the Start audience and the original parent request and generation.
The ordinary citation already includes the operation and assignment, and
its firstEvaluation field contains the claimant and charged descriptor. -/
public def classify (l : Link) (render : Render) (g : Grant) (page : Page) :
    Except String SelectedIntent := do
  let item ← Early.classify g l.rule render page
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

private def firstPage (work : Descriptor) (snapshot : Snapshot) : Except String Page := do
  let [(0, bytes)] := snapshot.rows | throw "missing original report"
  unless snapshot.position.next > 0 do throw "unconfirmed report"
  let row ← IetsJournal.decodeReport bytes
  return ⟨work.attempt, work.source, 0, #[⟨0, row⟩], snapshot.position.terminal⟩

/-- Recover by child key without polling the producer, registering another
child or inserting a missing enrollment. Reconstruct the proposal from the
sole original raw row on the grant-bound checkpoint. -/
public def recover (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) (key : Key) : IO (SelectedIntent × Call) := do
  let work ← prepare l g route
  let sql ← IO.ofExcept (statement l.policy g 0 1)
  let snapshot ← IO.ofExcept (parse (← l.tx sql true))
  let page ← IO.ofExcept (firstPage work snapshot)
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
    statement l.policy g 0 1 = .ok sql ∧ l.tx sql true a = .ok reply u ∧
    parse reply = .ok snapshot ∧ firstPage work snapshot = .ok page ∧
    classify l render g page = .ok item ∧ Early.validateOffer l.destination.config l.rule item u = .ok offer v ∧
    child = proposal child.key offer ∧
    PostgresAdmission.Enrollment.recover (writer l) l.target child v = .ok (some (expected item offer)) w ∧
    PostgresEnrollment.lookup (PostgresAdmission.atKey read child) child.key w =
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

/-- Check checkpoint and destination observations for the previously
classified first row. This check alone does not register a child. -/
public def needsAppend (l : Link) (g : Grant) (item : SelectedIntent) (page : Page) : IO Bool :=
  Early.needsAppendFor .managedWarm l.tx l.policy l.destination.source l.destination.config g item page

/-- Transfer a first positive report. A fresh sealed transfer requires
the entire completed singleton journal and empty checkpoint and destination
observations. Retry uncertain registration on the same destination. -/
public def deliverIfReady (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (Option (SelectedIntent × Call)) := do
  let work ← prepare l g route
  let .ok page ← Remote.pollFresh (IetsJournal.reader route.reader.reader) work.attempt work.source 0 none 1
    | throw (IO.userError "failed managed first report lookup")
  if page.reports.isEmpty && page.terminal.isNone then return none
  let item ← IO.ofExcept (classify l render g page)
  let d := l.destination
  let offer ← Early.validateOffer d.config l.rule item
  let needed ← needsAppend l g item page
  let key ← Early.confirm d.source d.config item
  if needed then append l.tx l.policy g ⟨⟨0, none⟩, page⟩
  unless (← readback l.tx l.policy g ⟨⟨0, none⟩, {page with terminal := none}⟩).isSome do
    throw (IO.userError "unconfirmed managed first report")
  let child := proposal key offer
  PostgresAdmission.Identity.retainUsing .managedWarm d.source d.writer d.config child (expected item offer)
  return some (item, child)

/-- Require a first report, including when replaying a retained transfer. -/
public def deliver (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (SelectedIntent × Call) := do
  let some result ← deliverIfReady l render g route
    | throw (IO.userError "expected one evaluation report")
  return result

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm
