module

public import HydraQueuePostgres.NamedEvaluationMaterialization
public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueue.NamedEvaluationMaterialization.Codec
public import HydraRegistryPostgres.RealizationRegistration
public import HydraEvaluation.IetsJournal.Reader
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.RegistrationAdmission.Identity
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open ReportMaterialization (observeJob)
open RealizationHandoff (SelectedIntent)

local notation "Config" => PostgresAdmission.Identity.Config
local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- One pinned selection for this ordinary ledger. -/
public def policy (c : Config) (rule : Rule) : Scope :=
  ⟨c.pin, c.pool, c.limits, .ordinary, (Lean.toJson ("first-report-v1", rule)).compress.toUTF8⟩

/-- Check the evaluator source, roster and caller enrollment on each checkpoint transaction. -/
public def ledger (source writer : Tx) (c : Config) : Tx :=
  let s := PostgresAdmission.Identity.scope source writer c
  PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer s) s

/-- Provision one first-report observer before admitting the evaluation. -/
public def install (source writer : Tx) (c : Config) (rule : Rule) : IO Unit := do
  (PostgresAdmission.Identity.scope source writer c).binding.verify
  unless JournalAuthority.valid rule.authority && Profiles.validKey rule.profile &&
      rule.placements.size == 1 do throw (IO.userError "expected one protected evaluation selection")
  provision (ledger source writer c) (policy c rule)

/-- Read the checkpoint without assuming the evaluation remains held. -/
public def cursor (source writer : Tx) (c : Config) (rule : Rule) (g : Grant) : IO Position :=
  position (ledger source writer c) (policy c rule) g

/-- Classify one positive row at a supplied checkpoint frontier. The
caller establishes that this name was absent from the consumed prefix. -/
public def classifyAt (start : Nat) (g : Grant) (rule : Rule) (render : Render) (page : Page) :
    Except String SelectedIntent := do
  let work ← g.work
  let range : Range := ⟨⟨start, none⟩, page⟩
  unless range.valid work && canonical range && work.authority == rule.authority &&
      work.profile == rule.profile do throw "invalid first evaluation report"
  let #[row] := page.reports | throw "expected one evaluation report"
  let table : Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic
      IetsJournal.TerminalOutcome := .initial ⟨g.call, work.source, work.authority⟩
  let .ok (_, some report) := ReportMaterialization.Core.selectRow observeJob work.attempt table
    ⟨row.ordinal, row.report.1.name, row.report.1.result⟩ | throw "missing first positive report"
  unless selectedOutputs #[rule] report.name report.job == #[rule.output] do
    throw "first report did not select this output"
  let bytes ← renderEvidence render #[rule] g.call.operation g.assignment report rule.output
  let some text := String.fromUTF8? bytes | throw "invalid citation"
  let citation ← Lean.Json.parse text
  let raw := Lean.toJson (g.call.request.claimant, g.call.request.descriptor, row.report.2)
  let bound := (citation.setObjVal! "firstEvaluation" raw).compress.toUTF8
  return report.intent (fun _ _ => bound) rule.output

/-- Ordinary first-report admission always starts at zero. -/
public def classify (g : Grant) (rule : Rule) (render : Render) (page : Page) :
    Except String SelectedIntent :=
  classifyAt 0 g rule render page

/-- Request the original child under the same source and allocator check
as the registration reads. Never provision a missing registry. -/
private def ensure (source : Tx) (c : Config) (item : SelectedIntent) :
    IO Hydra.Realization.Registration.Result :=
  PostgresRealizationRegistration.ensureUsing (fun sql ro => do
    source (← IO.ofExcept (PostgresAdmission.Identity.command c sql)) ro) item

/-- Recover the registered evaluator and the retained assignment with its
original policy before polling. -/
public def prepareAgainst (source writer : Tx) (c : Config) (rule : Rule) (state : Scope) (g : Grant)
    {id : JournalAuthority.Id} (route : Protected ε id) : IO Descriptor := do
  discard <| IO.ofExcept (NamedEvaluationConsumer.Postgres.select #[.bound route] g.call g.assignment)
  let work ← IO.ofExcept g.work
  unless work.authority == rule.authority && work.profile == rule.profile do
    throw (IO.userError "unselected evaluator")
  let some item ← PostgresAdmission.Identity.recover source writer c g.call
    | throw (IO.userError "missing evaluator enrollment")
  let .evaluation _ _ binding attempt := item.entry
    | throw (IO.userError "expected evaluation registration")
  unless attempt = work.attempt do throw (IO.userError "wrong evaluation attempt")
  IO.ofExcept (verifySelections binding #[rule])
  unless ← (PostgresAdmission.Identity.port source writer c 1).check g.call do
    throw (IO.userError "changed registration")
  discard <| position (ledger source writer c) state g
  return work

/-- Check the ordinary, same-source first-report policy before polling. -/
public def prepare (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    {id : JournalAuthority.Id} (route : Protected ε id) : IO Descriptor :=
  prepareAgainst source writer c rule (policy c rule) g route

/-- Decode one charged offer and compare the pinned worker configuration. -/
public def validateOffer (c : Config) (rule : Rule) (item : SelectedIntent) :
    IO (LiveAdmission.Placement UInt64 UInt64 String) := do
  let #[placement] := rule.placements | throw (IO.userError "expected one placement")
  let #[offer] ← (PostgresEnrollment.Entry.realization item).offers c.limits
    | throw (IO.userError "missing attributed offer")
  let (encoded, work) ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret offer.descriptor)
  let charged ← IO.ofExcept (ResourceReservation.Binding.encode ⟨encoded, placement.demand⟩)
  unless work.profile == placement.profile && work.originStore == some rule.originStore &&
      work.targetStore == some placement.targetStore && work.storeDir == some rule.storeDir &&
      offer.descriptor == charged do throw (IO.userError "changed child execution or demand")
  unless offer.id == placement.id && offer.worker == placement.worker &&
      offer.claimant == placement.claimant && offer.operation == placement.operation do
    throw (IO.userError "changed child placement")
  return offer

/-- Require a confirmed first-generation key on the selected realization source. -/
public def confirm (source : Tx) (c : Config) (item : SelectedIntent) : IO Key := do
  let .registered key ← ensure source c item | throw (IO.userError "unconfirmed original child")
  unless firstRealization ≤ key.request && key.generation == 0 do
    throw (IO.userError "unexpected child key")
  return key

/-- A managed visit may discover the first answer after the producer
has completed. Only a whole singleton history can be checked in one
first-page read. The caller has already classified the exact report. -/
public def needsAppendFor (destination : ResourceReservedPostgres.Mode) (tx : Tx) (state : Scope) (source : Tx) (c : Config)
    (g : Grant) (item : SelectedIntent) (page : Page) : IO Bool := do
  let p ← position tx state g
  let row : Range := ⟨⟨0, none⟩, {page with terminal := none}⟩
  unless p.terminal.isNone || decide (p.terminal = page.terminal) do
    throw (IO.userError "changed producer marker")
  unless p.next == 0 && p.terminal.isNone do
    unless (← readback tx state g row).isSome do throw (IO.userError "different first report")
  if page.terminal.isSome || p.next != 0 then
    let prior ← PostgresRealizationRegistration.byAttemptUsing (PostgresAdmission.Identity.read source c)
      item.origin.attempt
    let fresh := decide (destination = .managedWarm ∧ p = ⟨0, none⟩ ∧ prior = #[] ∧
      page.terminal = some ⟨1, .completed⟩ ∧ page.start = 0 ∧
      page.reports.toList.map (·.ordinal) = [0])
    unless prior.any (fun pair => decide (pair.1 = item)) || fresh do
      throw (IO.userError "missing original early registration")
  return p.next == 0

/-- Ordinary delivery requires an existing registration after seal or
prior progress, even before the replay. -/
public def needsAppendUsing (tx : Tx) (state : Scope) (source : Tx) (c : Config)
    (g : Grant) (item : SelectedIntent) (page : Page) : IO Bool :=
  needsAppendFor .ordinary tx state source c g item page

/-- Check the checkpoint and child on the ordinary ledger and source. -/
public def needsAppend (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    (item : SelectedIntent) (page : Page) : IO Bool :=
  needsAppendUsing (ledger source writer c) (policy c rule) source c g item page

private def record (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    (page : Page) (needed : Bool) : IO Unit :=
  if needed then append (ledger source writer c) (policy c rule) g ⟨⟨0, none⟩, page⟩
  else pure ()

/-- Read back the exact original bytes of the first row. This deliberately
asks only about that row, independently of any later terminal marker. -/
public def retained (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    (page : Page) : IO (Option Position) :=
  readback (ledger source writer c) (policy c rule) g ⟨⟨0, none⟩, {page with terminal := none}⟩

/-- Deliver a single selected first report. A retry reads exactly ordinal
zero again, including after a missing child receipt or checkpoint reply.
This action retains the child for admission without dispatching a worker. -/
public def deliver (source writer : Tx) (c : Config) (rule : Rule) (render : Render) (g : Grant)
    {id : JournalAuthority.Id} (route : Protected ε id) : IO (SelectedIntent × Call) := do
  let work ← prepare source writer c rule g route
  let .ok page ← Remote.pollFresh (IetsJournal.reader route.reader.reader) work.attempt work.source 0 none 1
    | throw (IO.userError "failed first report lookup")
  let item ← IO.ofExcept (classify g rule render page)
  let offer ← validateOffer c rule item
  let needed ← needsAppend source writer c rule g item page
  let key ← confirm source c item
  record source writer c rule g page needed
  unless (← retained source writer c rule g page).isSome do
    throw (IO.userError "unconfirmed first report")
  let call : Call := ⟨key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩
  PostgresAdmission.Identity.retain source writer c call ⟨.realization item, offer.id, offer.worker⟩
  return (item, call)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The actual guarded registration returned this key. The checkpoint
operation immediately following it appends only for an empty predecessor. -/
public def Recorded (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    (page : Page) (item : SelectedIntent) (key : Key) (needed : Bool) (s t : Token) : Prop :=
  ∃ u, ensure source c item s = .ok (.registered key) u ∧
    record source writer c rule g page needed u = .ok () t

private theorem confirmed {source : Tx} {c item key a b}
    (ok : confirm source c item a = .ok key b) :
    ensure source c item a = .ok (.registered key) b := by
  unfold confirm at ok
  obtain ⟨_, _, got, rest⟩ := Hydra.EST.bind_ok.mp ok
  split at rest
  · split at rest
    · cases rest; exact got
    · contradiction
  · contradiction

/-- An admitted child candidate has a confirmed receipt on the selected
intent, followed by exact first-row readback and retained enrollment. -/
public theorem delivered {source writer : Tx} {c rule render g} {id : JournalAuthority.Id}
    {route : Protected ε id} {a item child b}
    (ok : deliver source writer c rule render g route a = .ok (item, child) b) :
    ∃ work u page v offer w needed x y p z,
      prepare source writer c rule g route a = .ok work u ∧
      Remote.pollFresh (IetsJournal.reader route.reader.reader) work.attempt work.source
        0 none 1 u = .ok (.ok page) v ∧
      classify g rule render page = .ok item ∧
      validateOffer c rule item v = .ok offer w ∧
      needsAppend source writer c rule g item page w = .ok needed x ∧
      Recorded source writer c rule g page item child.key needed x y ∧
      retained source writer c rule g page y = .ok (some p) z ∧
      child = ⟨child.key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩ ∧
      PostgresAdmission.Identity.retain source writer c child
        ⟨.realization item, offer.id, offer.worker⟩ z = .ok () b := by
  unfold deliver at ok
  obtain ⟨_, _, ready, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, poll, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case h_2 => contradiction
  obtain ⟨_, _, name, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨selected, rfl⟩ := PostgresCursor.ofExcept_ok.mp name
  obtain ⟨_, _, valid, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, needed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, receipt, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨⟩, _, saved, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨pos, _, check, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases pos
  · contradiction
  simp only [Option.isSome_some, ↓reduceIte] at ok
  obtain ⟨⟨⟩, _, enrolled, done⟩ := Hydra.EST.bind_ok.mp ok
  cases done
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, ready, poll, selected, valid, needed,
    ⟨_, confirmed receipt, saved⟩, check, rfl, enrolled⟩

/-- Pair the original registered attempt with the protected endpoint,
selection and scoped checkpoint. A released grant remains readable. -/
public theorem prepared {source writer : Tx} {c rule g} {id : JournalAuthority.Id}
    {route : Protected ε id} {a work b}
    (ok : prepare source writer c rule g route a = .ok work b) :
    g.work = .ok work ∧
    ∃ endpoint item u scope request binding v pos,
      NamedEvaluationConsumer.Postgres.select #[.bound route] g.call g.assignment = .ok endpoint ∧
      PostgresAdmission.Identity.recover source writer c g.call a = .ok (some item) u ∧
      item.entry = .evaluation scope request binding work.attempt ∧
      verifySelections binding #[rule] = .ok () ∧
      (PostgresAdmission.Identity.port source writer c 1).check g.call u = .ok true v ∧
      cursor source writer c rule g v = .ok pos b := by
  unfold prepare prepareAgainst at ok
  obtain ⟨_, _, routeOk, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, choice, routeOk⟩ := Hydra.EST.bind_ok.mp routeOk
  cases routeOk
  obtain ⟨picked, rfl⟩ := PostgresCursor.ofExcept_ok.mp choice
  obtain ⟨_, _, parse, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨parsed, rfl⟩ := PostgresCursor.ofExcept_ok.mp parse
  split at ok
  case isFalse => contradiction
  obtain ⟨item?, _, saved, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain _ | item := item?
  · contradiction
  cases entry : item.entry
  case realization => simp only [entry] at ok; contradiction
  simp only [entry] at ok
  split at ok
  case isFalse => contradiction
  rename_i same
  obtain ⟨⟨⟩, _, policyOk, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨matched, rfl⟩ := PostgresCursor.ofExcept_ok.mp policyOk
  obtain ⟨checked, _, verified, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases checked
  · contradiction
  simp only [↓reduceIte] at ok
  obtain ⟨_, _, found, done⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, read, found⟩ := Hydra.EST.bind_ok.mp found
  cases found
  cases done
  rw [same] at entry
  exact ⟨parsed, _, _, _, _, _, _, _, _, picked, saved, entry, matched, verified, read⟩

/-- The checkpoint query on the source-bound ledger returned this
snapshot of the first ordinals. -/
public def Observed (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    (count : Nat) (p : Position) (rows : Rows) (a b : Token) : Prop :=
  ∃ sql reply, statement (policy c rule) g 0 count = .ok sql ∧
    ledger source writer c sql true a = .ok reply b ∧ parse reply = .ok ⟨p, rows⟩

/-- The readback after a receipt includes the original bytes at every
observed ordinal, with matching grant, source and producer coordinates. -/
public theorem observed {source writer : Tx} {c rule g page a p b}
    (ok : retained source writer c rule g page a = .ok (some p) b) :
    ∃ work, g.work = .ok work ∧ page.attempt = work.attempt ∧ page.source = work.source ∧
      page.start = 0 ∧ page.reports.size ≤ p.next ∧
      Observed source writer c rule g page.reports.size p
        (page.reports.toList.map fun row => (row.ordinal, row.report.2.toUTF8)) a b := by
  unfold retained at ok
  obtain ⟨w, sql, reply, rows, decoded, _, _, valid, formed, ran, parsed, matched⟩ :=
    readback_iff.mp ok
  obtain ⟨attempt, binding, start, same, _, bound, _⟩ := Range.retained valid matched
  subst rows
  simp only [Range.after, Nat.zero_add] at bound formed
  exact ⟨w, decoded, attempt, binding, start, bound, sql, reply, formed, ran, parsed⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early
