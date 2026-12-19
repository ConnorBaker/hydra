module

public import HydraQueuePostgres.NamedEvaluationMaterialization
public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueue.NamedEvaluationMaterialization.Codec
public import HydraQueue.NamedEvaluationMaterialization.Delivery
public import HydraRegistryPostgres.RealizationRegistration
public import HydraEvaluation.IetsJournal.Reader
import HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.RegistrationAdmission.Identity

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
public def ensure (source : Tx) (c : Config) (item : SelectedIntent) :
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

/-- Ordinary delivery requires an existing registration after seal or
prior progress, even before the replay. -/
public def needsAppendUsing (tx : Tx) (state : Scope) (source : Tx) (c : Config)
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
    unless prior.any (fun pair => decide (pair.1 = item)) do
      throw (IO.userError "missing original early registration")
  return p.next == 0

/-- Check the checkpoint and child on the ordinary ledger and source. -/
public def needsAppend (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    (item : SelectedIntent) (page : Page) : IO Bool :=
  needsAppendUsing (ledger source writer c) (policy c rule) source c g item page

private def predecessor (needed : Bool) : Option Position :=
  if needed then some ⟨0, none⟩ else none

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
  let tx := ledger source writer c
  let state := policy c rule
  let some result ← Delivery.deliverM {
      prepare := prepare source writer c rule g route
      poll := fun work => do
        let .ok page ← Remote.pollFresh (IetsJournal.reader route.reader.reader)
            work.attempt work.source 0 none 1
          | throw (IO.userError "failed first report lookup")
        return some page
      classify := fun page => IO.ofExcept (classify g rule render page)
      validate := validateOffer c rule
      originalPage := fun page item => originalPage tx state g page item.evidence
      ticket := fun item page => needsAppend source writer c rule g item page
      accept := fun needed page item => accept tx state g (predecessor needed) page item.evidence
      confirm := confirm source c
      finish := fun needed page item => finish tx state g (predecessor needed) page item.evidence
      verify := fun page => do
        unless (← retained source writer c rule g page).isSome do
          throw (IO.userError "unconfirmed first report")
      retain := fun item offer key => do
        let call : Call := ⟨key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩
        PostgresAdmission.Identity.retain source writer c call ⟨.realization item, offer.id, offer.worker⟩
        return (item, call)
    }
    | throw (IO.userError "failed first report lookup")
  return result

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early
