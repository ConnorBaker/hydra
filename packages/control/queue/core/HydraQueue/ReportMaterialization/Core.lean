module

public import Batteries.Data.Except
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraIngestion.Ingestion
public import HydraIngestion.Remote

/-! Register durable realization requests from the first accepted positive
binding at each name. The cursor retains the exact journal records. An
interpretation supplies the answer used for selecting work, and an observation
of positive answers supplies equality across reports for the same name.
-/

public section

namespace Hydra.Controller.ReportMaterialization

/-- A page that cannot advance the materialization state. A failed registration
may have committed, and earlier registrations for this page may have committed. -/
inductive Error where
  | remote (cause : Hydra.Evaluator.Remote.Error)
  | conflictingReport (ordinal : Nat) (name : List String)
  | closed (ordinal : Nat)
  | registrationConflict (ordinal : Nat)
  | registrationExhausted (ordinal : Nat)
  | registrationIO (ordinal : Nat) (cause : IO.Error)

namespace Core

open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator
open Hydra.Evaluator.Ingestion (ReportTable)
open Hydra.Evaluator.Journal (Attempt Reader)
open Hydra.Realization.Registration (Intent)
open Hydra.Controller.RealizationHandoff (Registry)

variable {Source Id InputKey Provenance Event Job Diagnostic Terminal Observation Selection Evidence : Type}

/-- A local failure to apply a page or continue polling. -/
inductive ReadError where
  | wrongBinding
  | materialization (cause : Error)
  | polling (cause : Remote.Error)
  | io (cause : IO.Error)

/-- A positive binding and the identity of the journal report that supplied it. -/
structure AcceptedReport (Id InputKey Provenance Job : Type) where
  /-- The evaluation attempt in which the binding was accepted. -/
  attempt : Attempt
  /-- The original observation of the input. -/
  source : InputObservation Id InputKey Provenance
  /-- The ordinal of the first accepted report at this name. -/
  ordinal : Nat
  /-- The name at which the job was reported. -/
  name : List String
  /-- The accepted positive answer. -/
  job : Job

/-- The consumed prefix and its accepted observation. Resume with this state
after a successful step, or reconstruct it by replaying from ordinal zero. -/
structure State (Source Id InputKey Provenance Event Job Diagnostic Terminal : Type) where
  private mk ::
  /-- The consumed prefix, including the exact contents needed to check replay. -/
  cursor : Remote.Cursor Source Event Terminal
  /-- The first accepted answers and the original input observation. -/
  table : ReportTable Id InputKey Provenance Job Diagnostic Terminal

/-- Start from zero using the encoding of the original input expected in every
page. The caller supplies the verified input observation and its binding. -/
def State.initial (attempt : Attempt) (source : InputObservation Id InputKey Provenance)
    (encodeSource : InputObservation Id InputKey Provenance → Source) :
    State Source Id InputKey Provenance Event Job Diagnostic Terminal :=
  ⟨Remote.Cursor.initial attempt (encodeSource source), ReportTable.initial source⟩

/-- The next state and the committed registrations acknowledged while applying
the page, including receipts recovered from an earlier attempt to apply it. -/
structure Progress (Source Id InputKey Provenance Event Job Diagnostic Terminal Selection Evidence : Type) where
  /-- The state that the caller can use for its next page. -/
  state : State Source Id InputKey Provenance Event Job Diagnostic Terminal
  /-- The durable registration keys and their original intents. -/
  registrations : Array (Intent Attempt (List String) Selection Evidence × Hydra.Completion.Key)

/-- Classify one interpreted journal row before attempting any registration.
Only a first positive binding supplies a citation. Compatible repetitions
retain the original table, including the order of the original outputs. -/
def selectRow [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (observe : Job → Observation) (attempt : Attempt)
    (table : ReportTable Id InputKey Provenance Job Diagnostic Terminal)
    (row : Journal.ReportAt (List String × Except Diagnostic Job)) :
    Except Error (ReportTable Id InputKey Provenance Job Diagnostic Terminal ×
      Option (AcceptedReport Id InputKey Provenance Job)) :=
  let (name, answer) := row.report
  let (disposition, accepted) := table.offer name answer
  match disposition with
  | .inserted => .ok (accepted, answer.toOption.map fun job =>
      ⟨attempt, accepted.source, row.ordinal, name, job⟩)
  | .duplicate => .ok (table, none)
  | .conflict =>
    if let (some (.ok prior), .ok offered) := (table.reports[name]?, answer) then
      if observe prior = observe offered then .ok (table, none)
      else .error (.conflictingReport row.ordinal name)
    else .error (.conflictingReport row.ordinal name)
  | .closed => .error (.closed row.ordinal)

/-- Form the exact registration request from the citation and chosen output.
Evidence construction and any failure it reports belong to the adapter. -/
def AcceptedReport.intent (report : AcceptedReport Id InputKey Provenance Job)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence)
    (selection : Selection) : Intent Attempt (List String) Selection Evidence :=
  ⟨⟨report.attempt, report.name, selection⟩, report.ordinal, evidence report selection⟩

/-- Apply already validated rows in order. Only names occurring in these rows
are consulted or changed, so a durable caller may supply the restriction of
its open table to those names. A failed registration leaves the input table
available for retry, including after a lost receipt. -/
def registerRows [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (registry : Registry Attempt (List String) Selection Evidence)
    (attempt : Attempt) (prior : ReportTable Id InputKey Provenance Job Diagnostic Terminal)
    (rows : Array (Journal.ReportAt Event))
    (select : AcceptedReport Id InputKey Provenance Job → Array Selection)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence)
    (onReceipt : Intent Attempt (List String) Selection Evidence → Hydra.Completion.Key → IO Unit :=
      fun _ _ => pure ()) :
    IO (Except Error (ReportTable Id InputKey Provenance Job Diagnostic Terminal ×
      Array (Intent Attempt (List String) Selection Evidence × Hydra.Completion.Key))) := do
  let mut table := prior
  let mut registrations := #[]
  for row in rows do
    let (accepted, selected) ← match selectRow observe attempt table ⟨row.ordinal, interpret row.report⟩ with
      | .ok result => pure result
      | .error cause => return .error cause
    table := accepted
    let some observation := selected | continue
    for selection in select observation do
      let intent := observation.intent evidence selection
      match ← (registry.ensure intent).toBaseIO with
      | .ok (.registered key) =>
        onReceipt intent key
        registrations := registrations.push (intent, key)
      | .ok .conflict => return .error (.registrationConflict row.ordinal)
      | .ok .exhausted => return .error (.registrationExhausted row.ordinal)
      | .error cause => return .error (.registrationIO row.ordinal cause)
  return .ok (table, registrations)

/-- Read and materialize one page. The interpretation and observation must
be stable for the attempt. The observation must distinguish positive answers
that justify different work. Equal positive observations at a name retain its
first accepted answer, ordinal and registrations. Diagnostics compare exactly.
The cursor compares exact journal records when an ordinal is repeated.

Notify the caller as each exact registration receipt arrives, even if a later
report or registration prevents advancing the page. A callback failure
propagates and leaves the prior checkpoint available. The caller can retry
from that checkpoint or replay the attempt from zero. A replay uses the same
selection and evidence for the accepted report, so `ensure` recovers its receipt.
Reader I/O failures propagate. A producer marker closes the table without
certifying absence. -/
def step [DecidableEq Source] [DecidableEq Event] [DecidableEq Job] [DecidableEq Diagnostic]
    [DecidableEq Terminal] [DecidableEq Observation]
    (reader : Reader Source Event Terminal) (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (registry : Registry Attempt (List String) Selection Evidence)
    (state : State Source Id InputKey Provenance Event Job Diagnostic Terminal) (limit : Nat)
    (select : AcceptedReport Id InputKey Provenance Job → Array Selection)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence)
    (onReceipt : Intent Attempt (List String) Selection Evidence → Hydra.Completion.Key → IO Unit :=
      fun _ _ => pure ()) :
    IO (Except Error (Progress Source Id InputKey Provenance Event Job Diagnostic Terminal Selection Evidence)) := do
  let progress ← match ← Remote.poll reader state.cursor limit with
    | .ok progress => pure progress
    | .error cause => return .error (.remote cause)
  let (accepted, registrations) ← match ← registerRows interpret observe registry state.cursor.attempt
      state.table progress.reports select evidence onReceipt with
    | .ok result => pure result
    | .error cause => return .error cause
  let mut table := accepted
  if let some outcome := progress.cursor.outcome then
    table := table.finish outcome
  return .ok ⟨⟨progress.cursor, table⟩, registrations⟩

/-- Scan validated rows purely with `selectRow` to collect intents and their
report ordinals up to the first `selectRow` error, if any. -/
def scanRows [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (attempt : Attempt) (prior : ReportTable Id InputKey Provenance Job Diagnostic Terminal)
    (rows : Array (Journal.ReportAt Event))
    (select : AcceptedReport Id InputKey Provenance Job → Array Selection)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence) :
    ReportTable Id InputKey Provenance Job Diagnostic Terminal ×
      Array (Intent Attempt (List String) Selection Evidence) ×
      Array Nat ×
      Option Error := _root_.Id.run do
  let mut table := prior
  let mut validIntents := #[]
  let mut ordinalByIntent := #[]
  let mut trailingError? : Option Error := none
  for row in rows do
    match selectRow observe attempt table ⟨row.ordinal, interpret row.report⟩ with
    | .error cause =>
      trailingError? := some cause
      break
    | .ok (accepted, selected) =>
      table := accepted
      if let some observation := selected then
        for selection in select observation do
          validIntents := validIntents.push (observation.intent evidence selection)
          ordinalByIntent := ordinalByIntent.push row.ordinal
  return (table, validIntents, ordinalByIntent, trailingError?)

/-- Like `registerRows`, but scans all valid rows first and enrolls their
intents with a single `registry.ensureBatch` call. Preserves sequential
short-circuiting on conflicts, exhaustion, and trailing `selectRow` errors. -/
def registerRowsBatch [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (registry : Registry Attempt (List String) Selection Evidence)
    (attempt : Attempt) (prior : ReportTable Id InputKey Provenance Job Diagnostic Terminal)
    (rows : Array (Journal.ReportAt Event))
    (select : AcceptedReport Id InputKey Provenance Job → Array Selection)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence)
    (onReceipt : Intent Attempt (List String) Selection Evidence → Hydra.Completion.Key → IO Unit :=
      fun _ _ => pure ()) :
    IO (Except Error (ReportTable Id InputKey Provenance Job Diagnostic Terminal ×
      Array (Intent Attempt (List String) Selection Evidence × Hydra.Completion.Key))) := do
  let (validTable, validIntents, ordinalByIntent, trailingError?) :=
    scanRows interpret observe attempt prior rows select evidence
  let mut registrations := #[]
  if !validIntents.isEmpty then
    let firstOrdinal := ordinalByIntent[0]?.getD 0
    let results ← match ← (registry.ensureBatch validIntents).toBaseIO with
      | .ok rs => pure rs
      | .error cause => return .error (.registrationIO firstOrdinal cause)
    let mut i := 0
    for result in results do
      let some intent := validIntents[i]? | break
      let ordinal := ordinalByIntent[i]?.getD intent.ordinal
      match result with
      | .registered key =>
        onReceipt intent key
        registrations := registrations.push (intent, key)
      | .conflict => return .error (.registrationConflict ordinal)
      | .exhausted => return .error (.registrationExhausted ordinal)
      i := i + 1
    if results.size < validIntents.size then
      throw (IO.userError "batch ensure returned fewer results than intents")
  if let some err := trailingError? then
    return .error err
  return .ok (validTable, registrations)

/-- Like `step`, but registers all intents discovered in the polled page via
`registerRowsBatch` (one `registry.ensureBatch` call per page). -/
def stepBatch [DecidableEq Source] [DecidableEq Event] [DecidableEq Job] [DecidableEq Diagnostic]
    [DecidableEq Terminal] [DecidableEq Observation]
    (reader : Reader Source Event Terminal) (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (registry : Registry Attempt (List String) Selection Evidence)
    (state : State Source Id InputKey Provenance Event Job Diagnostic Terminal) (limit : Nat)
    (select : AcceptedReport Id InputKey Provenance Job → Array Selection)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence)
    (onReceipt : Intent Attempt (List String) Selection Evidence → Hydra.Completion.Key → IO Unit :=
      fun _ _ => pure ()) :
    IO (Except Error (Progress Source Id InputKey Provenance Event Job Diagnostic Terminal Selection Evidence)) := do
  let progress ← match ← Remote.poll reader state.cursor limit with
    | .ok progress => pure progress
    | .error cause => return .error (.remote cause)
  let (accepted, registrations) ← match ← registerRowsBatch interpret observe registry state.cursor.attempt
      state.table progress.reports select evidence onReceipt with
    | .ok result => pure result
    | .error cause => return .error cause
  let mut table := accepted
  if let some outcome := progress.cursor.outcome then
    table := table.finish outcome
  return .ok ⟨⟨progress.cursor, table⟩, registrations⟩

/-- Decide which checkpoint survives the final notification for a successful
page. Empty registration batches require no notification. A throwing callback may already
have performed effects. It cannot authorize the new checkpoint. -/
def notify
    (checkpoint : State Source Id InputKey Provenance Event Job Diagnostic Terminal)
    (page : Progress Source Id InputKey Provenance Event Job Diagnostic Terminal Selection Evidence)
    (onRegistered : Progress Source Id InputKey Provenance Event Job Diagnostic Terminal Selection Evidence → IO Unit) :
    BaseIO (State Source Id InputKey Provenance Event Job Diagnostic Terminal × Except ReadError Unit) := do
  unless page.registrations.isEmpty do
    if let .error cause ← (onRegistered page).toBaseIO then
      return (checkpoint, .error (.io cause))
  return (page.state, .ok ())

/-- Consume one attempt until the counted prefix is complete or local
observation stops. A failed page or callback preserves the previous checkpoint.
Registrations already committed remain recoverable by exact replay. -/
def consume (initial : State Source Id InputKey Provenance Event Job Diagnostic Terminal)
    (apply : State Source Id InputKey Provenance Event Job Diagnostic Terminal →
      IO (Except ReadError (Progress Source Id InputKey Provenance Event Job Diagnostic Terminal Selection Evidence)))
    (polling : Remote.Polling)
    (onRegistered : Progress Source Id InputKey Provenance Event Job Diagnostic Terminal Selection Evidence → IO Unit :=
      fun _ => pure ()) :
    BaseIO (State Source Id InputKey Provenance Event Job Diagnostic Terminal × Except ReadError Terminal) := do
  let mut checkpoint := initial
  let mut idle := 0
  repeat
    let observed ← (do
      if ← polling.cancelled then return .error (.polling .cancelled)
      apply checkpoint :
      IO (Except ReadError (Progress Source Id InputKey Provenance Event Job Diagnostic Terminal Selection Evidence))).toBaseIO
    let page ← match observed with
      | .error cause => return (checkpoint, .error (.io cause))
      | .ok (.error cause) => return (checkpoint, .error cause)
      | .ok (.ok page) => pure page
    let (next, result) ← notify checkpoint page onRegistered
    if let .error cause := result then return (next, .error cause)
    let advanced := checkpoint.cursor.next < next.cursor.next
    checkpoint := next
    if let some outcome := checkpoint.cursor.outcome then return (checkpoint, .ok outcome)
    if advanced then
      idle := 0
    else
      if idle == polling.maxIdlePolls then
        return (checkpoint, .error (.polling .idleBudgetExhausted))
      idle := idle + 1
      if let .error cause ← polling.wait.toBaseIO then
        return (checkpoint, .error (.io cause))
  return (checkpoint, .error (.polling .cancelled))

end Core
end Hydra.Controller.ReportMaterialization
