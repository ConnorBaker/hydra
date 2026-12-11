module

public import Hydra.Controller.RealizationHandoff
public import Hydra.Evaluator.IetsJournal
public import Hydra.Evaluator.Ingestion

/-! Register durable realization requests from the first accepted positive
binding at each name. The remote cursor and the accepted report table advance
together once the selected registrations for a page have been acknowledged.
-/

namespace Hydra.Controller.ReportMaterialization

open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator
open Hydra.Evaluator.Ingestion (ReportTable)
open Hydra.Evaluator.Journal (Attempt Reader)
open Hydra.Realization.Registration (Intent)
open Hydra.Controller.RealizationHandoff (Registry)

variable {Source Id InputKey Provenance Selection Evidence : Type}

/-- A positive binding and the identity of the journal report that supplied it. -/
public structure AcceptedReport (Id InputKey Provenance : Type) where
  /-- The evaluation attempt in which the binding was accepted. -/
  attempt : Attempt
  /-- The original observation of the input. -/
  source : InputObservation Id InputKey Provenance
  /-- The ordinal of the first accepted report at this name. -/
  ordinal : Nat
  /-- The name at which the job was reported. -/
  name : List String
  /-- The accepted positive answer. -/
  job : Iets.Job

/-- The consumed prefix and its accepted observation. Resume with this state
after a successful step, or reconstruct it by replaying from ordinal zero. -/
public structure State (Source Id InputKey Provenance : Type) where
  private mk ::
  /-- The consumed prefix, including the raw contents needed to check replay. -/
  cursor : Remote.Cursor Source (Iets.Report × String) IetsJournal.TerminalOutcome
  /-- The accepted answers and the original input observation. -/
  table : ReportTable Id InputKey Provenance Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome

/-- Start from zero using the encoding of the original input expected in every
page. The caller supplies the verified input observation and its binding. -/
public def State.initial (attempt : Attempt) (source : InputObservation Id InputKey Provenance)
    (encodeSource : InputObservation Id InputKey Provenance → Source) : State Source Id InputKey Provenance :=
  ⟨Remote.Cursor.initial attempt (encodeSource source), ReportTable.initial source⟩

/-- A page that cannot advance the materialization state. A failed registration
may have committed, and earlier registrations for this page may have committed. -/
public inductive Error where
  | remote (cause : Remote.Error)
  | conflictingReport (ordinal : Nat) (name : List String)
  | closed (ordinal : Nat)
  | registrationConflict (ordinal : Nat)
  | registrationExhausted (ordinal : Nat)
  | registrationIO (ordinal : Nat) (cause : IO.Error)

/-- The next state and the committed registrations acknowledged while applying
the page, including receipts recovered from an earlier attempt to apply it. -/
public structure Progress (Source Id InputKey Provenance Selection Evidence : Type) where
  /-- The state that the caller can use for its next page. -/
  state : State Source Id InputKey Provenance
  /-- The durable registration keys and their original intents. -/
  registrations : Array (Intent Attempt (List String) Selection Evidence × Hydra.Completion.Key)

/-- Read and materialize one page. Successful registrations precede the
returned cursor. Notify the caller as each exact receipt arrives, even if a
later report or registration prevents advancing the page. A callback failure
propagates and leaves the prior checkpoint available. The caller can retry
from that checkpoint or replay the attempt from zero. A replay uses the same
selection and evidence for the accepted report, so `ensure` recovers its receipt.
Reader I/O failures propagate. A producer marker closes the table without
certifying absence. -/
public def step [DecidableEq Source]
    (reader : Reader Source (Iets.Report × String) IetsJournal.TerminalOutcome)
    (registry : Registry Attempt (List String) Selection Evidence)
    (state : State Source Id InputKey Provenance) (limit : Nat)
    (select : AcceptedReport Id InputKey Provenance → Array Selection)
    (evidence : AcceptedReport Id InputKey Provenance → Selection → Evidence)
    (onReceipt : Intent Attempt (List String) Selection Evidence → Hydra.Completion.Key → IO Unit :=
      fun _ _ => pure ()) :
    IO (Except Error (Progress Source Id InputKey Provenance Selection Evidence)) := do
  let progress ← match ← Remote.poll reader state.cursor limit with
    | .ok progress => pure progress
    | .error cause => return .error (.remote cause)
  let mut table := state.table
  let mut registrations := #[]
  for row in progress.reports do
    let (report, _) := row.report
    let (disposition, accepted) := table.offer report.name report.result
    match disposition with
    | .inserted => table := accepted
    | .duplicate => continue
    | .conflict => return .error (.conflictingReport row.ordinal report.name)
    | .closed => return .error (.closed row.ordinal)
    let .ok job := report.result | continue
    let observation : AcceptedReport Id InputKey Provenance :=
      ⟨state.cursor.attempt, table.source, row.ordinal, report.name, job⟩
    for selection in select observation do
      let intent : Intent Attempt (List String) Selection Evidence :=
        ⟨⟨observation.attempt, observation.name, selection⟩, row.ordinal, evidence observation selection⟩
      match ← (registry.ensure intent).toBaseIO with
      | .ok (.registered key) =>
        onReceipt intent key
        registrations := registrations.push (intent, key)
      | .ok .conflict => return .error (.registrationConflict row.ordinal)
      | .ok .exhausted => return .error (.registrationExhausted row.ordinal)
      | .error cause => return .error (.registrationIO row.ordinal cause)
  if let some outcome := progress.cursor.outcome then
    table := table.finish outcome
  return .ok ⟨⟨progress.cursor, table⟩, registrations⟩

end Hydra.Controller.ReportMaterialization
