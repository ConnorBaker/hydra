module

public import HydraCompletionApi.Store
public import HydraEvaluationApi.Capture
public import HydraEvaluationApi.Remote

/-! Run a granted evaluation attempt and observe its durable seal. Report
consumers can read the journal independently while this work is in progress.
-/

namespace Hydra.Controller.EvaluationWork

open Hydra.Completion (Key)
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader Store Terminal)

variable {Input Report RecordedOutcome Event Job Diagnostic Outcome OperationId Claimant : Type}

/-- The caller's explicit attempt identity and its immutable journal binding.
The input includes the source attribution and effective parameters that the
backend uses to run this attempt. A new run needs a fresh attempt identity. -/
public structure Descriptor (Input : Type) where
  /-- Identity of this particular run of the logical evaluation. -/
  attempt : Attempt
  /-- The original inputs as recorded in the granted dispatch and the journal. -/
  input : Input
  deriving DecidableEq, Repr

/-- Evidence for accepting the result of an evaluation work item. The marker
records the producer outcome and the number of committed report records. -/
public structure Evidence (Input RecordedOutcome : Type) where
  /-- The original dispatch inputs and attempt. -/
  descriptor : Descriptor Input
  /-- The committed outcome and exclusive bound on ordinal positions. -/
  terminal : Terminal RecordedOutcome

/-- The result of checking the seal for the named attempt. -/
public inductive Observation (Input RecordedOutcome : Type) where
  /-- The attempt is bound and its outcome remains open for observation. -/
  | pending
  /-- The attempt has a committed outcome. Coverage is a separate observation. -/
  | sealed (evidence : Evidence Input RecordedOutcome)

/-- Failures of executing or recovering the designated attempt. -/
public inductive Error where
  | capture (cause : Capture.Error)
  | read (cause : Remote.Error)
  | readIO (cause : IO.Error)
  | missingOutcome

/-- Check one bounded page for a committed marker. The journal itself attests
the marker and its count. This observation does not require the worker to
read the entire report history. The caller can inspect a known attempt even
after completion removed its dispatch from the inventory. -/
public def observe [DecidableEq Input] [DecidableEq RecordedOutcome]
    (reader : Reader Input Report RecordedOutcome) (descriptor : Descriptor Input) :
    IO (Except Remote.Error (Observation Input RecordedOutcome)) := do
  -- A single fresh page has no overlap to compare and can already carry the seal.
  return (← Remote.pollFresh reader descriptor.attempt descriptor.input 0 none 1).map fun page =>
    match page.terminal with
    | none => .pending
    | some terminal => .sealed ⟨descriptor, terminal⟩

/-- Let the winner of the attempt's original binding run its producer. A later
call for the same binding reads the journal and can recover an existing seal.
An existing open attempt remains pending. Replacing an abandoned run requires
a fresh attempt identity supplied by the caller.

The producer delivers events serially, stops on a consumer exception and
finishes all callbacks before returning or raising an I/O error. Capture
needs the encoded events and terminal projection only. -/
public def runStream [DecidableEq Input] [DecidableEq RecordedOutcome]
    (store : Store Input Report RecordedOutcome) (descriptor : Descriptor Input)
    (start : Input → (Event → IO Unit) → IO Outcome) (encode : Event → Report)
    (observeTerminal : Outcome → Option RecordedOutcome) :
    BaseIO (Except Error (Observation Input RecordedOutcome)) := ExceptT.run do
  let outcome ← match ← Capture.runStream store descriptor.attempt descriptor.input (start descriptor.input) encode observeTerminal with
    | .error cause => throw (.capture cause)
    | .ok outcome => pure outcome
  match outcome with
  | .existing =>
    let result ← match ← (observe store.reader descriptor).toBaseIO with
      | .error cause => throw (.readIO cause)
      | .ok result => pure result
    ExceptT.mk (pure (result.mapError Error.read))
  | .unsealed _ _ => return .pending
  | .sealed count outcome =>
    let some recorded := observeTerminal outcome | throw .missingOutcome
    return .sealed ⟨descriptor, ⟨count, recorded⟩⟩

/-- Capture a named-job backend using only its producer stream. -/
public def run [DecidableEq Input] [DecidableEq RecordedOutcome]
    (store : Store Input Report RecordedOutcome) (descriptor : Descriptor Input)
    (start : Input → Backend Event Job Diagnostic Outcome) (encode : Event → Report)
    (observeTerminal : Outcome → Option RecordedOutcome) :
    BaseIO (Except Error (Observation Input RecordedOutcome)) :=
  runStream store descriptor (fun input => (start input).run) encode observeTerminal

private def Error.asIOError : Error → IO.Error
  | .capture (.beginFailed cause) | .capture (.appendFailed _ cause)
  | .capture (.evaluatorFailed _ cause) | .capture (.sealFailed _ cause)
  | .readIO cause => cause
  | .capture .beginConflict => IO.userError "evaluation attempt already has a different input binding"
  | .capture (.appendRejected ordinal receipt) =>
    IO.userError s!"evaluation journal rejected report at ordinal {ordinal}: {repr receipt}"
  | .capture (.sealRejected count receipt) =>
    IO.userError s!"evaluation journal rejected terminal count {count}: {repr receipt}"
  | .read cause => IO.userError s!"unable to recover evaluation attempt: {repr cause}"
  | .missingOutcome => IO.userError "evaluation seal did not retain a terminal outcome"

/-- Worker callback for recoverable dispatch. A pending attempt supplies no
evidence and leaves completion pending. The recoverable runner applies the
caller policy to a seal and resolves with the dispatch's original authority. The
producer follows the serial callback contract of `runStream`. -/
public def workStream [DecidableEq Input] [DecidableEq RecordedOutcome]
    (store : Store Input Report RecordedOutcome)
    (start : Input → (Event → IO Unit) → IO Outcome) (encode : Event → Report)
    (observeTerminal : Outcome → Option RecordedOutcome) (_key : Key)
    (dispatch : Dispatch OperationId Claimant (Descriptor Input)) : IO (Option (Evidence Input RecordedOutcome)) := do
  match ← runStream store dispatch.descriptor start encode observeTerminal with
  | .error cause => throw cause.asIOError
  | .ok .pending => return none
  | .ok (.sealed evidence) => return some evidence

/-- Adapt a named-job backend to the recoverable dispatch callback. -/
public def work [DecidableEq Input] [DecidableEq RecordedOutcome]
    (store : Store Input Report RecordedOutcome)
    (start : Input → Backend Event Job Diagnostic Outcome) (encode : Event → Report)
    (observeTerminal : Outcome → Option RecordedOutcome) (_key : Key)
    (dispatch : Dispatch OperationId Claimant (Descriptor Input)) : IO (Option (Evidence Input RecordedOutcome)) :=
  workStream store (fun input => (start input).run) encode observeTerminal _key dispatch

end Hydra.Controller.EvaluationWork
