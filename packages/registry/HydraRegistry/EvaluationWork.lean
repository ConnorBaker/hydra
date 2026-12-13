module

public import HydraCompletionApi.Store
public import HydraEvaluation.Capture
public import HydraEvaluation.Remote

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
public def observe [DecidableEq Input] [DecidableEq Report] [DecidableEq RecordedOutcome]
    (reader : Reader Input Report RecordedOutcome) (descriptor : Descriptor Input) :
    IO (Except Remote.Error (Observation Input RecordedOutcome)) := do
  let cursor := Remote.Cursor.initial descriptor.attempt descriptor.input
  return (← Remote.poll reader cursor 1).map fun progress =>
    match progress.cursor.terminal with
    | none => .pending
    | some terminal => .sealed ⟨descriptor, terminal⟩

/-- Let the winner of the attempt's original binding run its producer. A later
call for the same binding reads the journal and can recover an existing seal.
An existing open attempt remains pending. Replacing an abandoned run requires
a fresh attempt identity supplied by the caller. -/
public def run [DecidableEq Input] [DecidableEq Report] [DecidableEq RecordedOutcome]
    (store : Store Input Report RecordedOutcome) (descriptor : Descriptor Input)
    (start : Input → Backend Event Job Diagnostic Outcome) (encode : Event → Report)
    (observeTerminal : Outcome → Option RecordedOutcome) :
    BaseIO (Except Error (Observation Input RecordedOutcome)) := do
  match ← Capture.run store descriptor.attempt descriptor.input (start descriptor.input) encode observeTerminal with
  | .error cause => return .error (.capture cause)
  | .ok .existing =>
    match ← (observe store.reader descriptor).toBaseIO with
    | .error cause => return .error (.readIO cause)
    | .ok result => return result.mapError Error.read
  | .ok (.unsealed _ _) => return .ok .pending
  | .ok (.sealed count outcome) =>
    let some recorded := observeTerminal outcome | return .error .missingOutcome
    return .ok (.sealed ⟨descriptor, ⟨count, recorded⟩⟩)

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
caller policy to a seal and resolves with the dispatch's original authority. -/
public def work [DecidableEq Input] [DecidableEq Report] [DecidableEq RecordedOutcome]
    (store : Store Input Report RecordedOutcome)
    (start : Input → Backend Event Job Diagnostic Outcome) (encode : Event → Report)
    (observeTerminal : Outcome → Option RecordedOutcome) (_key : Key)
    (dispatch : Dispatch OperationId Claimant (Descriptor Input)) : IO (Option (Evidence Input RecordedOutcome)) := do
  match ← run store dispatch.descriptor start encode observeTerminal with
  | .error cause => throw cause.asIOError
  | .ok .pending => return none
  | .ok (.sealed evidence) => return some evidence

end Hydra.Controller.EvaluationWork
