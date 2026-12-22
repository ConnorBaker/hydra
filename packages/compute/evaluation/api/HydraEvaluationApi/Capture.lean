module

public import HydraEvaluationApi.Backend
public import HydraEvaluationApi.Journal

/-!
# Capture one evaluation into a report journal

The caller supplies the attempt and its effective-input attribution. A newly
created attempt can start the producer. An existing attempt can be read from
the journal, with a different attempt identity used for a new run.
-/

namespace Hydra.Evaluator.Capture

open Hydra.Evaluator.Journal

/-- Failures distinct from the evaluator's own typed outcome. An I/O error
from a journal operation can leave the operation's effect uncertain. -/
public inductive Error where
  /-- The attempt binding could not be confirmed. -/
  | beginFailed (cause : IO.Error)
  /-- The attempt is already bound to a different source. -/
  | beginConflict
  /-- Appending this report raised an I/O error. -/
  | appendFailed (position : Nat) (cause : IO.Error)
  /-- Appending this report returned a nonaccepting receipt. -/
  | appendRejected (position : Nat) (receipt : AppendResult)
  /-- The evaluator raised an exception after these confirmed reports. -/
  | evaluatorFailed (reportCount : Nat) (cause : IO.Error)
  /-- The terminal append raised an I/O error. -/
  | sealFailed (reportCount : Nat) (cause : IO.Error)
  /-- The terminal append returned a nonaccepting receipt. -/
  | sealRejected (reportCount : Nat) (receipt : SealResult)

/-- The result of attempting to capture one evaluation. -/
public inductive Result (Outcome : Type) where
  /-- The attempt already existed under this source, so the producer was not started. -/
  | existing
  /-- The evaluator returned and the journal acknowledged its terminal marker. -/
  | sealed (reportCount : Nat) (outcome : Outcome)
  /-- The evaluator returned without a terminal observation to record. -/
  | unsealed (reportCount : Nat) (outcome : Outcome)

/-- Start only a newly bound attempt. Commit each encoded event in callback
order before acknowledging it to the producer. This relies on the backend's
serial callback contract. An append failure takes precedence even if the
backend catches the consumer exception and returns a typed outcome.

The caller's `observeTerminal` interpretation identifies outcomes that supply
an observed termination. A report count accounts for delivered records and
supplies no coverage evidence about undiscovered names. -/
public def runStream {Source Event Outcome Report RecordedOutcome : Type}
    (store : Store Source Report RecordedOutcome) (attempt : Attempt) (source : Source)
    (run : (Event → IO Unit) → IO Outcome) (encode : Event → Report)
    (observeTerminal : Outcome → Option RecordedOutcome) :
    BaseIO (Except Error (Result Outcome)) := do
  match ← (store.begin attempt source).toBaseIO with
  | .error cause => return .error (.beginFailed cause)
  | .ok .conflict => return .error .beginConflict
  | .ok .replayed => return .ok .existing
  | .ok .created => pure ()

  let next ← IO.mkRef 0
  let fault ← IO.mkRef (none : Option Error)
  let evaluated ← (run fun event => do
    if (← fault.get).isSome then
      throw (IO.userError "report capture already failed")
    let position ← next.get
    match ← (store.append attempt position (encode event)).toBaseIO with
    | .ok .appended | .ok .replayed => next.set (position + 1)
    | .error cause =>
      fault.set (some (.appendFailed position cause))
      throw cause
    | .ok receipt =>
      fault.set (some (.appendRejected position receipt))
      throw (IO.userError s!"journal rejected report at position {position}")).toBaseIO

  if let some failed ← fault.get then
    return .error failed
  let reportCount ← next.get
  let outcome ← match evaluated with
    | .ok outcome => pure outcome
    | .error cause => return .error (.evaluatorFailed reportCount cause)
  let some recorded := observeTerminal outcome | return .ok (.unsealed reportCount outcome)
  match ← (store.seal attempt ⟨reportCount, recorded⟩).toBaseIO with
  | .ok .sealed | .ok .replayed => return .ok (.sealed reportCount outcome)
  | .error cause => return .error (.sealFailed reportCount cause)
  | .ok receipt => return .error (.sealRejected reportCount receipt)

/-- Capture a named-job backend using its serial event stream. -/
public def run {Source Event Job Diagnostic Outcome Report RecordedOutcome : Type}
    (store : Store Source Report RecordedOutcome) (attempt : Attempt) (source : Source)
    (backend : Backend Event Job Diagnostic Outcome) (encode : Event → Report)
    (observeTerminal : Outcome → Option RecordedOutcome) :
    BaseIO (Except Error (Result Outcome)) :=
  runStream store attempt source backend.run encode observeTerminal

/-- Like `runStream`, but buffers up to `batchSize` encoded events and commits
each chunk with `store.appendBatch`, flushing any remaining events before
sealing the attempt. -/
public def runStreamBatched {Source Event Outcome Report RecordedOutcome : Type}
    (store : Store Source Report RecordedOutcome) (attempt : Attempt) (source : Source)
    (run : (Event → IO Unit) → IO Outcome) (encode : Event → Report)
    (observeTerminal : Outcome → Option RecordedOutcome)
    (batchSize : Nat := 64) :
    BaseIO (Except Error (Result Outcome)) := do
  let limit := max 1 batchSize
  match ← (store.begin attempt source).toBaseIO with
  | .error cause => return .error (.beginFailed cause)
  | .ok .conflict => return .error .beginConflict
  | .ok .replayed => return .ok .existing
  | .ok .created => pure ()

  let next ← IO.mkRef 0
  let buffer ← IO.mkRef (#[] : Array Report)
  let fault ← IO.mkRef (none : Option Error)
  let flush : IO Unit := do
    let chunk ← buffer.get
    if chunk.isEmpty then return ()
    let position ← next.get
    match ← (store.appendBatch attempt position chunk).toBaseIO with
    | .ok .appended | .ok .replayed =>
      next.set (position + chunk.size)
      buffer.set #[]
    | .error cause =>
      fault.set (some (.appendFailed position cause))
      throw cause
    | .ok receipt =>
      fault.set (some (.appendRejected position receipt))
      throw (IO.userError s!"journal rejected report batch at position {position}")

  let evaluated ← (run fun event => do
    if (← fault.get).isSome then
      throw (IO.userError "report capture already failed")
    let updated := (← buffer.get).push (encode event)
    buffer.set updated
    if updated.size ≥ limit then
      flush).toBaseIO

  if let some failed ← fault.get then
    return .error failed
  let outcome ← match evaluated with
    | .ok outcome => pure outcome
    | .error cause => return .error (.evaluatorFailed (← next.get) cause)
  if let .error _ ← flush.toBaseIO then
    if let some failed ← fault.get then
      return .error failed
    return .error (.evaluatorFailed (← next.get) (IO.userError "failed flushing trailing report batch"))
  let reportCount ← next.get
  let some recorded := observeTerminal outcome | return .ok (.unsealed reportCount outcome)
  match ← (store.seal attempt ⟨reportCount, recorded⟩).toBaseIO with
  | .ok .sealed | .ok .replayed => return .ok (.sealed reportCount outcome)
  | .error cause => return .error (.sealFailed reportCount cause)
  | .ok receipt => return .error (.sealRejected reportCount receipt)

/-- Capture a named-job backend in buffered batches. -/
public def runBatched {Source Event Job Diagnostic Outcome Report RecordedOutcome : Type}
    (store : Store Source Report RecordedOutcome) (attempt : Attempt) (source : Source)
    (backend : Backend Event Job Diagnostic Outcome) (encode : Event → Report)
    (observeTerminal : Outcome → Option RecordedOutcome)
    (batchSize : Nat := 64) :
    BaseIO (Except Error (Result Outcome)) :=
  runStreamBatched store attempt source backend.run encode observeTerminal batchSize

end Hydra.Evaluator.Capture
