module

public import Hydra.Evaluator.Capture
public import Hydra.Evaluator.Iets
public import Hydra.Evaluator.Remote

/-! Capture one Iets invocation and interpret its journal pages. The caller
supplies the source binding and chooses the store used to retain observations. -/

namespace Hydra.Evaluator.IetsJournal

open Lean Journal

/-- The observed exit of an evaluator whose report stream was collected. A
successful exit establishes no coverage of job names. -/
public inductive TerminalOutcome where
  | completed
  | commandFailed (exitCode : UInt32) (stderr : String)
  deriving DecidableEq, BEq, Repr

private inductive TerminalJson where
  | completed
  | commandFailed (exitCode : Nat) (stderr : String)
  deriving FromJson, ToJson

/-- Encode the terminal observation as UTF-8 JSON. -/
public def encodeTerminal (outcome : TerminalOutcome) : ByteArray :=
  let value : TerminalJson := match outcome with
    | .completed => .completed
    | .commandFailed code stderr => .commandFailed code.toNat stderr
  (toJson value).compress.toUTF8

/-- Interpret the stored terminal observation. A failure must carry a nonzero
command exit code. -/
public def decodeTerminal (bytes : ByteArray) : Except String TerminalOutcome := do
  let some text := String.fromUTF8? bytes | throw "terminal observation is not UTF-8"
  let value : TerminalJson ← fromJson? (← Json.parse text)
  match value with
  | .completed => return .completed
  | .commandFailed code stderr =>
    unless 0 < code && code < UInt32.size do throw "invalid process exit code"
    return .commandFailed (UInt32.ofNat code) stderr

/-- Retain the original JSONL record alongside its report's committed ordinal. -/
public def encodeReport (event : Iets.Report × String) : ByteArray :=
  event.2.toUTF8

/-- Recover the parsed report and the original JSONL text. -/
public def decodeReport (bytes : ByteArray) : Except String (Iets.Report × String) := do
  let some line := String.fromUTF8? bytes | throw "Iets report is not UTF-8"
  return (← Iets.parseLine line, line)

/-- Record a terminal observation only after a completed read of the evaluator's
stream and an observed exit. A stream, process I/O, or consumer failure leaves
the attempt open for inspection. -/
public def observeTerminal : Except Iets.RunError Unit → Option ByteArray
  | .ok () => some (encodeTerminal .completed)
  | .error (.commandFailed code stderr) =>
    if code == 0 then none else some (encodeTerminal (.commandFailed code stderr))
  | .error _ => none

/-- Capture an invocation under the caller's immutable source binding. The
generic capture operation commits each report and handles uncertain writes. -/
public def capture {Source : Type} (store : Store Source ByteArray ByteArray) (attempt : Attempt)
    (source : Source) (executable : String) (args : Array String) :
    BaseIO (Except Capture.Error (Capture.Result (Except Iets.RunError Unit))) :=
  Capture.run store attempt source (Iets.backend executable args) encodeReport observeTerminal

/-- Interpret one committed page without changing its binding, ordinals, or
marker count. An invalid payload fails the read before exposing any of its reports. -/
public def reader {Source : Type} (raw : Reader Source ByteArray ByteArray) :
    Reader Source (Iets.Report × String) TerminalOutcome where
  readPage := fun attempt start limit => do
    match ← raw.readPage attempt start limit with
    | .unknown => return .unknown
    | .offsetAhead next => return .offsetAhead next
    | .expired firstAvailable => return .expired firstAvailable
    | .page page =>
      let reports ← page.reports.mapM fun entry => do
        let report ← IO.ofExcept <| (decodeReport entry.report).mapError fun error =>
          IO.userError s!"cannot read Iets report at ordinal {entry.ordinal}: {error}"
        return ⟨entry.ordinal, report⟩
      let terminal ← page.terminal.mapM fun marker => do
        let outcome ← IO.ofExcept <| (decodeTerminal marker.outcome).mapError fun error =>
          IO.userError s!"cannot read Iets terminal observation: {error}"
        return ⟨marker.reportCount, outcome⟩
      return .page ⟨page.attempt, page.source, page.start, reports, terminal⟩

/-- Replay this attempt through the streaming evaluator interface. A local
polling failure is separate from an observed producer exit. -/
public def backend {Source : Type} [DecidableEq Source] (raw : Reader Source ByteArray ByteArray)
    (attempt : Attempt) (source : Source) (limit : Nat) (polling : Remote.Polling) :
    Backend (Iets.Report × String) Iets.Job Iets.Diagnostic (Except Remote.Error TerminalOutcome) :=
  Remote.backend (reader raw) attempt source limit polling fun (report, _) =>
    (report.name, report.result)

end Hydra.Evaluator.IetsJournal
