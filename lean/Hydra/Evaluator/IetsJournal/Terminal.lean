module

public import Lean.Data.Json

/-! The existing journal's terminal JSON encoding, independent of report
production. A preparation refusal and a prelaunch decision can have the
same bytes. Interpreting their origin requires separate evidence. -/

namespace Hydra.Evaluator.IetsJournal

open Lean

/-- Evidence that the evaluator never started or a record of its exit. The outcome
supplies no coverage of job names. -/
public inductive TerminalOutcome where
  /-- The evaluator never started. Preparation failure and a successful
  prelaunch request can produce identical diagnostics. -/
  | prelaunchRejected (diagnostic : String)
  | completed
  | commandFailed (exitCode : UInt32) (stderr : String)
  deriving DecidableEq, BEq, Repr

private inductive TerminalJson where
  | prelaunchRejected (diagnostic : String)
  | completed
  | commandFailed (exitCode : Nat) (stderr : String)
  deriving FromJson, ToJson

/-- Encode the terminal observation as UTF-8 JSON. -/
public def encodeTerminal (outcome : TerminalOutcome) : ByteArray :=
  let value : TerminalJson := match outcome with
    | .prelaunchRejected diagnostic => .prelaunchRejected diagnostic
    | .completed => .completed
    | .commandFailed code stderr => .commandFailed code.toNat stderr
  (toJson value).compress.toUTF8

/-- Interpret the stored terminal observation. A process exit failure must
carry a nonzero exit code. -/
private def decodeOutcome (json : Json) : Except String TerminalOutcome := do
  let value : TerminalJson ← fromJson? json
  match value with
  | .prelaunchRejected diagnostic => return .prelaunchRejected diagnostic
  | .completed => return .completed
  | .commandFailed code stderr =>
    unless 0 < code && code < UInt32.size do throw "invalid process exit code"
    return .commandFailed (UInt32.ofNat code) stderr

end Hydra.Evaluator.IetsJournal
