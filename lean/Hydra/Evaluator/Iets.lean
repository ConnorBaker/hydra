module

public import Batteries.Data.Except
public import Hydra.Evaluator.Backend
public import Lean.Data.Json

/-! The named job and error records emitted by `iets eval-jobs`.
The attribute path identifies the reported job. Output paths can still be
unknown at discovery time. Discovery coverage belongs to the evaluation
that produced the records.
-/

namespace Hydra.Evaluator.Iets

open Lean

public structure Job where
  /-- The derivation path reported for this job. -/
  drvPath : String
  /-- Output names with their paths when already known. -/
  outputs : Array (String × Option String)
  deriving DecidableEq

public structure Diagnostic where
  /-- The error reported by the evaluator. -/
  message : String
  /-- Whether the error interrupts discovery. -/
  fatal : Bool
  deriving DecidableEq

public structure Report where
  /-- The attribute path as separate names, including literal dots within names. -/
  name : List String
  /-- A successful job discovery or an explicitly reported evaluation error. -/
  result : Except Diagnostic Job
  deriving DecidableEq

/-- Failures of the invocation or report stream. Job diagnostics are carried by `Report`. -/
public inductive RunError where
  /-- Starting the process or collecting its output raised an IO error. -/
  | processFailed (cause : IO.Error)
  /-- The evaluator exited unsuccessfully. The diagnostic retains at most the last
  64 KiB of stderr before UTF-8 decoding and indicates when earlier bytes were omitted. -/
  | commandFailed (exitCode : UInt32) (stderr : String)
  /-- The evaluator emitted an invalid JSONL record. -/
  | invalidReport (lineNumber : Nat) (message : String)
  /-- The report consumer raised an IO error. -/
  | callbackFailed (cause : IO.Error)

/-- Read the discovery observation carried by one JSON record. -/
public def decodeReport (value : Json) : Except String Report := do
  let name ← value.getObjValAs? (List String) "attrPath"
  if (value.getObjVal? "drvPath").isOk then
    if (value.getObjVal? "error").isOk || (value.getObjVal? "fatal").isOk then
      throw "report combines a derivation with diagnostic fields"
    let drvPath ← value.getObjValAs? String "drvPath"
    let outputs ← (← value.getObjVal? "outputs").getObj?
    let outputs ← outputs.toArray.mapM fun (name, path) => do
      pure (name, ← fromJson? path)
    return ⟨name, .ok ⟨drvPath, outputs⟩⟩
  else
    let message ← value.getObjValAs? String "error"
    let fatal ← value.getObjValAs? Bool "fatal"
    return ⟨name, .error ⟨message, fatal⟩⟩

public def parseLine (line : String) : Except String Report := do
  decodeReport (← Json.parse line)

private def readReports (stdout : IO.FS.Handle) (onReport : Report → String → IO Unit) :
    IO (Except RunError Unit) := do
  let mut lineNumber := 0
  repeat
    let line ← stdout.getLine
    if line.isEmpty then break
    lineNumber := lineNumber + 1
    let report ← match parseLine line with
      | .ok report => pure report
      | .error message => return .error (.invalidReport lineNumber message)
    try onReport report line catch cause => return .error (.callbackFailed cause)
  return .ok ()

private def readStderrTail (stderr : IO.FS.Handle) : IO (ByteArray × Bool) := do
  let limit := 64 * 1024
  let mut tail := ByteArray.empty
  let mut truncated := false
  repeat
    let chunk ← stderr.read (16 * 1024)
    if chunk.isEmpty then break
    tail := tail ++ chunk
    if tail.size > limit then
      truncated := true
      tail := tail.extract (tail.size - limit) tail.size
  return (tail, truncated)

/-- Deliver each Iets report and its original JSONL line as the evaluator emits
them. Reports already delivered remain observations if the evaluator later fails.
The return value records the separate outcome of the discovery invocation. -/
public def run (executable : String) (args : Array String) (onReport : Report → String → IO Unit) :
    IO (Except RunError Unit) := do
  try
    let child ← IO.Process.spawn {
      cmd := executable
      args := #["eval-jobs"] ++ args
      env := #[("IETS_NIX_FALLBACK", some "never")]
      stdin := .null
      stdout := .piped
      stderr := .piped
      setsid := true
    }
    let drain ← IO.asTask (prio := .dedicated) (readStderrTail child.stderr)
    let outcome : Except RunError UInt32 ← try
      match ← readReports child.stdout onReport with
      | .ok () => pure (.ok (← child.wait))
      | .error failure => pure (.error failure)
    catch cause => pure (.error (.processFailed cause))
    match outcome with
    | .ok code =>
      let (stderr, truncated) ← MonadExcept.ofExcept (← IO.wait drain)
      if code == 0 then return .ok ()
      let diagnostic := String.fromUTF8Lossy stderr
      let diagnostic := if truncated then "[earlier stderr truncated]\n" ++ diagnostic else diagnostic
      return .error (.commandFailed code diagnostic)
    | .error failure =>
      child.kill
      discard child.wait
      discard (IO.wait drain)
      return .error failure
  catch cause =>
    return .error (.processFailed cause)

/-- Adapt an Iets invocation to the evaluator backend. The event retains the
original JSONL line for observers and the parsed report for ingestion. -/
public def backend (executable : String) (args : Array String) :
    Backend (Report × String) Job Diagnostic (Except RunError Unit) where
  interpret := fun (report, _) => (report.name, report.result)
  run := fun emit => run executable args fun report line => emit (report, line)

end Hydra.Evaluator.Iets
