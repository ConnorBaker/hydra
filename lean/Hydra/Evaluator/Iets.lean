module

public import Batteries.Data.Except
public import Hydra.Evaluator.Backend
public import Hydra.Evaluator.IetsContext
public import Lean.Data.Json
import Std.Sync.Mutex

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
  /-- Controlled input preparation ended before any evaluator spawn was attempted. -/
  | prelaunchRejected (cause : IO.Error)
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
  if (value.getObjValAs? String "kind").toOption == some "branchInventory" then
    throw "branch inventory requires an attributed mixed Iets profile"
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

private def readLines (stdout : IO.FS.Handle) (decode : String → Except String Event)
    (emit : Event → String → IO Unit) :
    IO (Except RunError Unit) := do
  let mut lineNumber := 0
  repeat
    let line ← stdout.getLine
    if line.isEmpty then break
    lineNumber := lineNumber + 1
    let event ← match decode line with
      | .ok event => pure event
      | .error message => return .error (.invalidReport lineNumber message)
    try emit event line catch cause => return .error (.callbackFailed cause)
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

private def evaluatorStdio : IO.Process.StdioConfig := ⟨.null, .piped, .piped⟩

private abbrev EvaluatorProcess := IO.Process.Child evaluatorStdio

private structure ProcessState where
  closed : Bool := false
  next : Nat := 0
  active : Std.HashMap Nat (EvaluatorProcess × Bool) := {}

/-- The evaluator processes that a caller owns for the lifetime of its service. -/
public structure Processes where
  private mk ::
  private state : Std.Mutex ProcessState

private def Processes.stop (processes : Processes) (id : Nat) : IO Unit :=
  processes.state.atomically do
    let state ← get
    if let some (child, false) := state.active[id]? then
      child.kill
      set { state with active := state.active.insert id (child, true) }

private def Processes.close (processes : Processes) : IO Unit := do
  let active ← processes.state.atomically do
    let state ← get
    set { state with closed := true, active := {} }
    return state.active
  for (_, child, stopping) in active do
    -- A reaped evaluator no longer anchors its process group identifier.
    unless stopping || (← child.tryWait).isSome do
      child.kill
  for (_, child, _) in active do
    discard child.wait

/-- Close launches and stop active owned Iets groups when the caller leaves the scope. -/
public def withProcesses (use : Processes → IO α) : IO α := do
  let processes : Processes := ⟨← Std.Mutex.new {}⟩
  try use processes finally processes.close

private def withProcess (processes : Option Processes) (executable : String) (args : Array String)
    (controlled : Option IetsContext.Launch)
    (use : EvaluatorProcess → IO Unit → IO α) : IO α := do
  let spawn : IO EvaluatorProcess := IO.Process.spawn {
    toStdioConfig := evaluatorStdio
    cmd := executable
    args := #["eval-jobs"] ++ args
    env := (controlled.map (·.environment)).getD #[("IETS_NIX_FALLBACK", some "never")]
    cwd := controlled.map fun _ => ⟨"/"⟩
    inheritEnv := controlled.isNone
    setsid := true }
  let some processes := processes | do
    let child ← spawn
    use child child.kill
  let (id, child) ← processes.state.atomically do
    let state ← get
    if state.closed then throw (IO.userError "the local evaluation service is shutting down")
    let child ← spawn
    set { state with next := state.next + 1, active := state.active.insert state.next (child, false) }
    return (state.next, child)
  try use child (processes.stop id) finally
    processes.state.atomically (modify fun state => { state with active := state.active.erase id })

private def collect (child : EvaluatorProcess) (stop : IO Unit)
    (observeExit : UInt32 → IO UInt32) (decode : String → Except String Event)
    (emit : Event → String → IO Unit) :
    IO (Except RunError Unit) := do
  let drain ← IO.asTask (prio := .dedicated) (readStderrTail child.stderr)
  let outcome : Except RunError UInt32 ← try
    match ← readLines child.stdout decode emit with
    | .ok () => pure (.ok (← child.wait))
    | .error failure => pure (.error failure)
  catch cause => pure (.error (.processFailed cause))
  match outcome with
  | .ok code =>
    let (stderr, truncated) ← MonadExcept.ofExcept (← IO.wait drain)
    let code ← observeExit code
    if code == 0 then return .ok ()
    let diagnostic := String.fromUTF8Lossy stderr
    let diagnostic := if truncated then "[earlier stderr truncated]\n" ++ diagnostic else diagnostic
    return .error (.commandFailed code diagnostic)
  | .error failure =>
    stop
    discard child.wait
    discard (IO.wait drain)
    return .error failure

/-- Consume reports through a trusted launcher while retaining the command
status supplied by its own execution observer. The launcher keeps report
stdout and diagnostic stderr compatible with the direct Iets path. -/
public def runCommand (command : IO.Process.SpawnArgs) (observeExit : UInt32 → IO UInt32)
    (onReport : Report → String → IO Unit) : IO (Except RunError Unit) := do
  try
    let child ← IO.Process.spawn { command with toStdioConfig := evaluatorStdio }
    collect child child.kill observeExit parseLine onReport
  catch cause =>
    return .error (.processFailed cause)

private def runWith (processes : Option Processes) (executable : String) (args : Array String)
    (controlled : Option IetsContext.Launch) (decode : String → Except String Event)
    (emit : Event → String → IO Unit) :
    IO (Except RunError Unit) := do
  let prepared : IO (Array String) := match controlled with
    | none => pure args
    | some launch => do
      unless launch.matches executable args do throw (IO.userError "Iets command differs from the verified launch")
      launch.prepare
  let args ← match ← prepared.toBaseIO with
    | .error cause => return .error (.prelaunchRejected cause)
    | .ok args => pure args
  try
    withProcess processes executable args controlled fun child stop => do
      collect child stop pure decode emit
  catch cause =>
    return .error (.processFailed cause)

/-- Deliver each Iets report and its original JSONL line as the evaluator emits
them. Reports already delivered remain observations if the evaluator later fails.
The return value records the separate outcome of the discovery invocation. -/
public def run (executable : String) (args : Array String) (onReport : Report → String → IO Unit) :
    IO (Except RunError Unit) :=
  runWith none executable args none parseLine onReport

/-- Deliver the collector's UTF-8 JSONL bytes serially, including line
terminators. The caller interprets and validates each record. A consumer
error stops the producer through the same process lifecycle as `run`. -/
public def runRaw (executable : String) (args : Array String) (emit : ByteArray → IO Unit)
    (processes : Option Processes := none) : IO (Except RunError Unit) :=
  runWith processes executable args none (fun _ => .ok ()) (fun _ line => emit line.toUTF8)

/-- Adapt an Iets invocation to the evaluator backend. The event retains the
original JSONL line for observers and the parsed report for ingestion. -/
public def backend (executable : String) (args : Array String) (processes : Option Processes := none)
    (controlled : Option IetsContext.Launch := none) :
    Backend (Report × String) Job Diagnostic (Except RunError Unit) where
  interpret := fun (report, _) => (report.name, report.result)
  run := fun emit => runWith processes executable args controlled parseLine fun report line => emit (report, line)

end Hydra.Evaluator.Iets
