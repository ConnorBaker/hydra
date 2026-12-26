module

/-! Subprocess helpers for checked execution and deadline-bounded child
processes with concurrent stdin writing and stdout/stderr draining. JSON-free. -/

namespace Hydra.Process

/-- Run a command via `IO.Process.output`, throwing a descriptive `IO.userError`
when its exit code is non-zero (or when `rejectStderr` is `true` and stderr is
non-empty after trimming ASCII whitespace), and return its stdout (trimmed of
ASCII whitespace when `trimStdout` is `true`). When `includeOutput` is `false`,
raw stdout and stderr are omitted from error messages. -/
public def runChecked (label : String) (args : IO.Process.SpawnArgs)
    (input? : Option String := none) (includeOutput : Bool := true)
    (rejectStderr : Bool := false) (trimStdout : Bool := false) : IO String := do
  let result ← IO.Process.output args input?
  if result.exitCode != 0 then
    let suffix :=
      if includeOutput then
        let stderr := result.stderr.trimAscii.toString
        let stdout := result.stdout.trimAscii.toString
        let detail := if !stderr.isEmpty then stderr else stdout
        if detail.isEmpty then "" else s!": {detail}"
      else ""
    throw (IO.userError s!"{label} exited with status {result.exitCode}{suffix}")
  if rejectStderr then
    if !result.stderr.trimAscii.isEmpty then
      let suffix := if includeOutput then s!": {result.stderr.trimAscii.toString}" else ""
      throw (IO.userError s!"{label} wrote to stderr{suffix}")
  if trimStdout then
    return result.stdout.trimAscii.toString
  else
    return result.stdout

/-- Policy for tearing down a child process when `runChildUntil` exits. -/
public inductive TeardownMode where
  /-- Leave the child running on normal exit; kill, wait, and join tasks on error or timeout. -/
  | killOnError
  /-- Always kill, wait, and join reader/writer tasks in `finally`. -/
  | killAlways
  /-- Kill without blocking `wait` or task joins in `finally` (for latency-bounded requests). -/
  | killNoWait
  /-- Never call `child.kill`. -/
  | leaveRunning
  deriving DecidableEq, Repr, Inhabited

/-- Outcome returned by `runChildUntil` once the child exits and all stream
tasks have finished. -/
public structure ChildResult (α β : Type) where
  /-- Process exit code. -/
  exitCode : UInt32
  /-- Result produced by the stdout reader task. -/
  stdout : α
  /-- Result produced by the stderr reader task. -/
  stderr : β
  /-- Monotonic timestamp (`IO.monoMsNow`) recorded when the exit and streams finished. -/
  finishedAtMs : Nat

private def clampSleepMs (ms : Nat) : UInt32 :=
  (max 1 (min ms 2147483647)).toUInt32

/-- Spawn a child process with piped stdout/stderr (and piped stdin when
`stdin?` is `some`), drain both streams concurrently on dedicated tasks, and
wait until exit or optional absolute `IO.monoMsNow` `deadline?`. Fails fast
when either stream reader task throws before child exit. -/
public def runChildUntil {α β : Type} (args : IO.Process.SpawnArgs)
    (readStdout : IO.FS.Handle → IO α)
    (readStderr : IO.FS.Handle → IO β)
    (deadline? : Option Nat := none)
    (stdin? : Option ByteArray := none)
    (pollMs : Nat := 5)
    (expired : IO.Error := IO.userError "process deadline expired")
    (acceptanceTime? : Option (Nat → IO Nat) := none)
    (teardown : TeardownMode := .killAlways)
    (checkCancel : IO Bool := IO.checkCanceled)
    (canceled : IO.Error := IO.userError "process canceled") : IO (ChildResult α β) := do
  if let some deadline := deadline? then
    if (← IO.monoMsNow) ≥ deadline then throw expired
  let (stdinHandle?, child) ← match stdin? with
    | some bytes =>
      let spawned ← IO.Process.spawn { args with
        stdin := .piped, stdout := .piped, stderr := .piped }
      let (h, c) ← spawned.takeStdin
      pure (some (h, bytes), c)
    | none =>
      let c ← IO.Process.spawn { args with
        stdin := .null, stdout := .piped, stderr := .piped }
      pure (none, c)
  let succeeded ← IO.mkRef false
  let written ← match stdinHandle? with
    | some (h, bytes) =>
      IO.asTask (prio := .dedicated) do
        h.write bytes
        h.flush
    | none =>
      pure (Task.pure (.ok ()))
  let outTask ← IO.asTask (prio := .dedicated) (readStdout child.stdout)
  let errTask ← IO.asTask (prio := .dedicated) (readStderr child.stderr)
  try
    repeat
      if ← checkCancel then throw canceled
      let now ← IO.monoMsNow
      if let some deadline := deadline? then
        if now ≥ deadline then throw expired
      if ← IO.hasFinished outTask then
        if let .error err ← IO.wait outTask then throw err
      if ← IO.hasFinished errTask then
        if let .error err ← IO.wait errTask then throw err
      if let some code ← child.tryWait then
        if (← IO.hasFinished written) && (← IO.hasFinished outTask) && (← IO.hasFinished errTask) then
          IO.ofExcept (← IO.wait written)
          let outVal ← IO.ofExcept (← IO.wait outTask)
          let errVal ← IO.ofExcept (← IO.wait errTask)
          let finished ← match acceptanceTime?, deadline? with
            | some measure, some deadline => measure deadline
            | _, _ => IO.monoMsNow
          if let some deadline := deadline? then
            if finished ≥ deadline then throw expired
          succeeded.set true
          return ⟨code, outVal, errVal, finished⟩
      let sleepNat := match deadline? with
        | some deadline => min (deadline - now) (max 1 pollMs)
        | none => max 1 pollMs
      IO.sleep (clampSleepMs sleepNat)
    throw expired
  finally
    match teardown with
    | .killAlways =>
      discard <| child.kill.toBaseIO
      discard <| child.wait.toBaseIO
      discard <| IO.wait written
      discard <| IO.wait outTask
      discard <| IO.wait errTask
    | .killOnError =>
      if !(← succeeded.get) then
        discard <| child.kill.toBaseIO
        discard <| child.wait.toBaseIO
        discard <| IO.wait written
        discard <| IO.wait outTask
        discard <| IO.wait errTask
    | .killNoWait =>
      discard <| child.kill.toBaseIO
    | .leaveRunning => pure ()

end Hydra.Process