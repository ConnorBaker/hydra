module

/-! Subprocess helpers for checked execution and deadline-bounded child
processes with concurrent stdin writing and stdout/stderr draining. JSON-free. -/

namespace Hydra.Process

/-- Run a command via `IO.Process.output`, throwing a descriptive `IO.userError`
when its exit code is non-zero, and return its stdout. -/
public def runChecked (label : String) (args : IO.Process.SpawnArgs)
    (input? : Option String := none) : IO String := do
  let result ← IO.Process.output args input?
  if result.exitCode != 0 then
    let stderr := result.stderr.trimAscii.toString
    let stdout := result.stdout.trimAscii.toString
    let detail := if !stderr.isEmpty then stderr else stdout
    let suffix := if detail.isEmpty then "" else s!": {detail}"
    throw (IO.userError s!"{label} exited with status {result.exitCode}{suffix}")
  return result.stdout

/-- Policy for tearing down a child process when `runChildUntil` exits. -/
public inductive TeardownMode where
  /-- Leave the child running on normal exit; kill only on error or timeout. -/
  | killOnError
  /-- Always call `child.kill` in `finally` (a no-op if already exited). -/
  | killAlways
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

/-- Spawn a child process with piped stdout/stderr (and piped stdin when
`stdin?` is `some`), drain both streams concurrently on dedicated tasks, and
wait until exit or the absolute `IO.monoMsNow` `deadline`. -/
public def runChildUntil {α β : Type} (args : IO.Process.SpawnArgs)
    (deadline : Nat)
    (readStdout : IO.FS.Handle → IO α)
    (readStderr : IO.FS.Handle → IO β)
    (stdin? : Option ByteArray := none)
    (pollMs : Nat := 5)
    (expired : IO.Error := IO.userError "process deadline expired")
    (acceptanceTime? : Option (Nat → IO Nat) := none)
    (teardown : TeardownMode := .killAlways)
    (checkCancel : IO Bool := IO.checkCanceled)
    (canceled : IO.Error := IO.userError "process canceled") : IO (ChildResult α β) := do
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
  try
    let written ← match stdinHandle? with
      | some (h, bytes) =>
        IO.asTask (prio := .dedicated) do
          h.write bytes
          h.flush
      | none =>
        pure (Task.pure (.ok ()))
    let outTask ← IO.asTask (prio := .dedicated) (readStdout child.stdout)
    let errTask ← IO.asTask (prio := .dedicated) (readStderr child.stderr)
    repeat
      if ← checkCancel then throw canceled
      let now ← IO.monoMsNow
      if now ≥ deadline then throw expired
      if let some code ← child.tryWait then
        if (← IO.hasFinished written) && (← IO.hasFinished outTask) && (← IO.hasFinished errTask) then
          IO.ofExcept (← IO.wait written)
          let outVal ← IO.ofExcept (← IO.wait outTask)
          let errVal ← IO.ofExcept (← IO.wait errTask)
          let finished ← match acceptanceTime? with
            | some measure => measure deadline
            | none => IO.monoMsNow
          if finished ≥ deadline then throw expired
          succeeded.set true
          return ⟨code, outVal, errVal, finished⟩
      let remaining := deadline - now
      IO.sleep (min remaining (max 1 pollMs)).toUInt32
    throw expired
  finally
    match teardown with
    | .killAlways => discard <| child.kill.toBaseIO
    | .killOnError =>
      if !(← succeeded.get) then
        discard <| child.kill.toBaseIO
    | .leaveRunning => pure ()

end Hydra.Process