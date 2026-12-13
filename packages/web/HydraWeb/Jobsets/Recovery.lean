module

public import HydraWeb.Jobsets.Durable
import Std.Sync.Mutex

/-! The gateway revisits retained registrations, including a trigger whose
receipt never reached its caller. Task accounting is process-local. Starting a
producer still requires the authoritative journal's exact binding check. -/

namespace Hydra.Web.Jobsets

open Hydra.Evaluator.Journal (Attempt)

private abbrev AttemptKey := UInt64 × UInt64

private def attemptKey (attempt : Attempt) : AttemptKey :=
  (attempt.invocation, attempt.number)

private structure RecoveryState where
  closed : Bool := false
  tasks : Std.HashMap AttemptKey (Task Bool) := {}
  completed : Array AttemptKey := #[]

private def activeLimit : Nat := 4
private def sweepLimit : Nat := 8
private def completionLimit : Nat := 256

private def RecoveryState.reap (state : RecoveryState) : BaseIO RecoveryState := do
  let mut tasks := state.tasks
  let mut completed := state.completed
  for (key, task) in state.tasks.toArray do
    if ← IO.hasFinished task then
      tasks := tasks.erase key
      if ← IO.wait task then completed := completed.push key
  return { state with tasks, completed := completed.extract (completed.size - completionLimit) completed.size }

/-- A gateway's active and completed reconciliations for retained attempts. -/
public structure Recovery where
  private mk ::
  private state : Std.Mutex RecoveryState

/-- A replacement gateway starts with an empty local task inventory. -/
public def Recovery.create : BaseIO Recovery := do
  return ⟨← Std.Mutex.new {}⟩

/-- Reconcile an exact receipt at most once concurrently in this process.
Completion means the report prefix was accounted for, including any confirmed
realization registrations. A failed observation remains eligible for retry.
Automatic recovery can use a slot that fresh trigger nudges leave available.
`false` asks the caller to revisit this receipt after capacity becomes available. -/
public def Recovery.schedule (recovery : Recovery) (run : DurableReceipt)
    (coordinate : DurableReceipt → BaseIO Bool) (automatic : Bool := false) : BaseIO Bool :=
  recovery.state.atomically do
  if (← get).closed then return false
  let state ← (← get).reap
  set state
  let key := attemptKey run.attempt
  if state.tasks.contains key || state.completed.contains key then return true
  let limit := if automatic then activeLimit else activeLimit - 1
  if state.tasks.size ≥ limit then return false
  let task ← BaseIO.asTask (prio := .dedicated) do
    if ← IO.checkCanceled then return false
    coordinate run
  set { state with tasks := state.tasks.insert key task }
  return true

/-- A current reconciliation can account for the sealed prefix before a
separate read needs to replay it. -/
public def Recovery.isActive (recovery : Recovery) (attempt : Attempt) : BaseIO Bool :=
  recovery.state.atomically do
    let some task := (← get).tasks[attemptKey attempt]? | return false
    return !(← IO.hasFinished task)

private def Recovery.close (recovery : Recovery) : BaseIO Unit := do
  let tasks ← recovery.state.atomically do
    let state ← get
    set ({ closed := true } : RecoveryState)
    return state.tasks.valuesArray
  for task in tasks do
    unless ← IO.hasFinished task do IO.cancel task

private structure SweepWindow where
  after : UInt64
  through : UInt64

private def SweepWindow.accept (window : SweepWindow) (receipt : DurableReceipt) : Option SweepWindow :=
  let after := receipt.attempt.invocation
  if after == window.through then none else some { window with after }

private inductive SweepResult where
  | advanced (cursor : Option SweepWindow)
  | deferred (cursor : SweepWindow) (receipt : DurableReceipt)

private def scanScope (service : DurableService) (scope : Scope) (cursor : Option SweepWindow)
    (submit : DurableReceipt → BaseIO Bool) : IO SweepResult := do
  let window ← match cursor with
    | some window => pure (some window)
    | none => pure ((← service.latest scope).map fun last => ⟨0, last.attempt.invocation⟩)
  let some window := window | return .advanced none
  let runs ← service.inventoryPage scope window.after sweepLimit
  if runs.isEmpty then return .advanced none
  let mut current := window
  for run in runs do
    if ← IO.checkCanceled then break
    if current.through < run.attempt.invocation then return .advanced none
    unless ← submit run do return .deferred current run
    let some advanced := current.accept run | return .advanced none
    current := advanced
  return .advanced (some current)

/-- Read bounded pages in rotating scopes. Each traversal stops at the latest
invocation seen when it began, so continuous registration cannot keep it from
revisiting older receipts. A capacity refusal keeps that exact receipt ahead
of fresh automatic submissions. Acceptance advances its cursor and resumes
rotation. A failed read leaves its cursor unchanged. Closing the gateway
stops scheduling and requests cancellation of outstanding local tasks.
Durable work remains available to its replacement. -/
public def Recovery.withPolling (recovery : Recovery) (scopes : Array Scope)
    (service : DurableService) (submit : DurableReceipt → BaseIO Bool)
    (use : IO α) : IO α := do
  let poll ← BaseIO.asTask (prio := .dedicated) do
    if scopes.isEmpty then return
    let mut scopeIndex := 0
    let mut cursors : Array (Option SweepWindow) := scopes.map fun _ => none
    let mut deferred : Option (SweepWindow × DurableReceipt) := none
    while !(← IO.checkCanceled) do
      let some scope := scopes[scopeIndex]? | return
      if let some (window, receipt) := deferred then
        if ← submit receipt then
          cursors := cursors.set! scopeIndex (window.accept receipt)
          deferred := none
      else
        match ← (scanScope service scope (cursors[scopeIndex]?.join) submit).toBaseIO with
        | .ok (.advanced cursor) => cursors := cursors.set! scopeIndex cursor
        | .ok (.deferred window receipt) => deferred := some (window, receipt)
        | .error cause =>
          discard <| (IO.eprintln s!"hydra-web-gateway: cannot recover jobset {scope.1}/{scope.2}: {cause}").toBaseIO
      if deferred.isNone then scopeIndex := (scopeIndex + 1) % scopes.size
      IO.sleep 2000
  try use finally
    recovery.close
    IO.cancel poll

end Hydra.Web.Jobsets
