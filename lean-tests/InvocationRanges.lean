import Hydra.Controller.JobsetRunRegistry.Grpc
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Evaluator.SQLiteJournal

open Hydra.Controller Hydra.Controller.JobsetRunRegistry Lean Std.Async Std.Net

-- A private constructor alone still permits the constructor tactic to
-- combine unrelated bounds with a previously accepted manifest.
example (accepted : Allocation) (_bound : Nat) (_bytes : ByteArray) : Allocation := by
  fail_if_success constructor <;> assumption
  exact accepted

example (accepted : Allocation) : ∃ owner plan, Allocation.reserve owner plan = .ok accepted :=
  accepted.exists_reserve

private def maximum := 9223372036854775807
private def ranges : Array InvocationRange := #[
  ⟨"east", maximum - 2, maximum - 1⟩, ⟨"west", maximum, maximum⟩]
private def scope := "project".toUTF8
private def key := "build".toUTF8
private def input := "original input".toUTF8

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def refused (action : IO α) (message : String) : IO Unit := do
  require (!(← action.toBaseIO).isOk) message

private def port : IO UInt16 := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    return (← socket.getSockName).port
  finally
    socket.close

private def withRegistry (sqlite directory service : System.FilePath) (owner : String)
    (manifest : Array InvocationRange) (check : JobsetRunRegistry.Grpc.ByteRegistry → IO Unit) : IO Unit := do
  let config := directory / s!"{owner}.json"
  let database := directory / s!"{owner}.sqlite"
  let settings := Json.mkObj [("authority", toJson owner), ("backend", toJson "sqlite"),
    ("database", toJson database), ("executable", toJson sqlite), ("invocationRanges", toJson manifest)]
  IO.FS.writeFile config settings.compress
  let listener ← port
  let child ← IO.Process.spawn { cmd := service.toString, args := #[config.toString, s!"127.0.0.1:{listener}"] }
  try
    let registry := JobsetRunRegistry.Grpc.client owner.toUTF8 (pure ⟨"127.0.0.1", listener, 2000⟩)
    for _ in [:100] do
      if (← child.tryWait).isSome then throw (IO.userError "registry exited before readiness")
      if (← (registry.lookup scope key).toBaseIO).isOk then return ← check registry
      IO.sleep 40
    throw (IO.userError "registry listener was unavailable")
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

private def checkManifest : IO Unit := do
  for bad in [#[], #[⟨"east", 0, 1⟩], #[⟨"east", 3, 2⟩], #[⟨"east", 1, maximum + 1⟩],
      #[⟨"west", 1, 3⟩], #[⟨"east", 1, 2⟩, ⟨"east", 3, 4⟩],
      #[⟨"east", 1, 2⟩, ⟨"west", 2, 4⟩],
      #[⟨"east", 1, 1⟩, ⟨"west", 2, 5⟩, ⟨"north", 3, 4⟩]] do
    require (!(Allocation.reserve "east" bad).isOk) "accepted an invalid invocation range assignment"

private def checkPin (sqlite directory : System.FilePath) : IO Unit := do
  let database := directory / "pin.sqlite"
  let old ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let plan : Array InvocationRange := #[⟨"one", 1, 2⟩, ⟨"two", 3, 4⟩]
  let first ← IO.ofExcept (Allocation.reserve "one" plan)
  let second ← IO.ofExcept (Allocation.reserve "two" plan)
  let selectOwner := SQLiteJobsetRunRegistry.openWithRange sqlite database
  let a ← IO.asTask (prio := .dedicated) (selectOwner first)
  let b ← IO.asTask (prio := .dedicated) (selectOwner second)
  let left ← IO.wait a
  let right ← IO.wait b
  require (left.isOk != right.isOk) "different owners both claimed one empty registry"
  let winner := if left.isOk then "one" else "two"
  let registry ← selectOwner (← IO.ofExcept (Allocation.reserve winner plan.reverse))
  let changed := if left.isOk then plan.set! 1 ⟨"two", 5, 6⟩ else plan.set! 0 ⟨"one", 7, 8⟩
  refused (selectOwner (← IO.ofExcept (Allocation.reserve winner changed))) "changed another owner's range"
  refused (old.ensure scope key input input) "stale unpartitioned writer bypassed the assignment"
  refused (SQLiteJobsetRunRegistry.openRegistry sqlite database) "omitting the assignment reopened the registry"
  refused (SQLiteJobsetRunRegistry.openAttachedRegistry sqlite database winner.toUTF8) "attached an unrelated gateway"
  refused (IO.Process.run { cmd := sqlite.toString, args := #["-batch", "-bail", "-init", "/dev/null",
    database.toString, "INSERT INTO hydra_jobset_runs(scope,trigger,submission,binding) VALUES(X'',X'',X'',X'');"] })
    "legacy SQL allocated outside the configured protocol"
  let .accepted firstRun ← registry.ensure scope key input input
    | throw (IO.userError "pinned registry lost its first key")
  require (firstRun.attempt.invocation.toNat == (if left.isOk then first.first else second.first))
    "failed claims changed the allocation"
  let queue ← SQLiteJobsetRunRegistry.openReader sqlite database
  require ((← queue.inventory scope).size == 1) "scheduler could not read the registration"
  refused (queue.ensure scope key input input) "scheduler reader acquired write authority"
  let legacy := directory / "ordinary.sqlite"
  let unpartitioned ← SQLiteJobsetRunRegistry.openRegistry sqlite legacy
  let .accepted _ ← unpartitioned.ensure scope key input input | throw (IO.userError "legacy registration failed")
  refused (SQLiteJobsetRunRegistry.openWithRange sqlite legacy first) "silently migrated an existing registration"

def main (args : List String) : IO Unit := do
  let [sqlite, directory, service] := args | throw (IO.userError "expected SQLITE DIRECTORY TRIGGER_REGISTRY")
  IO.FS.createDirAll directory
  let directory ← IO.FS.realPath directory
  checkManifest
  checkPin sqlite directory
  let journal ← Hydra.Evaluator.SQLiteJournal.openJournal sqlite (directory / "shared.sqlite")
  let serve := withRegistry sqlite directory service
  serve "east" ranges fun east => serve "west" ranges.reverse fun west => do
    for (owner, expected, source) in [(east, maximum - 2, "east"), (west, maximum, "west")] do
      let .accepted run ← owner.ensure scope key input source.toUTF8
        | throw (IO.userError "independent registry refused the same local trigger")
      require (run.attempt == ⟨expected.toUInt64, 0⟩) "listener ignored its assigned interval"
      let .created ← journal.begin run.attempt source.toUTF8
        | throw (IO.userError "independent invocations collided in a shared evaluator journal")
    let .accepted last ← east.ensure scope (key.push 1) input input
      | throw (IO.userError "lost the last key in an inclusive interval")
    require (last.attempt.invocation.toNat == maximum - 1) "wrong last key"
  for (authority, expected) in [("west", maximum), ("east", maximum - 2)] do
    serve authority ranges fun restarted => do
      let .exhausted ← restarted.ensure scope (key.push 2) input input
        | throw (IO.userError "exhausted registry escaped its range")
      let .replayed prior ← restarted.ensure scope key input "changed".toUTF8
        | throw (IO.userError "exhaustion hid the committed receipt")
      require (prior.attempt.invocation.toNat == expected && prior.binding == authority.toUTF8)
        "restart changed the journal key or source"
      let .conflict ← restarted.ensure scope key (input.push 1) input
        | throw (IO.userError "exhaustion hid a conflicting request")
  IO.println "independent registry ranges, shared journal, pinned restart and exhaustion passed"
