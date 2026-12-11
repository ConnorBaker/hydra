import Hydra.Agent.RealizationTelemetry

open Lean Hydra.Agent.ExecutionBoundary Hydra.Agent.RealizationTelemetry

private def expect (holds : Bool) (label : String) : IO Unit :=
  unless holds do throw (IO.userError label)

private def manager (shell chmod root : System.FilePath) : IO System.FilePath := do
  let executable := root / "systemctl-fixture"
  IO.FS.writeFile executable (s!"#!{shell}\n" ++ "
IFS= read -r expected < \"$0.unit\"
test \"$5\" = \"$expected\" || exit 27
while IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"$0.view\"
")
  let changed ← IO.Process.output { cmd := chmod.toString, args := #["+x", executable.toString] }
  expect (changed.exitCode == 0) "could not activate the fixture manager"
  return executable

private def view (root : System.FilePath) (invocation unit : String) : IO Unit :=
  IO.FS.writeFile (root / "systemctl-fixture.view")
    s!"InvocationID={invocation}\nControlGroup=/system.slice/{unit}\n"

def main (args : List String) : IO Unit := do
  let [shell, chmod, directory] := args | throw (IO.userError "expected shell, chmod and fixtures directory")
  let root := System.FilePath.mk directory
  let manager ← manager shell chmod root
  let boundary ← Boundary.openNew (root / "boundary")
  let binding : Binding := ⟨⟨7, 1⟩, ⟨3, 2, 4, "exact descriptor"⟩⟩
  let early ← (Target.openAdmitted boundary binding "worker-a" "recipe").toBaseIO
  expect (!early.isOk) "a pending binding cannot open a measured occurrence"
  let recorded ← boundary.run binding do
    let wrong := { binding with dispatch := { binding.dispatch with descriptor := "different descriptor" } }
    let exact ← (Target.openAdmitted boundary wrong "worker-a" "recipe").toBaseIO
    expect (!exact.isOk) "the admission check must compare the whole exact grant"
    let target ← Target.openAdmitted boundary binding "worker-a" "recipe"
    expect (target.identity.occurrence == "7-1-4" && target.attempt == "7/1")
      "the reader must retain the exact attempt and assignment occurrence"
    let meter := root / "cgroup" / "system.slice" / target.unit
    IO.FS.createDirAll meter
    let first := "00000000000000000000000000000001"
    let second := "00000000000000000000000000000002"
    IO.FS.writeFile (root / "systemctl-fixture.unit") (target.unit ++ "\n")
    view root first target.unit
    IO.FS.writeFile (meter / "cpu.stat") "usage_usec 100\nuser_usec 50\n"
    IO.FS.writeFile (meter / "memory.current") "0\n"
    let some reader ← openSystemd manager (root / "cgroup") target
      | throw (IO.userError "the original managed unit was not attached")
    let passes ← IO.mkRef (0 : Nat)
    let observed ← collect reader 4 do
      passes.modify (· + 1)
      match ← passes.get with
      | 1 => pure ()
      | 2 =>
        IO.FS.writeFile (meter / "cpu.stat") "usage_usec 50\nuser_usec 20\n"
        IO.FS.removeFile (meter / "memory.current")
      | _ => view root second target.unit
    expect (observed.stopped == .sourceUnavailable) "replacement must stop the original source"
    let some profile := observed.profile | throw (IO.userError "no retained profile")
    let #[firstPoint, secondPoint] := profile.points | throw (IO.userError "incorrect retained intervals")
    expect (profile.citation.build == first && profile.citation.worker == "worker-a" &&
      profile.citation.key == "recipe" && profile.execution.authority == boundary.name &&
      profile.execution.occurrence == "7-1-4" && profile.clock == some .elapsed &&
      (profile.scope.map (·.domain)) == some .resourceGroup &&
      (profile.scope.bind (·.memoryBasis)) == some .charged)
      "profile must preserve invocation, worker, attempt, authority and clock basis"
    expect (firstPoint.cpuUsec == some 0 && firstPoint.memoryBytes == some 0 && firstPoint.runnableMilli.isNone)
      "a read zero stays known, without inferring runnable demand"
    expect (secondPoint.cpuUsec.isNone && secondPoint.memoryBytes.isNone && secondPoint.runnableMilli.isNone)
      "a reset counter and missing gauge must stay unknown"
    expect ((← reader.read).isNone) "the pinned reader must never attach to the replacement invocation"
    IO.FS.writeFile (root / "profile.json") (toJson #[profile]).compress
    return "whole action result"
  expect (recorded == some "whole action result") "the observer must leave the result unaffected"
  let finished ← (Target.openAdmitted boundary binding "worker-a" "recipe").toBaseIO
  expect (!finished.isOk) "a completed occurrence cannot bind a cold reader to a reused path"
  let quiet ← boundary.retire binding
  expect (quiet.isSome) "the managed action's own join must still supply quiescence"
