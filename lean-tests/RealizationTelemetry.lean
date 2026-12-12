import Hydra.Agent.RealizationTelemetry

open Lean Hydra.Agent.ExecutionBoundary Hydra.Agent.RealizationTelemetry
open Hydra.Usage.SystemdTelemetry (attach)

private def expect (holds : Bool) (label : String) : IO Unit :=
  unless holds do throw (IO.userError label)

private def manager (shell chmod root : System.FilePath) : IO System.FilePath := do
  let executable := root / "systemctl-fixture"
  IO.FS.writeFile executable (s!"#!{shell}\n" ++ "
IFS= read -r expected < \"$0.unit\"
test \"$5\" = \"$expected\" || exit 27
while IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"$0.view\"
if test -s \"$0.next\"; then
  while IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"$0.next\" > \"$0.view\"
  : > \"$0.next\"
fi
")
  let changed ← IO.Process.output { cmd := chmod.toString, args := #["+x", executable.toString] }
  expect (changed.exitCode == 0) "could not activate the fixture manager"
  return executable

private def view (root : System.FilePath) (invocation unit : String) : IO Unit :=
  IO.FS.writeFile (root / "systemctl-fixture.view")
    s!"InvocationID={invocation}\nControlGroup=/system.slice/{unit}\n"

private def checkAttachment (manager root : System.FilePath) : IO Unit := do
  let unit := "meter-fixture.service"
  let first := "11111111111111111111111111111111"
  let second := "22222222222222222222222222222222"
  let mount := root / "cgroup"
  IO.FS.writeFile (root / "systemctl-fixture.unit") (unit ++ "\n")
  let meter := mount / "system.slice" / unit
  IO.FS.createDirAll meter
  IO.FS.writeFile (meter / "cpu.stat") "usage_usec 100\n"
  let group := s!"ControlGroup=/system.slice/{unit}\n"
  let id := s!"InvocationID={first}\n"
  for invalid in [group, "InvocationID=\n" ++ group,
      "InvocationID=00000000000000000000000000000000\n" ++ group,
      id ++ group ++ "InvocationID=bad=bad\n", id ++ group ++ "ControlGroup=/bogus=x\n",
      id ++ "ControlGroup=/system.slice/wrong.service\n", id ++ s!"ControlGroup=/../{unit}\n"] do
    IO.FS.writeFile (root / "systemctl-fixture.view") invalid
    expect (← attach manager mount unit).isNone "ambiguous or invalid unit observation"
  view root first unit
  expect (← attach manager mount unit (some second)).isNone "unexpected initial invocation"
  let some bound ← attach manager mount unit (some first)
    | throw (IO.userError "expected the witnessed invocation")
  let some observed ← bound.read | throw (IO.userError "no baseline meter reading")
  expect (bound.unit == unit && bound.invocation == first && observed.incarnation == first &&
    bound.scope.identity == s!"system.slice/{unit}" && observed.cpuUsec == some 100 &&
    observed.memoryBytes.isNone)
    "the initial reading must identify the original invocation and meter path"
  -- After replying to the first check, the fixture serves a different answer.
  let next := root / "systemctl-fixture.next"
  IO.FS.writeFile next (id ++ s!"ControlGroup=/other.slice/{unit}\n")
  expect (← bound.read).isNone "a changed parent during a read must invalidate that sample"
  view root first unit
  IO.FS.writeFile (mount / bound.cgroup / "cpu.stat") "usage_usec 350\n"
  IO.FS.writeFile next (s!"InvocationID={second}\n" ++ group)
  expect (← bound.read).isNone "an invocation change during a read must invalidate that sample"
  expect (← bound.read).isNone "the original meter must reject path reuse"
  let some replacement ← attach manager mount unit (some second)
    | throw (IO.userError "the replacement should support its own attachment")
  let some current ← replacement.read | throw (IO.userError "no replacement reading")
  expect (current.incarnation == second && current.cpuUsec == some 350 && replacement.scope == bound.scope)
    "the same meter path and increasing counter can belong to a different physical start"

def main (args : List String) : IO Unit := do
  let [shell, chmod, directory] := args | throw (IO.userError "expected shell, chmod and fixtures directory")
  let root := System.FilePath.mk directory
  let manager ← manager shell chmod root
  checkAttachment manager root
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
    IO.FS.writeFile (meter / "cpu.stat") "usage_usec 100\nuser_usec 50\n"
    IO.FS.writeFile (meter / "memory.current") "0\n"
    view root first target.unit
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
