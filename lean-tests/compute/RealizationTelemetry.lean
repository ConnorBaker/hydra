import HydraPlanning.HeldLoad
import HydraMeteringLaws.PhaseAccounting
import HydraNixExecution.RealizationTelemetry
import HydraPlanningSystemd.SystemdBaseline
import HydraNixExecutionLaws.RealizationTelemetry
import HydraTestSupport.Assertions

open Hydra.Controller.Planning

open Lean Hydra.Agent.ExecutionBoundary Hydra.Agent.RealizationTelemetry
open Hydra.Usage.SystemdTelemetry (attach)
open Hydra.TestSupport (expect)

private def manager (shell chmod root : System.FilePath) : IO System.FilePath := do
  let executable := root / "systemctl-fixture"
  IO.FS.writeFile executable (s!"#!{shell}\n" ++ "
IFS= read -r expected < \"$0.unit\"
test \"$5\" = \"$expected\" || exit 27
if test \"$3\" = --property=ExecMainStartTimestampMonotonic; then
  while IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"$0.start\"
  if test -s \"$0.arm\"; then
    IFS= read -r left < \"$0.arm\"
    printf '%s\\n' \"$left\" > \"$0.left\"
    : > \"$0.arm\"
  fi
  exit
fi
if test -s \"$0.left\"; then
  IFS= read -r left < \"$0.left\"
  if test \"$left\" = 0; then
    : > \"$0.left\"
    . \"$0.action\" || exit 31
  else
    printf '%s\\n' \"$((left-1))\" > \"$0.left\"
  fi
fi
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

private def checkForecast (meter : Hydra.Scheduler.HeldLoad.Meter)
    (sample : Baseline.Pair) (bytes : Nat) (cpu : Option Nat := none) : IO Unit := do
  let pair : Baseline.Pair ← IO.ofExcept (fromJson? (SystemdBaseline.encode sample))
  let cut := pair.lastAtMs
  let policy : Baseline.Policy := ⟨meter, pair.last.clockUsec - pair.first.clockUsec, 100⟩
  let some binding := Baseline.bindAt cut policy pair | throw (IO.userError "baseline binding")
  let profile : Hydra.Usage.PhaseProfile.RetainedProfile :=
    ⟨⟨"history", meter.worker, "eval", cut⟩, ⟨"journal", "1/0", "occurrence"⟩,
      #[⟨100, some 1, none, some 7⟩], some .elapsed, some meter.scope, .evaluation⟩
  let config : Hydra.Scheduler.HeldLoad.Config :=
    ⟨"history", ⟨"snapshot", cut, cut, cut + 1, #[binding]⟩, 100, 1,
      #[⟨meter.worker, .cpuMilli, 1000, ⟨.resourceGroup, none⟩⟩,
        ⟨meter.worker, .memoryBytes, 4096, ⟨.resourceGroup, some .charged⟩⟩],
      #[⟨"next", "here", 0, ⟨meter.worker, "eval", .evaluation,
        profile.citation, profile.execution, .postSpawn, 0⟩⟩]⟩
  let result ← IO.ofExcept (Hydra.Scheduler.HeldLoad.project config
    #[⟨meter, pair.first, pair.last⟩] #[⟨profile, .postSpawn, 0, .sampleLimit⟩] cut)
  if let some rate := cpu then
    let #[load, memory] := result.report.resources | throw (IO.userError "expected two resources")
    expect (load.name == Hydra.Scheduler.PhaseTelemetry.name meter.worker .cpuMilli 0 &&
      load.held == rate && memory.held == bytes && result.report.offers.map (·.charges) == #[#[10, 7]])
      "lost measured CPU load or gauge"
    return
  let #[only] := result.report.resources | throw (IO.userError "expected only charged memory")
  expect (only.name == Hydra.Scheduler.PhaseTelemetry.name meter.worker .memoryBytes 0 &&
      only.held == bytes && result.report.offers.map (·.charges) == #[#[7]])
    "memory-only projection lost the endpoint gauge or invented CPU load"

private def checkPin (manager root stat : System.FilePath) : IO Unit := do
  let unit := "owner.service"
  let invocation := "33333333333333333333333333333333"
  let mount := root / "cgroup"
  let path := mount / "system.slice" / unit
  let old := mount / "saved"
  IO.FS.writeFile (root / "systemctl-fixture.unit") (unit ++ "\n")
  view root invocation unit
  let seed := fun (n : Nat) => do
    IO.FS.createDirAll path
    IO.FS.writeFile (path / "cpu.stat") s!"usage_usec {n}\n"
    IO.FS.writeFile (path / "memory.current") "42\n"
  let .ok id ← (IO.FS.readFile "/proc/sys/kernel/random/boot_id").toBaseIO
    | return ← IO.eprintln "Cgroup pin fixture unavailable without the Linux boot ID"
  let boot := id.trimAscii.toString
  let pin : IO SystemdBaseline.Pin := do
    let result ← IO.Process.output {cmd := stat.toString, args := #["-L", "-c", "%d:%i", "--", path.toString]}
    expect (result.exitCode == 0) "independent epoch unavailable"
    let identity := s!"system.slice/{unit}/@{boot}:{result.stdout.trimAscii}"
    return ⟨stat, ⟨"primary", ⟨"linux-cgroup-v2", identity, .resourceGroup, some .charged⟩,
      invocation, boot⟩⟩
  let sample := fun (p : SystemdBaseline.Pin) wait => p.collect manager mount unit "primary" wait true
  let replace := do
    IO.FS.rename path old
    seed 165
  seed 70
  let original ← pin
  checkForecast original.expected (← sample original (pure ())) 42 (some 0)
  IO.FS.removeFile (path / "cpu.stat")
  checkForecast original.expected (← sample original (seed 70)) 42
  expect (!(← (sample original replace).toBaseIO).isOk) "pinned pair spanned replacement"
  expect (!(← (sample original (pure ())).toBaseIO).isOk) "old pin accepted replacement"
  let fresh ← pin
  let second ← sample fresh (pure ())
  checkForecast fresh.expected second 42 (some 0)
  let mismatch := fun (pair : Baseline.Pair) =>
    (Baseline.bindAt pair.lastAtMs ⟨original.expected, 10000000, 100⟩ pair).isNone
  expect (mismatch second) "old policy accepted a different cgroup"
  expect (!(← (sample {fresh with stat := root / "missing"} (pure ())).toBaseIO).isOk)
    "epoch failure silently downgraded"
  IO.FS.rename path (mount / "replacement")
  IO.FS.rename old path
  let some weak ← attach manager mount unit (some invocation)
    | throw (IO.userError "legacy attachment failed")
  let mixed ← SystemdBaseline.collect weak "primary" (pure boot) replace
  expect (mixed.first.cpuUsec == some 70 && mixed.last.cpuUsec == some 165 && mismatch mixed)
    "legacy interval or pinned policy changed"
  let elapsed := mixed.last.clockUsec - mixed.first.clockUsec
  checkForecast ⟨"primary", weak.scope, invocation, boot⟩ mixed 42 (some ((95000 + elapsed - 1) / elapsed))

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
  let boot := "2b7826bb-a6fa-4919-bd73-3a7c8dfc8223"
  let sample := SystemdBaseline.collect replacement "primary" (pure boot)
  let idle ← sample (pure ())
  let pair : Baseline.Pair ← IO.ofExcept (fromJson? (SystemdBaseline.encode idle))
  expect (pair.meter.scope == replacement.scope && pair.meter.incarnation == second &&
    pair.meter.clockId == boot && pair.meter.worker == "primary" &&
    pair.first.cpuUsec == some 350 && pair.last.cpuUsec == some 350 &&
    pair.last.memoryBytes.isNone && pair.lastAtMs > 0)
    "the baseline must preserve a measured idle population and its epoch"
  let usage := fun (value : Nat) => IO.FS.writeFile (meter / "cpu.stat") s!"usage_usec {value}\n"
  let busy ← sample (usage 650)
  expect (busy.first.cpuUsec == some 350 && busy.last.cpuUsec == some 650 &&
    busy.first.clockUsec < busy.last.clockUsec) "the populated interval must retain both readings"
  expect (!(← (sample (usage 100)).toBaseIO).isOk) "counter reset became a reading"
  expect (!(← (sample (IO.FS.removeFile (meter / "cpu.stat"))).toBaseIO).isOk)
    "missing CPU became zero"
  let memory := meter / "memory.current"
  let optional := fun wait => SystemdBaseline.collect replacement "primary" (pure boot) wait (allowMemoryOnly := true)
  let expected : Hydra.Scheduler.HeldLoad.Meter := ⟨"primary", replacement.scope, second, boot⟩
  for bytes in [0, 1024] do
    IO.FS.writeFile memory s!"{bytes}\n"
    expect (!(← (sample (pure ())).toBaseIO).isOk) "default export lost the CPU requirement"
    checkForecast expected (← optional (pure ())) bytes
  expect (!(← (optional (IO.FS.removeFile memory)).toBaseIO).isOk)
    "the first memory reading stood in for a missing endpoint"
  usage 100
  IO.FS.writeFile memory "0\n"
  expect (!(← (optional (usage 0)).toBaseIO).isOk) "a memory reading hid a CPU reset"
  checkForecast expected (← optional (IO.FS.removeFile (meter / "cpu.stat"))) 0
  expect (!(← (optional (view root first unit)).toBaseIO).isOk)
    "a memory gauge survived a change of invocation"
  view root second unit
  usage 100
  expect (!(← (sample (view root first unit)).toBaseIO).isOk)
    "a different service invocation completed the original pair"
  expect (SystemdBaseline.endpointMs 1000999 9000 7000 == some 998 &&
    (SystemdBaseline.endpointMs 1000999 7000 9000).isNone)
    "late identity checks must not refresh the endpoint"

/-- Run the installed command with a manager that keeps the same unit,
invocation and start across a replacement. Trigger after complete readings. -/
private def checkPinnedCommand (root tools : System.FilePath) (collector : String)
    (target : Target) (invocation : String) (start : Nat) : IO Unit := do
  let .ok id ← (IO.FS.readFile "/proc/sys/kernel/random/boot_id").toBaseIO
    | return ← IO.eprintln "No Linux boot ID for the recording pin fixture"
  let base := root / "cgroup" / "system.slice"
  let path := base / target.unit
  let original := base / "original"
  let staged := base / "next"
  let file := root / "collect.json"
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let stat := tools / "stat"
  let result ← IO.Process.output {cmd := stat.toString, args := #["-L", "-c", "%d:%i", "--", path.toString]}
  expect (result.exitCode == 0) "independent build cgroup epoch unavailable"
  let name := s!"system.slice/{target.unit}/@{id.trimAscii}:{result.stdout.trimAscii}"
  let scope : Hydra.Usage.PhaseProfile.Scope := ⟨"linux-cgroup-v2", name, .resourceGroup, some .charged⟩
  let pin := Json.mkObj [("scope", toJson scope), ("invocation", toJson invocation),
    ("stat", toJson stat), ("launchUsec", toJson start)]
  let run := fun (policy : Json) (count : Nat) => do
    let request := (config.setObjVal! "pin" policy).setObjVal! "intervals" (toJson count)
    IO.FS.writeFile file request.compress
    IO.Process.output {cmd := collector, args := #["--recording", file.toString]}
  let reject := fun policy count label => do
    let output ← run policy count
    expect (output.exitCode != 0 && output.stdout.isEmpty) s!"{label}: {output.stdout}"
  let arm := fun (readings : Nat) (action : String) => do
    IO.FS.writeFile (root / "systemctl-fixture.action") ("set -e\n" ++ action ++ "\n")
    IO.FS.writeFile (root / "systemctl-fixture.arm") s!"{2 * readings}\n"
  let setCpu := fun (dir : System.FilePath) (n : Nat) =>
    IO.FS.writeFile (dir / "cpu.stat") s!"usage_usec {n}\n"
  let swap := fun readings => do
    IO.FS.createDir staged
    setCpu staged 165
    IO.FS.writeFile (staged / "memory.current") "0\n"
    let mv := tools / "mv"
    arm readings s!"'{mv}' '{path}' '{original}'\n'{mv}' '{staged}' '{path}'"
  let restore := fun (key : String) => do
    expect (← original.pathExists) "fixture failed to replace the directory"
    IO.FS.rename path (base / key)
    IO.FS.rename original path
  setCpu path 70
  swap 1
  let weak ← IO.Process.output {cmd := collector, args := #["--recording", file.toString]}
  let mixed : Hydra.Usage.PhaseRecording.Recording ← IO.ofExcept (Json.parse weak.stdout >>= fromJson?)
  expect (mixed.profile.points.map (·.cpuUsec) == #[some 95]) "path-only fixture did not cross meters"
  restore "legacy"
  swap 1
  reject pin 1 "pinned recording spanned replacement"
  reject pin 1 "retry silently acquired the new population"
  restore "swapped"
  swap 2
  reject pin 2 "a surviving prefix was presented as complete"
  restore "partial"
  arm 1 s!"printf 'usage_usec 60\\n' > '{path / "cpu.stat"}'"
  reject pin 1 "a reset became measured zero"
  IO.FS.removeFile (path / "cpu.stat")
  reject pin 1 "missing CPU became measured zero"
  setCpu path 70
  arm 1 s!"printf 'InvocationID={invocation}\\nExecMainStartTimestampMonotonic=1\\n' > \"$0.start\""
  reject pin 1 "changed launch during collection"
  IO.FS.writeFile (root / "systemctl-fixture.start")
    s!"InvocationID={invocation}\nExecMainStartTimestampMonotonic={start}\n"
  for wrong in [Json.null, pin.setObjVal! "stat" (toJson (root / "missing")),
      pin.setObjVal! "invocation" (toJson "11111111111111111111111111111111"),
      pin.setObjVal! "launchUsec" (toJson (start + 1))] do
    reject wrong 1 "invalid pin permitted a weaker recording"
  let output ← run pin 1
  let recording : Hydra.Usage.PhaseRecording.Recording ← IO.ofExcept (Json.parse output.stdout >>= fromJson?)
  expect (output.exitCode == 0 && recording.profile.scope == some scope &&
    recording.profile.points.map (·.cpuUsec) == #[some 0]) "lost measured zero or pinned population"
  arm 1 s!"printf 'usage_usec 73\\n' > '{path / "cpu.stat"}'"
  let active ← run pin 2
  let measured : Hydra.Usage.PhaseRecording.Recording ← IO.ofExcept (Json.parse active.stdout >>= fromJson?)
  expect (active.exitCode == 0 && measured.profile.scope == some scope &&
    measured.profile.points.map (·.cpuUsec) == #[some 3, some 0]) "lost complete positive and zero increments"
  -- The same retained bytes give a measured increment only for the named
  -- scope and occurrence. The scheduler additionally checks the citation.
  let p := measured.profile
  let selected : Hydra.Usage.PhaseRecording.Selection :=
    ⟨target.worker, target.workKey, .realization, p.citation,
      ⟨target.identity.boundary, target.attempt, target.identity.occurrence⟩, .launch, 0⟩
  let cut := p.citation.recordedAtMs
  let charge := fun (s : Hydra.Usage.PhaseRecording.Selection) meter =>
    p.cpuFor meter .elapsed s.execution s.kind s.worker s.workKey
  let #[a, b] := p.points | throw (IO.userError "expected two measured intervals")
  let total := Hydra.Usage.PhaseAccounting.cpuTotal
  let replay := Hydra.Usage.PhaseRecording.byCitation
  let history := replay #[measured]
  expect ((selected.select history cut).isOk && charge selected scope == some 3 &&
    total [a] == some 3 && total [b] == some 0 && total [] == none)
    "selected CPU charge disagrees with the two measured intervals"
  for wrong in [{selected with worker := "worker-b"}, {selected with workKey := "another recipe"},
      {selected with execution.occurrence := "7-1-5"}] do
    expect (!(wrong.select history cut).isOk && (charge wrong scope).isNone)
      "the unchanged CPU series paid for another worker, workload or occurrence"
  expect ((charge selected {scope with identity := "replacement"}).isNone &&
    !(selected.select (replay #[measured, measured]) cut).isOk &&
    !(({selected with reference := .postSpawn}).select history cut).isOk)
    "accepted a different meter, repeated citation or changed reference"
  let other := {measured with profile.citation.build := "11111111111111111111111111111111"}
  expect (other.profile.cpuFor scope .elapsed selected.execution selected.kind
    selected.worker selected.workKey == some 3 && !(selected.select (replay #[other]) cut).isOk)
    "the original citation selected a different invocation"
  let bare ← IO.Process.output {cmd := collector, args := #[file.toString]}
  expect (bare.exitCode != 0 && bare.stdout.isEmpty) "bare mode ignored the recording pin"
  setCpu path 100

private def checkCommands (root manager tools : System.FilePath) (collector forecast : String)
    (target : Target) (invocation : String) : IO Unit := do
  let file := root / "collect.json"
  IO.FS.writeFile file (Json.mkObj [
    ("boundary", toJson (root / "boundary")), ("systemctl", toJson manager),
    ("cgroupRoot", toJson (root / "cgroup")), ("request", toJson "7"), ("generation", toJson "1"),
    ("assignment", toJson 4), ("operation", toJson "3"), ("claimant", toJson "2"),
    ("descriptor", toJson "exact descriptor"), ("worker", toJson target.worker),
    ("workKey", toJson target.workKey), ("intervals", toJson 1), ("intervalMs", toJson 10)]).compress
  let legacy ← IO.Process.output { cmd := collector, args := #[file.toString] }
  let profiles : Array Hydra.Usage.PhaseProfile.RetainedProfile ←
    IO.ofExcept (Json.parse legacy.stdout >>= fromJson?)
  expect (legacy.exitCode == 0 && profiles.size == 1) "the original command still emits profiles"
  let launch := root / "systemctl-fixture.start"
  let run := IO.Process.output { cmd := collector, args := #["--recording", file.toString] }
  let id := s!"InvocationID={invocation}\n"
  let field := "ExecMainStartTimestampMonotonic="
  let now := (← IO.monoNanosNow) / 1000
  for invalid in [id, id ++ field ++ "0\n", id ++ field ++ s!"{now + 60000000}\n",
      id ++ field ++ "1\n" ++ field ++ "2\n", "InvocationID=11111111111111111111111111111111\n" ++
        field ++ "1\n"] do
    IO.FS.writeFile launch invalid
    let rejected ← run
    expect (rejected.exitCode != 0 && rejected.stdout.isEmpty) "unverified launch supplied a recording"
  let before := (← IO.monoNanosNow) / 1000
  let start := before - 5000
  IO.FS.writeFile launch (field ++ s!"{start}\n" ++ id)
  let output ← run
  let after := (← IO.monoNanosNow) / 1000
  expect (output.exitCode == 0) output.stderr
  let raw ← IO.ofExcept (Json.parse output.stdout)
  let recording : Hydra.Usage.PhaseRecording.Recording ← IO.ofExcept (fromJson? raw)
  let p := recording.profile
  let #[point] := p.points | throw (IO.userError "missing interval")
  expect (recording.reference == .launch && recording.stopped == .sampleLimit &&
    start + recording.offsetUsec ≥ before && start + recording.offsetUsec + point.runningUsec ≤ after &&
    p.kind == .realization && p.citation.build == invocation &&
    p.execution.occurrence == target.identity.occurrence && p.execution.authority == target.identity.boundary &&
    p.execution.attempt == target.attempt && p.citation.worker == target.worker &&
    p.citation.key == target.workKey && (← IO.ofExcept (raw.getObjValAs? String "unit")) == target.unit)
    "recording lost its launch, time bounds or admission"
  let path := root / "recording.json"
  IO.FS.writeFile path output.stdout
  -- Move the proposed event so the sole observed interval fills exactly one slot.
  let width := point.runningUsec
  let offset := width - recording.offsetUsec % width
  let slots := (offset + recording.offsetUsec) / width + 1
  let cut := p.citation.recordedAtMs
  let series := Json.mkObj [("worker", toJson target.worker), ("metric", toJson "cpuMilli"),
    ("limit", toJson 1000), ("held", toJson (Array.replicate slots 0)),
    ("measurement", Json.mkObj [("domain", toJson "resourceGroup")])]
  let grid := Json.mkObj [("originMs", toJson cut), ("clock", toJson "elapsed"),
    ("slotUsec", toJson width), ("slots", toJson slots), ("series", toJson #[series])]
  let selection : Hydra.Usage.PhaseRecording.Selection :=
    ⟨target.worker, target.workKey, .realization, p.citation, p.execution, .launch, 0⟩
  let offer := ((toJson selection).setObjVal! "request" (toJson "next")).setObjVal! "alternative" (toJson "local")
  let config := root / "forecast.json"
  for delay in [offset, offset + 1] do
    IO.FS.writeFile config (Json.mkObj [("history", toJson "test"), ("grid", grid),
      ("recordings", toJson #[path]), ("cutMs", toJson cut),
      ("offers", toJson #[offer.setObjVal! "offsetUsec" (toJson delay)])]).compress
    let projected ← IO.Process.output { cmd := forecast, args := #[config.toString] }
    expect (projected.exitCode == 0) projected.stderr
    let report ← IO.ofExcept (Json.parse projected.stdout)
    let offers ← IO.ofExcept (report.getObjValAs? (Array Json) "offers")
    if delay == offset then
      let #[row] := offers | throw (IO.userError "missing realization projection")
      expect ((← IO.ofExcept (row.getObjValAs? (Array Nat) "charges")) == #[0]) "lost measured zero"
    else expect offers.isEmpty "a partial interval became a complete grid cell"

  if System.Platform.isLinux then checkPinnedCommand root tools collector target invocation start

def main (args : List String) : IO Unit := do
  let [shell, chmod, directory, collector, forecast] := args
    | throw (IO.userError "expected shell, chmod, fixtures directory, collector and forecast")
  let root := System.FilePath.mk directory
  let manager ← manager shell chmod root
  checkAttachment manager root
  let some tools := (System.FilePath.mk chmod).parent | throw (IO.userError "missing tools directory")
  if System.Platform.isLinux then checkPin manager root (tools / "stat")
  IO.FS.createDir (root / "boundary")
  IO.FS.writeFile (root / "boundary" / "boundary.json") "000102030405060708090a0b0c0d0eff"
  let boundary ← Boundary.reopen (root / "boundary")
  let binding : Hydra.Agent.Control.DispatchHandle := ⟨⟨7, 1⟩, ⟨3, 2, 4, "exact descriptor"⟩⟩
  let early ← (Target.openAdmitted boundary binding "worker-a" "recipe").toBaseIO
  expect (!early.isOk) "a pending binding cannot open a measured occurrence"
  let recorded ← boundary.run binding do
    let wrong := { binding with dispatch := { binding.dispatch with descriptor := "different descriptor" } }
    let exact ← (Target.openAdmitted boundary wrong "worker-a" "recipe").toBaseIO
    expect (!exact.isOk) "the admission check must compare the whole exact grant"
    let target ← Target.openAdmitted boundary binding "worker-a" "recipe"
    expect (target.identity.occurrence == "7-1-4" && target.attempt == "7/1")
      "the reader must retain the exact attempt and assignment occurrence"
    expect (target.unit == "hydra-build-000102030405060708090a0b0c0d0eff-7-1-4.service" &&
      Hydra.Agent.NixExecutionBoundary.executorUnitName target.identity ==
        "hydra-executor-000102030405060708090a0b0c0d0eff-7-1-4.service")
      "the observer must select the managed build unit for this scope and occurrence"
    let meter := root / "cgroup" / "system.slice" / target.unit
    IO.FS.createDirAll meter
    let first := "00000000000000000000000000000001"
    let second := "00000000000000000000000000000002"
    IO.FS.writeFile (root / "systemctl-fixture.unit") (target.unit ++ "\n")
    IO.FS.writeFile (meter / "cpu.stat") "usage_usec 100\nuser_usec 50\n"
    IO.FS.writeFile (meter / "memory.current") "0\n"
    view root first target.unit
    checkCommands root manager tools collector forecast target first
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
