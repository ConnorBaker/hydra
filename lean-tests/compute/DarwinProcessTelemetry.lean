import HydraPlanning.PhaseTelemetry.Projection
import HydraMetering.PhaseRecording
import HydraMeteringDarwin.ProcessTelemetry
import HydraMeteringDarwinLaws.ProcessTelemetry

open Hydra.Usage Hydra.Usage.PhaseSampler

private def checkConversion : IO Unit := do
  let decode := Darwin.reading "test" 10 ⟨125, 3⟩
  let some sample := decode "10 24000 18446744073709551615 1 0 125 3\n"
    | throw (IO.userError "valid reading dropped")
  unless sample.clockUsec == 1000 && sample.cpuUsec == some (2^64 / 24) &&
      sample.memoryBytes == some 0 && sample.runnableMilli.isNone do
    throw (IO.userError "conversion or metric availability")
  for invalid in ["11 24000 1 1 3 125 3", "10 9 1 1 3 125 3", "10 11 1 1 3 125 0",
      "10 11 1 1 3 0 3", "10 11 1 1 3 125", "10 11 -1 1 3 125 3"] do
    if (decode invalid).isSome then throw (IO.userError s!"accepted {invalid}")

private def checkIntervals : IO Unit := do
  let read := Darwin.checkedReading "child" 10 ⟨125, 3⟩
  let initial := "10 24000 72 0 8 125 3"
  let some before := read 0 none initial | throw (IO.userError "missing initial reading")
  unless (read 1 none initial).isNone && (read 0 (some 0) initial).isNone &&
      (read 0 (some 1) initial).isNone && (read 0 none "11 48000 96 0 9 125 3").isNone do
    throw (IO.userError "accepted failed helper, observed exit or replacement")
  -- At 125/3 a cumulative 72 ticks means 3 µs. Reinterpreting the same
  -- counter at 250/3 would invent 3 µs of CPU. Pin both factors exactly.
  for factors in ["250 3", "125 2", "250 6"] do
    if (read 0 none s!"10 48000 72 0 9 {factors}").isSome then
      throw (IO.userError s!"accepted a changed Mach timebase {factors}")
  let sample := fun line => (read 0 none line).bind (interval before)
  unless (sample "10 24001 96 0 9 125 3").isNone do
    throw (IO.userError "accepted stalled microsecond clock")
  -- At 24 ticks per microsecond a drop from 72 to 71 is visible.
  -- A drop from 73 to 72 lies entirely within one rounding bucket.
  for (ticks, expected) in [(71, none), (72, some 0), (96, some 1)] do
    let some point := sample s!"10 48000 {ticks} 0 9 125 3"
      | throw (IO.userError "missing interval")
    unless point.runningUsec == 1000 && point.cpuUsec == expected &&
        point.runnableMilli.isNone && point.memoryBytes == some 9 do
      throw (IO.userError s!"incorrect CPU or gauges at {ticks} ticks")
  let some higher := read 0 none "10 24000 73 0 8 125 3" | throw (IO.userError "missing start")
  let some lower := read 0 none "10 48000 72 0 9 125 3" | throw (IO.userError "missing end")
  unless (interval higher lower).bind (·.cpuUsec) == some 0 do
    throw (IO.userError "sub-microsecond decrease survived conversion")
  let some prior := read 0 none "10 24000 71 0 8 125 3" | throw (IO.userError "missing start")
  unless (interval prior lower).bind (·.cpuUsec) == some 1 do
    throw (IO.userError "missing carry across the microsecond boundary")

open Hydra.Scheduler.PhaseTelemetry

-- Run the actual destination projection. A rejection must name this slot,
-- so a bad citation or an invalid grid cannot masquerade as missing usage.
private def checkSlot (p : RetainedProfile) (metric : Metric) (domain : PhaseProfile.Domain)
    (basis : Option PhaseProfile.MemoryBasis) (expected : Option Nat) : IO Unit := do
  let #[point] := p.points | throw (IO.userError "expected one interval")
  let worker := p.citation.worker
  let series : Series := ⟨worker, metric, 1000, #[some 0], some ⟨domain, basis⟩⟩
  let grid : Grid := ⟨p.citation.recordedAtMs, point.runningUsec, 1, #[series], some .elapsed⟩
  let offer : Offer := ⟨"request", "placement", false, p.citation, none, p.kind⟩
  let input : Profile := ⟨p.citation, none, some p.execution, grid.originMs, p.points,
    p.clock, p.scope, p.kind⟩
  let .ok report := project "fixture" grid #[(offer, .ok input)]
    | throw (IO.userError "invalid fixture grid")
  match expected with
  | some value =>
    unless report.issues.isEmpty && report.offers.map (·.charges) == #[#[value]] do
      throw (IO.userError "missing or incorrect process charge")
  | none =>
    unless report.offers.isEmpty && report.issues.map (·.dimension) == #[some (name worker metric 0)] do
      throw (IO.userError "expected an unavailable destination slot")

private def checkZero : IO Unit := do
  -- Portable control. Identical counter values are a measured zero.
  let profile : RetainedProfile := ⟨⟨"a", "mac", "cpu", 0⟩, ⟨"test", "1", "control"⟩,
    #[⟨100, some 0, none, none⟩], some .elapsed, some ⟨"test", "a", .process, none⟩, .realization⟩
  checkSlot profile .cpuMilli .process none (some 0)
  checkSlot { profile with points := #[⟨100, none, none, none⟩] } .cpuMilli .process none none
  checkSlot profile .cpuMilli .ownedProcesses none none

private def live (helper worker : String) : IO Unit := do
  let child ← IO.Process.spawn { cmd := worker, stdin := .piped, stdout := .piped }
  try
    let some [start, numer, denom] :=
        ((← child.stdout.getLine).trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "no supervised start token and timebase")
    let base : Darwin.Timebase := ⟨numer, denom⟩
    let attach := fun token factors =>
      Darwin.source helper child token factors ⟨"test", "1", "child"⟩ "mac" "cpu"
    let ⟨none, .sourceUnavailable⟩ ← collect (attach (start + 1) base) 1 (pure ())
      | throw (IO.userError "accepted another incarnation")
    let ⟨none, .sourceUnavailable⟩ ← collect (attach start ⟨numer + 1, denom⟩) 1 (pure ())
      | throw (IO.userError "accepted another timebase")
    let source := attach start base
    let ⟨some profile, .sampleLimit⟩ ← collect source 1 (do
      child.stdin.putStr "g"
      child.stdin.flush
      unless (← child.stdout.getLine) == "done\n" do throw (IO.userError "worker incomplete"))
      | throw (IO.userError "missing supervised interval")
    let some scope := profile.scope | throw (IO.userError "missing scope")
    let #[point] := profile.points | throw (IO.userError "expected one interval")
    let some cpu := point.cpuUsec | throw (IO.userError "missing cumulative CPU")
    unless scope == source.scope && scope.domain == .process && scope.memoryBasis == some .physicalFootprint &&
        profile.clock == some .elapsed && profile.kind == .realization &&
        profile.execution == source.execution && profile.citation.build == source.incarnation &&
        cpu ≥ 80000 && cpu ≤ 200000 && point.memoryBytes.any (· > 0) &&
        point.runnableMilli.isNone do throw (IO.userError "invalid process accounting")
    checkSlot profile .cpuMilli .process none (some ((cpu * 1000 + point.runningUsec - 1) / point.runningUsec))
    checkSlot profile .memoryBytes .process (some .physicalFootprint) point.memoryBytes
    checkSlot profile .memoryBytes .process (some .charged) none
    checkSlot profile .runnableMilli .process none none

    -- The worker forks exactly once and blocks the grandchild until "d".
    -- Take membership from that handshake before sampling either endpoint.
    child.stdin.putStr "f"
    child.stdin.flush
    let some [pid, birth] := ((← child.stdout.getLine).trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "missing descendant identity")
    let departed := s!"{source.execution.occurrence}:{pid}:{birth}"
    let roster := #[source.incarnation, departed]
    let readDescendant := do
      let result ← IO.Process.output { cmd := helper, args := #[toString pid] }
      return Darwin.checkedReading departed birth base result.exitCode none result.stdout
    let some marker ← readDescendant | throw (IO.userError "missing live grandchild")
    unless pid > 0 && pid != child.pid.toNat do throw (IO.userError "invalid descendant pid")
    let terminal ← IO.mkRef (none : Option Nat)
    let some recording ← PhaseRecording.collectFrom source .postSpawn marker.clockUsec 1 (do
      child.stdin.putStr "d"
      child.stdin.flush
      terminal.set (← child.stdout.getLine).trimAscii.toString.toNat?)
      | throw (IO.userError "missing parent interval")
    let some reaped ← terminal.get | throw (IO.userError "missing wait4 result")
    let #[parent] := recording.profile.points | throw (IO.userError "missing parent point")
    let some own := parent.cpuUsec | throw (IO.userError "missing parent CPU")
    unless recording.stopped == .sampleLimit && reaped ≥ 80000 && own < reaped &&
        (← readDescendant).isNone do throw (IO.userError "expected separately reaped grandchild")
    checkSlot recording.profile .cpuMilli .process none
      (some ((own * 1000 + parent.runningUsec - 1) / parent.runningUsec))
    checkSlot recording.profile .cpuMilli .ownedProcesses none none
    checkSlot recording.profile .memoryBytes .ownedProcesses (some .physicalFootprint) none
    -- Replay just the observed parent recording against the original roster.
    -- The terminal total supplies neither a live interval nor a memory gauge.
    let replay := Lean.Json.mkObj [
      ("worker", Lean.toJson (child.pid.toNat, start)), ("grandchild", Lean.toJson (pid, birth)),
      ("roster", Lean.toJson roster), ("recording", Lean.toJson recording),
      ("wait4Usec", Lean.toJson reaped)]
    IO.println s!"Darwin departed fixture {replay.compress}"
    child.stdin.putStr "q"
    child.stdin.flush
    unless (← child.wait) == 0 && (← source.read).isNone do
      throw (IO.userError "failed worker or reading after exit")
    IO.println s!"Darwin process profile {(Lean.toJson profile).compress}"
  finally
    if (← child.tryWait).isNone then
      child.kill
      discard child.wait

def main (args : List String) : IO Unit := do
  checkConversion
  checkIntervals
  checkZero
  match args with
  | [] => pure ()
  | [helper, worker] => live helper worker
  | _ => throw (IO.userError "expected helper and worker paths")
