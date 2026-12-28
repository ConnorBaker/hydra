import HydraPlanning.HeldLoad
import HydraPlanning.PhaseTelemetry.Advice
import HydraTestSupport.Assertions

open Hydra.Scheduler Hydra.Scheduler.HeldLoad
open Hydra.Usage.PhaseRecording
open Hydra.TestSupport (expect)

private def meter (worker : String) : Meter :=
  ⟨worker, ⟨"group-meter", "pool-" ++ worker, .resourceGroup, some .charged⟩,
    "instance-" ++ worker, "boot-" ++ worker⟩

private def epoch (worker : String) := if worker == "A" then 0 else 1000000000

private def sample (worker : String) (delta : Nat) : Sample :=
  let m := meter worker
  ⟨m, ⟨m.incarnation, epoch worker + 1000, some 7, none, some 2⟩,
    ⟨m.incarnation, epoch worker + 1300, some (7 + delta), none, some 5⟩⟩

private def recording (worker : String) : Recording :=
  ⟨⟨⟨"run-" ++ worker, worker, "jobs", 9⟩, ⟨"producer", "past", worker⟩,
    #[⟨1000, some 667, none, none⟩, ⟨1000, some 667, none, none⟩], some .elapsed,
    some ⟨"group-meter", "job-" ++ worker, .resourceGroup, some .charged⟩, .evaluation⟩,
    .launch, 0, .sampleLimit⟩

private def config : Config :=
  let offer (worker : String) : RecordingForecast.Offer :=
    let profile := (recording worker).profile
    ⟨"job", worker, 0, ⟨worker, "jobs", .evaluation, profile.citation, profile.execution, .launch, 1⟩⟩
  let workers := #["A", "B"]
  let bindings := workers.map fun w => (⟨meter w, epoch w + 1400, 400, 2100⟩ : Binding)
  let budgets := workers.map fun w => (⟨w, .cpuMilli, 1000, ⟨.resourceGroup, none⟩⟩ : Budget)
  ⟨"history", ⟨"cut", 10, 11, 12, bindings⟩, 1000, 2, budgets, workers.map offer⟩

private def a : Snapshot.Alternative := ⟨"A", "A", #[1, 0]⟩
private def b : Snapshot.Alternative := ⟨"B", "B", #[0, 1]⟩
private def hard : Snapshot := ⟨"cut", #[⟨"A slots", 1, 0⟩, ⟨"B slots", 1, 0⟩],
  #[⟨"job", .evaluation, #[a, b]⟩]⟩

def main : IO Unit := do
  let busy := sample "A" 100
  let idle := sample "B" 0
  let samples := #[idle, busy]
  let held (c : Config) (xs : Array Sample) := (grid c xs).series.map (·.held)
  -- In each worker's own epoch, 1400 + 1000 (cut to origin) + 1000
  -- (one slot) = 1300 + 2100. The second slot exceeds persistence.
  -- Charging 100 CPU microseconds in 300 rounds up to 334 milli.
  expect (held config samples == #[#[some 334, none], #[some 0, none]])
    "lost the endpoint, rounded down CPU or lost a measured zero"
  let update (f : Binding → Binding) :=
    { config with plan := { config.plan with bindings := config.plan.bindings.modify 0 f } }
  let unavailable := #[#[none, none], #[some 0, none]]
  for c in [update fun d => { d with persistUsec := 2099 },
      update fun d => { d with maxAgeUsec := 399 }] do
    expect (held c samples == unavailable) "accepted a partial slot or stale observation"
  let m := busy.meter
  -- A conflicting scope or incarnation matters even on an unbudgeted worker.
  for other in [{ m with worker := "C", incarnation := "new" },
      { m with worker := "C", scope.identity := "new" }, m] do
    let add (x : Meter) := { config with plan.bindings := config.plan.bindings.push ⟨x, 1400, 400, 2100⟩ }
    expect (held (add other) samples == unavailable) "duplicate or aliased population became known"
    if other.worker == "C" then
      expect (held (add { other with clockId := "new" }) samples == held config samples) "cross-clock alias"
  for wrong in [{ m with clockId := "other" }, { m with scope := { m.scope with identity := "other" } },
      { m with scope := { m.scope with provider := "other" } }] do
    expect (held config #[{ busy with meter := wrong }, idle] == unavailable)
      "accepted a reading from a different meter"
  expect (held config #[idle] == unavailable && held config #[busy, idle, busy] == unavailable)
    "missing or ambiguous load became known"
  for last in [{ busy.last with cpuUsec := none }, { busy.last with cpuUsec := some 6 },
      { busy.last with incarnation := "restarted" }, { busy.last with clockUsec := 1401 }] do
    expect (held config #[{ busy with last }, idle] == unavailable) "invalid counter pair supplied load"
  expect (held config #[{ busy with first := busy.last }, idle] == unavailable)
    "an empty interval supplied a CPU average"
  let memory (basis : Hydra.Usage.PhaseProfile.MemoryBasis) : Budget :=
    ⟨"A", .memoryBytes, 10, ⟨.resourceGroup, some basis⟩⟩
  let gauge := fun basis => held { config with budgets := #[memory basis] } samples
  expect (gauge .charged == #[#[some 5, none]] && gauge .physicalFootprint == #[#[none, none]])
    "the endpoint gauge or its memory basis changed"
  let replay (xs : Array Sample) (c : Config := config) : IO PhaseTelemetry.Report := do
    let result ← IO.ofExcept (project c xs #[recording "A", recording "B"] 10)
    return result.report
  let choose (report : PhaseTelemetry.Report) (snapshot : Snapshot := hard) :=
    PhaseAdvice.plan snapshot (report.forecast snapshot.id (some 11))
  let expected (offer : Snapshot.Alternative) : Snapshot.Plan := ⟨hard.id, #[⟨"job", .evaluation, offer⟩]⟩
  let baseline ← replay #[sample "A" 0, idle]
  let loaded ← replay samples
  let missing ← replay #[busy]
  expect (hard.plan == .ok (expected a) && choose baseline == hard.plan &&
    loaded.resources.map (·.held) == #[334, 0] &&
    loaded.offers.map (·.charges) == #[#[667, 0], #[0, 667]] && choose loaded == .ok (expected b))
    "competing load should move only the placement with original hard charges"
  expect (missing.resources.isEmpty && missing.offers.isEmpty && !missing.issues.isEmpty &&
    choose missing == hard.plan) "missing B load was treated as spare capacity"
  -- Replacing B's measured zero by a gap or reset removes the CPU
  -- comparison. A changed incarnation invalidates the gauge as well.
  let bytes := { memory .charged with worker := "B" }
  let gauges := { config with budgets := #[bytes] }
  for last in [{ idle.last with cpuUsec := none }, { idle.last with cpuUsec := some 6 },
      { idle.last with incarnation := "replacement" }] do
    let xs := #[busy, { idle with last }]
    let refused ← replay xs
    expect (refused.resources.isEmpty && choose refused == hard.plan)
      "lost or replaced B counter was treated as measured zero"
    let memoryValue := if last.incarnation == idle.meter.incarnation then some 5 else none
    expect (held gauges xs == #[#[memoryValue, none]])
      "gauge failed to distinguish counter loss from meter replacement"
  let short ← replay samples (update fun d => { d with persistUsec := 2099 })
  expect (short.resources.isEmpty && choose short == hard.plan)
    "one microsecond of unsupported load changed placement"
  let blocked := { hard with resources := hard.resources.modify 1 fun r => { r with held := 1 } }
  expect (blocked.plan == .ok (expected a) && choose loaded blocked == blocked.plan)
    "phase advice bypassed B's occupied hard slot"
  expect (PhaseAdvice.plan hard (loaded.forecast hard.id (some 12)) == hard.plan)
    "expired baseline changed the reference placement"
