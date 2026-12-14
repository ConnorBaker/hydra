import HydraMetering.PhaseRecording
import HydraEvaluation.PhaseTelemetry
import HydraForecastProfiles.PhaseTelemetry

open Lean Hydra.Usage.PhaseSampler
open Hydra.Usage.PhaseProfile (Scope RetainedProfile)
open Hydra.Scheduler.PhaseTelemetry (Config Grid Offer generate)

private def expect (holds : Bool) (label : String) : IO Unit :=
  unless holds do throw (IO.userError label)

private def checkLegacy : IO Unit := do
  let json ← IO.ofExcept <| Json.parse r#"{
    "citation": {"build":"unit","worker":"worker-a","key":"control","recordedAtMs":1},
    "execution": {"authority":"native","attempt":"1/2","occurrence":"start"},
    "points": [{"runningUsec":10,"cpuUsec":1,"memoryBytes":0}]
  }"#
  let legacy : RetainedProfile ← IO.ofExcept (fromJson? json)
  expect (legacy.kind == .realization && legacy.clock.isNone && legacy.scope.isNone)
    "legacy profiles describe realizations without inventing a measurement basis"
  for invalid in [Json.null, toJson "unknown", Json.mkObj [("evaluation", Json.null)]] do
    let parsed : Except String RetainedProfile := fromJson? (json.setObjVal! "kind" invalid)
    expect (!parsed.isOk) "an invalid work kind must not decode as a realization"

private def checkSourceLoss (source : Source) : IO Unit := do
  let failed : IO (Option Reading) := throw (IO.userError "meter disconnected")
  let wait : IO Unit := throw (IO.userError "caller stopped sampling")
  let replaced : Reading := ⟨source.incarnation ++ "-new", 0, some 0, none, none⟩
  for read in [failed, pure none, pure (some replaced)] do
    let ⟨none, .sourceUnavailable⟩ ← collect { source with read } 3 wait
      | throw (IO.userError "first read loss must stop without waiting or producing a profile")
  -- A missing counter is distinct from a missing reading.
  let clock ← IO.mkRef (0 : Nat)
  let unmeasured := { source with read := do
    return some ⟨source.incarnation, ← clock.get, none, none, none⟩ }
  let ⟨some sample, .sampleLimit⟩ ← collect unmeasured 1 (clock.set 10)
    | throw (IO.userError "missing counters erased an observed interval")
  let #[⟨10, none, none, none⟩] := sample.points
    | throw (IO.userError "missing counters must remain unavailable")
  let index ← IO.mkRef (0 : Nat)
  let interrupted := { source with read := do
    let i ← index.get
    index.set (i + 1)
    if i == 2 then failed
    else return some ⟨source.incarnation, i * 10, some (100 + i), none, some i⟩ }
  let partialResult ← (collect interrupted 5 (pure ())).toBaseIO
  let count ← index.get
  index.set 0
  let caller ← (collect interrupted 5 wait).toBaseIO
  let .error error := caller | throw (IO.userError "sampler swallowed a caller error")
  expect (error.toString == "caller stopped sampling" && (← index.get) == 1)
    "a wait error must propagate before another read"
  let .ok ⟨some profile, .sourceUnavailable⟩ := partialResult
    | throw (IO.userError "a later read failure must preserve the prefix")
  let #[point] := profile.points | throw (IO.userError "expected one complete interval")
  expect (count == 3 && point.runningUsec == 10 && point.cpuUsec == some 1 &&
    point.memoryBytes == some 1 && profile.execution == source.execution && profile.kind == source.kind)
    "only the original measured interval may survive a read error"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an output profile path")
  checkLegacy
  let readings : Array Reading := #[
    ⟨"first", 0, some 250, none, some 17⟩,
    ⟨"first", 10, some 250, none, some 17⟩,
    ⟨"first", 20, none, none, some 0⟩,
    ⟨"replacement", 30, some 260, none, some 900⟩]
  let next ← IO.mkRef (0 : Nat)
  let scope : Scope := ⟨"owned-process-fixture", "scope-a", .ownedProcesses, some .physicalFootprint⟩
  let source : Source := {
    execution := ⟨"worker-authority", "9/0", "owned-process-run"⟩
    incarnation := "first"
    worker := "worker-a"
    workKey := "build-class"
    scope
    clock := .running
    read := do
      let index ← next.get
      next.set (index + 1)
      return readings[index]?
  }
  let captured ← collect source 8 (pure ())
  expect (captured.stopped == .sourceUnavailable) "a replaced incarnation must end the observed prefix"
  let some profile := captured.profile | throw (IO.userError "expected one profile")
  let #[first, second] := profile.points | throw (IO.userError "expected only original incarnation's intervals")
  expect (profile.kind == .realization && profile.citation.build == "first" && profile.execution == source.execution &&
    profile.scope == some scope && profile.clock == some .running)
    "portable collection must retain the provider's identity, scope and clock"
  expect (first.cpuUsec == some 0 && first.memoryBytes == some 17 && first.runnableMilli.isNone &&
    second.cpuUsec.isNone && second.memoryBytes == some 0 && second.runnableMilli.isNone)
    "portable observations must retain zero, unknown and sampled readings distinctly"
  IO.FS.writeFile path (toJson #[profile]).compress
  let offer : Offer := ⟨"9/0", "worker-a", false, profile.citation, none, .realization⟩
  let grid : Grid := ⟨profile.citation.recordedAtMs, 10, 1,
    #[⟨"worker-a", .cpuMilli, 1000, #[some 0], some ⟨.ownedProcesses, none⟩⟩], some .running⟩
  let config : Config := ⟨none, none, some path, "fixture", grid, #[offer], none, none⟩
  let accepted ← generate none config
  expect ((accepted.offers[0]?.map (·.charges)) == some #[0] &&
    (accepted.observed[0]?.bind (·.scope)) == some scope)
    "portable CPU telemetry should be projected with its attributed scope"
  let footprint := { grid with series :=
    #[⟨"worker-a", .memoryBytes, 1000, #[some 0], some ⟨.ownedProcesses, some .physicalFootprint⟩⟩] }
  let forecast ← generate none { config with grid := footprint }
  expect (forecast.issues.isEmpty && (forecast.offers[0]?.map (·.charges)) == some #[17])
    "a declared footprint grid should accept footprint readings"
  let differentMemory := { grid with series :=
    #[⟨"worker-a", .memoryBytes, 1000, #[some 0], some ⟨.ownedProcesses, some .charged⟩⟩] }
  let rejected ← generate none { config with grid := differentMemory }
  expect (rejected.offers.isEmpty &&
    (rejected.issues[0]?.map (·.reason)) == some "profile memory basis is incompatible with the grid")
    "equal byte units do not make footprint bytes compatible with charged memory"
  let differentDomain := { grid with series :=
    #[⟨"worker-a", .cpuMilli, 1000, #[some 0], some ⟨.process, none⟩⟩] }
  let rejected ← generate none { config with grid := differentDomain }
  expect (rejected.offers.isEmpty &&
    (rejected.issues[0]?.map (·.reason)) == some "profile measurement domain is incompatible with the grid")
    "whole owned-process measurements must not supply an individual-process series"
  next.set 0
  let otherScope : Scope := { scope with provider := "another-provider", identity := "other-scope" }
  let captured ← collect { source with scope := otherScope } 8 (pure ())
  let some other := captured.profile | throw (IO.userError "expected alternate-provider profile")
  let elapsed := { other with clock := some .elapsed, citation :=
    { other.citation with build := "elapsed-history", recordedAtMs := profile.citation.recordedAtMs } }
  IO.FS.writeFile path (toJson #[other, elapsed]).compress
  let runningOffer := { offer with profile := other.citation }
  let elapsedOffer := { offer with request := "10/0", profile := elapsed.citation }
  let sharedGrid := { footprint with originMs := other.citation.recordedAtMs }
  let forecast ← generate none { config with
    grid := sharedGrid
    offers := #[runningOffer, elapsedOffer] }
  expect (forecast.offers.size == 1 && (forecast.offers[0]?.map (·.charges)) == some #[17] &&
    (forecast.observed[0]?.bind (·.scope)) == some otherScope)
    "a distinct provider with the same measurement basis should yield the same vector"
  expect (forecast.issues.size == 1 &&
    (forecast.issues[0]?.map (·.reason)) == some "profile clock is incompatible with the grid")
    "a second offer on the same grid must retain its own clock basis"
  next.set 0
  let evaluation := Hydra.Evaluator.PhaseTelemetry.source
    ⟨"journal", ⟨42, 7⟩, "physical-start"⟩ "first" "worker-a" "eval-class" scope .running source.read
  checkSourceLoss evaluation
  let missing ← collect { evaluation with scope := { scope with identity := " " } } 8 (pure ())
  expect (missing.profile.isNone && missing.stopped == .sourceUnavailable && (← next.get) == 0)
    "an unidentified scope cannot supply attributed readings"
  let singleton ← collect evaluation 1 (next.set readings.size)
  expect (singleton.profile.isNone) "one reading alone cannot provide an interval"
  next.set 0
  let captured ← collect evaluation 8 (pure ())
  let some measured := captured.profile | throw (IO.userError "expected an evaluation profile")
  expect (measured.kind == .evaluation && measured.execution == ⟨"journal", "42/7", "physical-start"⟩ &&
    measured.citation.build == "first" && measured.scope == some scope && measured.points.size == 2)
    "an evaluation prefix must retain its journal attempt, execution, incarnation and meter"
  IO.FS.writeFile path (toJson #[measured]).compress
  let forecast ← generate none { config with
    grid := { footprint with originMs := measured.citation.recordedAtMs }
    offers := #[{ offer with profile := measured.citation, kind := .evaluation }] }
  expect (forecast.issues.isEmpty && (forecast.offers[0]?.map (·.charges)) == some #[17] &&
    (forecast.observed[0]?.bind (·.execution)) == some measured.execution &&
    (forecast.observed[0]?.map (·.kind)) == some .evaluation)
    "the native forecast must retain evaluation provenance through JSON"
  -- The same readings are usable for elapsed recordings only when they
  -- start at or after the chosen event on that clock.
  let capture := Hydra.Usage.PhaseRecording.collectFrom
  next.set 0
  expect ((← capture evaluation .postSpawn 0 8 (pure ())).isNone && (← next.get) == 0)
    "the elapsed sampler consumed a running clock"
  let elapsed := { evaluation with clock := .elapsed }
  expect ((← capture elapsed .postSpawn 1 8 (pure ())).isNone && (← next.get) == 1)
    "a pre-event reading was clamped to zero lag"
  next.set 0
  let shifted := { elapsed with read := do
    return (← elapsed.read).map fun row => { row with clockUsec := row.clockUsec + 27 } }
  let some observed ← capture shifted .postSpawn 20 8 (pure ())
    | throw (IO.userError "missing elapsed observation")
  expect (observed.offsetUsec == 7 && observed.reference == .postSpawn &&
    observed.stopped == .sourceUnavailable && observed.profile.kind == .evaluation &&
    observed.profile.points.map (·.cpuUsec) == #[some 0, none])
    "elapsed capture changed the event, lost the prefix or invented CPU"
