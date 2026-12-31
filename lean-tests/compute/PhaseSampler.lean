import HydraMeteringLaws.UsageEndpoints
import HydraMeteringLaws.PhaseCharges
import HydraMetering.PhaseRecording
import HydraMeteringLaws.PhaseAccounting
import HydraEvaluation.PhaseTelemetry
import HydraPlanningFiles.PhaseTelemetry
import HydraTestSupport.Assertions

open Lean Hydra.Usage.PhaseSampler
open Hydra.Usage.PhaseProfile (Scope RetainedProfile)
open Hydra.Scheduler.PhaseTelemetry (Config Grid Offer generate)
open Hydra.TestSupport (expect)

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

private def checkPeriods (source : Source) : IO Unit := do
  let row := fun t cpu => (⟨source.incarnation, t, some cpu, none, some 9⟩ : Reading)
  let charge := fun (p : RetainedProfile) =>
    p.cpuFor source.scope source.clock source.execution source.kind source.worker source.workKey
  -- Replay the last sample to stop the first call. Reopen at the same time
  -- with either that exact reading or a different cumulative counter.
  for (counter, sum) in [(10, 20), (12, 18), (0, 30)] do
    let boundary := row 10 10
    let endPoint := row 20 20
    let rows := #[row 0 0, boundary, boundary, row 10 counter, endPoint,
      { endPoint with incarnation := "other" }, endPoint, { row 25 0 with cpuUsec := none },
      row 30 40, row 35 30, row 40 30]
    let next ← IO.mkRef 0
    let waits ← IO.mkRef 0
    let delay := waits.modify (· + 1)
    let src := { source with read := do
      let i ← next.get
      next.set (i + 1)
      return rows[i]? }
    let ⟨some left, .clockStalled⟩ ← collect src 4 delay
      | throw (IO.userError "a repeated reading must stop this collection")
    expect ((← next.get) == 3 && (← waits.get) == 2 && left.points.size == 1 &&
      charge left == some 10) "the replay changed the measured prefix"
    let ⟨some right, .sourceUnavailable⟩ ← collect src 4 delay
      | throw (IO.userError "replacement takes precedence over a stalled clock")
    expect ((← next.get) == 6 && (← waits.get) == 4 && right.points.size == 1 &&
      (charge right).map (10 + ·) == some sum) "unexpected charge across two sampling periods"
    -- Increasing endpoints alone cannot repair an interior gap or reset.
    let ⟨some partialProfile, .sampleLimit⟩ ← collect src 4 delay
      | throw (IO.userError "missing counters must preserve elapsed intervals")
    expect ((← next.get) == 11 && (← waits.get) == 8 &&
      partialProfile.points.map (·.cpuUsec) == #[none, none, none, some 0] &&
      charge partialProfile == none) "a missing charge was lost or confused with zero"

open Hydra.Usage.PhaseRecording
open Hydra.UsageWindow in
private def checkCommitted (source : Source) (a b : Recording)
    (left right : CpuHistory.Span) : IO Unit := do
  -- Two segments charged at the same time. The first revision understates
  -- the first interval by one unit. The next revision also swaps owners.
  let first := a.offsetUsec
  let second := b.offsetUsec
  let history : CpuHistory Nat Bool := {
    stamp := fun _ => 7
    source := fun _ => source
    profile := fun rev k =>
      if k == second then some b.profile
      else if k != first then none
      else if rev == 1 then some { a.profile with points := #[⟨10, some 10, none, none⟩] }
      else some a.profile
    owner := fun rev k => if rev == 1 then k == second else k == first }
  let start : CpuCut Nat := ⟨1, ⟨7, ∅⟩⟩
  let prior : CpuCut Nat := ⟨1, ⟨7, {first, second}⟩⟩
  let correction : CpuCut Nat := ⟨2, ⟨6, {first}⟩⟩
  let expire : CpuCut Nat := ⟨1, ⟨8, ∅⟩⟩
  let bills := fun (h : CpuHistory Nat Bool) c ds =>
    (h.run c ds).map fun (_, f) => (f false, f true)
  let some (cut, _) := history.run start [prior, correction]
    | throw (IO.userError "missing corrected prefix")
  expect (bills history start [prior] == some (10, 9) &&
    bills history start [prior, correction, prior] == some (9, 11) &&
    bills history cut [prior] == some (9, 11) &&
    bills history cut [expire, prior] == some (0, 0))
    "restart or stale replay changed corrected bills"
  let missing := { history with profile := fun v k =>
    if v == 2 && k == second then none else history.profile v k }
  expect ((bills missing prior [correction, expire]).isNone &&
    bills missing prior [expire, correction] == some (0, 0))
    "a missing live correction must block only while the segment is live"
  let duplicate := { history with profile := fun _ _ => some a.profile }
  expect (bills duplicate start [prior] == some (11, 11))
    "distinct keys cannot detect physical overlap"
  let whole : CpuHistory.Span := ⟨left.first, right.last⟩
  let spans := fun k => if k == first then left else right
  let audit := fun (h : CpuHistory Nat Bool) c ds window parts =>
    (h.audit c ds source window parts).map fun (_, f) => (f false, f true)
  expect (audit history start [prior, correction, prior] whole spans == some (9, 11) &&
    audit history cut [] whole spans == some (9, 11) &&
    (audit history prior [] whole spans).isNone &&
    (audit history cut [expire] whole spans).isNone)
    "coverage must follow the corrected live segments across replay and recovery"
  let bill : CpuHistory.Statement Nat Bool Nat := {
    revision := 2, cutoff := 7, keys := {first, second}, source, epoch := 13,
    bounds := whole, stamp := fun _ => 7, owner := fun k => k == first, spans }
  let evidence := fun (rev : Nat) (_ : Option Nat) => if rev == 2 then some 13 else none
  let authorized := fun (h : CpuHistory Nat Bool) c ds window parts epochs =>
    (h.auditStatement bill c ds source window parts epochs).map fun (_, f) => (f false, f true)
  expect (authorized history start [prior, correction, prior] whole spans evidence == some (9, 11) &&
    authorized history cut [] whole spans evidence == some (9, 11))
    "the protected statement must survive stale replay and restart"
  let original : CpuHistory.Replay Nat Bool Nat :=
    ⟨history, bill, start, [prior, correction, prior], source, whole, spans, evidence⟩
  let retry := { source with execution.occurrence := "retry" }
  let again := { original with
    source := retry
    statement.source := retry
    history.source := fun _ => retry
    history.profile := fun v k => (history.profile v k).map fun p =>
      { p with execution := retry.execution } }
  let bundle : CpuHistory.Settlement Bool Nat Bool Nat := {
    ids := {false, true}, epochs := {13}, window := fun _ => whole
    row := fun i => if i then again else original
    separate := fun _ _ => none }
  let pay := fun (batch : CpuHistory.Settlement Bool Nat Bool Nat) =>
    batch.combine.map fun f => (f false, f true)
  let due := fun (r : CpuHistory.Replay Nat Bool Nat) =>
    r.run.map fun (_, f) => f false + f true
  expect (due original == some 20 && due again == some 20 && (pay bundle).isNone)
    "another execution charged the same physical interval twice"
  let independent := { again with
    statement.epoch := 14, epoch := fun _ _ => some 14 }
  let pair := { bundle with
    epochs := {13, 14},
    row := fun i => if i then independent else original }
  expect ((pay pair).isNone && (pay { pair with separate := fun _ _ => some false }).isNone &&
    pay { pair with separate := fun _ _ => some true } == some (18, 22))
    "equal counters require independent evidence for disjoint measured populations"
  let single := fun key window => { original with
    start := ⟨2, ⟨7, {key}⟩⟩, steps := [], bounds := window
    statement.keys := {key}, statement.bounds := window }
  let split := { bundle with row := fun i => if i then single second right else single first left }
  expect (pay split == some (9, 11) && pay { bundle with ids := {false} } == pay split &&
    (pay { split with ids := {true} }).isNone)
    "only a complete subdivision may reproduce the original bill"
  let late := { right with
    first.clockUsec := right.first.clockUsec + 7,
    last.clockUsec := right.last.clockUsec + 7 }
  let extended : CpuHistory.Span := ⟨left.first, late.last⟩
  let sparse := { original with
    bounds := extended, statement.bounds := extended
    spans := fun k => if k == first then left else late
    statement.spans := fun k => if k == first then left else late }
  expect (due sparse == some 20 &&
    (pay { bundle with ids := {false}, window := fun _ => extended, row := fun _ => sparse }).isNone &&
    (pay { split with
      window := fun _ => extended
      row := fun i => if i then single second late else single first left }).isNone)
    "elapsed gaps within or between statements passed the combined audit"
  let swapped := { history with owner := fun _ k => k == second }
  expect (audit swapped cut [] whole spans == some (11, 9) &&
    (authorized swapped cut [] whole spans evidence).isNone)
    "coverage alone cannot authorize an owner swap"
  let advance := fun (s : CpuHistory.Span) =>
    { s with first.cpuUsec := some (s.lo + 1), last.cpuUsec := some (s.hi + 1) }
  expect (audit history cut [] (advance whole) (advance ∘ spans) == some (9, 11) &&
    (authorized history cut [] (advance whole) (advance ∘ spans) evidence).isNone)
    "translating all counters preserved the bills but changed the protected readings"
  for changed in [none, some 14] do
    expect ((authorized history cut [] whole spans
      (fun rev k => if k == some second then changed else evidence rev k)).isNone)
      "missing or replaced epoch evidence passed the statement check"
  -- The same 11 + 9 bill now counts ordinal 110 twice and omits 119.
  let shifted := { right with first.cpuUsec := some 110, last.cpuUsec := some 119 }
  expect ((audit history cut [] whole (fun k => if k == first then left else shifted)).isNone &&
    (audit duplicate prior [] { whole with last.cpuUsec := some 122 } (fun _ => left)).isNone)
    "matching the outer increase alone admitted duplicate CPU"
  let other := { source.scope with identity := source.scope.identity ++ "-other" }
  let mixed := { history with
    source := fun k => if k == second then { source with scope := other } else source
    profile := fun v k =>
      if k == second then some { b.profile with scope := some other } else history.profile v k }
  expect (bills mixed cut [] == some (9, 11) && (audit mixed cut [] whole spans).isNone)
    "individually valid profiles from different meter scopes passed one audit"
  for bad in [{ whole with last.cpuUsec := none }, { whole with last.cpuUsec := some 99 },
      { whole with last.incarnation := "other" }, { whole with last.cpuUsec := some 121 }] do
    expect ((audit history cut [] bad spans).isNone) "invalid or incomplete outer counter"
  let idle := { whole with last.cpuUsec := whole.first.cpuUsec }
  let idleBill := { bill with cutoff := 8, keys := ∅, bounds := idle }
  let accepted := fun outer =>
    (history.auditStatement idleBill cut [expire] source idle spans
      (fun _ k => if k.isNone then outer else none)).isSome
  expect (accepted (some 13) && !accepted none && !accepted (some 14))
    "an empty window still needs the protected outer epoch"
  expect (audit history cut [expire] idle spans == some (0, 0) &&
    (audit history cut [expire] { idle with last.cpuUsec := none } spans).isNone &&
    (audit history cut [expire] { idle with last.cpuUsec := some 99 } spans).isNone)
    "an absent or reset counter cannot certify idle time"
  for bad in [{ a.profile with citation.build := "other" },
      { a.profile with points := #[⟨0, some 10, none, none⟩] },
      { a.profile with points := #[⟨10, none, none, none⟩] }] do
    expect ((bills { history with profile := fun _ _ => some bad } start [prior]).isNone)
      "incompatible or missing segment entered the bill"


private def checkResume (source : Source) : IO Unit := do
  let row := fun t n => (⟨source.incarnation, t, some n, none, none⟩ : Reading)
  let initial := row 100 100
  let joint := row 110 111
  let final := row 120 120
  let rows := #[initial, joint, joint, final]
  let i ← IO.mkRef 0
  let src := { source with clock := .elapsed, read := do
    let n ← i.get
    i.set (n + 1)
    return rows[n]? }
  let some a ← collectFrom src .postSpawn 95 1 (pure ())
    | throw (IO.userError "missing initial recording")
  let some b ← collectFrom src .postSpawn 95 1 (pure ())
    | throw (IO.userError "missing resumed recording")
  checkCommitted src a b ⟨initial, joint⟩ ⟨joint, final⟩
  let owners : Finset Nat := {7, 9}
  let prior : Allocation Nat := ⟨a, fun o => if o == 7 then 4 else 7⟩
  let next : Allocation Nat := ⟨b, fun o => if o == 7 then 7 else 2⟩
  let resume := Allocation.resume src .postSpawn owners
  let some (cursor, batch) := resume prior next | throw (IO.userError "adjacent recordings")
  let charge := Allocation.charges prior next
  let cache := Hydra.UsageWindow.ingest id charge prior.initial batch
  -- Lose the response. Retry the retained message, without another sample.
  let decoded : Recording ← IO.ofExcept (Json.parse (toJson b).compress >>= fromJson?)
  let some (_, again) := resume cursor { next with recording := decoded }
    | throw (IO.userError "rejected the replay")
  let recovered := Hydra.UsageWindow.ingest id charge cache again
  expect ((← i.get) == 4 && a.offsetUsec == 5 && b.offsetUsec == 15 &&
    cache.totals 7 == 11 && cache.totals 9 == 9 && recovered.totals 7 == 11 &&
    recovered.totals 9 == 9 && recovered.active.keys.card == 2)
    "the replay changed an owner total or the retained window"
  let shifted := { next with share := fun o => if o == 7 then 5 else 4 }
  expect ((resume cursor shifted).isNone && (resume prior shifted).isSome)
    "only the serialized cursor detects the changed split"
  expect ((resume prior { next with share := fun _ => 5 }).isNone)
    "shares exceeded measured CPU"
  for changed in [{ b with offsetUsec := 14 }, { b with offsetUsec := 16 },
      { b with reference := .launch },
      { b with profile.citation.build := "new" },
      { b with profile.scope := some { src.scope with identity := "other" } },
      { b with profile.execution.occurrence := "retry" },
      { b with profile.points := #[⟨10, none, none, none⟩] }] do
    expect (resume prior { next with recording := changed }).isNone
      "accepted an incompatible, unmeasured or nonconsecutive segment"
  -- The retained increment cannot distinguish a restarted counter.
  expect (decide (interval (row 110 0) (row 120 9) = interval (row 110 111) (row 120 120)))
    "the counter-reset control changed the observed delta"
  -- A replacement collector preserves the labels, event and offset.
  -- Both histories deliver the same third increment and owner shares.
  for (start, stop, outer) in [(120, 135, 35), (107, 122, 22)] do
    let final := row 130 stop
    let readings := #[row 120 start, final]
    let index ← IO.mkRef 0
    let replacement := { src with read := do
      let n ← index.get
      index.set (n + 1)
      return readings[n]? }
    let some c ← collectFrom replacement .postSpawn 95 1 (pure ())
      | throw (IO.userError "missing replacement recording")
    let third : Allocation Nat := ⟨c, fun o => if o == 7 then 6 else 9⟩
    let accept := Allocation.resume replacement .postSpawn owners
    let some (last, delivered) := accept cursor third
      | throw (IO.userError "lost a contiguous increment")
    let some (_, repeated) := accept last third
      | throw (IO.userError "lost the final replay")
    let bill := fun o k => if k == c.offsetUsec then third.share o else charge o k
    let post := Hydra.UsageWindow.ingest id bill recovered delivered
    let retried := Hydra.UsageWindow.ingest id bill post repeated
    let some whole := interval initial final
      | throw (IO.userError "missing outer interval")
    expect (c.offsetUsec == 25 && retried.active.keys.card == 3 &&
      retried.totals 7 == 17 && retried.totals 9 == 18 && whole.cpuUsec == some outer &&
      ((retried.totals 7 + retried.totals 9 == outer) == (start == 120)))
      "counter reset at the join or repeated delivery changed the expected bill"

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
  checkPeriods evaluation
  checkResume evaluation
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
  -- Compare a clock reversal just before the event with one exactly at it.
  for (terminal, reason) in [(9, Stop.sourceUnavailable), (10, .clockStalled)] do
    let stamps := #[13, 23, terminal, 40]
    let calls ← IO.mkRef ""
    next.set 0
    let reader := { elapsed with read := do
      calls.modify (· ++ "r")
      let i ← next.modifyGet fun i => (i, i + 1)
      return stamps[i]?.map (⟨elapsed.incarnation, ·, some 0, none, none⟩) }
    let some segment ← capture reader .postSpawn 10 3 (calls.modify (· ++ "w"))
      | throw (IO.userError "clock reversal erased the complete interval")
    expect (segment.stopped == reason && segment.offsetUsec == 3 && (← calls.get) == "rwrwr" &&
      segment.profile.points.map (·.runningUsec) == #[10]) "wrong event cutoff, offset or polling order"
