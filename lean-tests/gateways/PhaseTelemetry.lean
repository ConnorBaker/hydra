import Batteries.Data.Except
import HydraCompletionSql.Codec
import HydraPlanningFiles.PhaseTelemetry
import HydraPlanning.PhaseTelemetry.Advice
import HydraQueueSQLite.DurableQueue
import HydraCompletionSqlLaws.Codec

open Hydra.Scheduler Hydra.Scheduler.PhaseTelemetry Lean

private def expect (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def populate (sqlite database : System.FilePath) : IO Unit := do
  discard <| Hydra.Completion.Sql.run sqlite #[database.toString, "
    CREATE TABLE result (id INTEGER PRIMARY KEY, at_ms INTEGER NOT NULL,
      build TEXT, worker TEXT, key TEXT, exit_code INTEGER NOT NULL);
    CREATE TABLE profile (at_ms INTEGER NOT NULL, id TEXT NOT NULL, running_usec TEXT NOT NULL,
      cpu_usec TEXT NOT NULL, runnable TEXT NOT NULL, memory TEXT NOT NULL);
    INSERT INTO result VALUES
      (1, 5, 'first-a', 'worker-a', 'first', 0),
      (2, 6, 'second-a', 'worker-a', 'second', 0),
      (3, 7, 'second-b', 'worker-b', 'second', 0),
      (4, 8, 'missing-memory', 'worker-b', 'second', 0);
    INSERT INTO profile VALUES
      (5, 'first-a', '[100,100,100,100]', '[100,100,100,700]',
        '[1000,1000,1000,6400]', '[1,1,1,7]'),
      (6, 'second-a', '[100,100,100,100]', '[100,100,100,700]',
        '[1000,1000,1000,6400]', '[1,1,1,7]'),
      (7, 'second-b', '[100,100,100,100]', '[100,100,100,700]',
        '[1000,1000,1000,6400]', '[1,1,1,7]'),
      (8, 'missing-memory', '[100,100,100,100]', '[100,100,100,700]',
        '[1000,1000,1000,6400]', '[1,1,1,0]');"]

private def grid : Grid := ⟨10, 100, 4, #[
  ⟨"worker-a", .cpuMilli, 8000, #[some 0, some 0, some 0, some 0], some ⟨.resourceGroup, none⟩⟩,
  ⟨"worker-a", .memoryBytes, 8, #[some 0, some 0, some 0, some 0], some ⟨.resourceGroup, some .charged⟩⟩,
  ⟨"worker-b", .cpuMilli, 8000, #[some 7000, some 1000, some 1000, some 1000], some ⟨.resourceGroup, none⟩⟩,
  ⟨"worker-b", .memoryBytes, 8, #[some 7, some 1, some 1, some 1], some ⟨.resourceGroup, some .charged⟩⟩],
  some .running⟩

private def offers : Array Offer := #[
  ⟨"first/0", "a", false, ⟨"first-a", "worker-a", "first", 5⟩, some ⟨.resourceGroup, some .charged⟩, .realization⟩,
  ⟨"second/0", "a", false, ⟨"second-a", "worker-a", "second", 6⟩, some ⟨.resourceGroup, some .charged⟩, .realization⟩,
  ⟨"second/0", "b", false, ⟨"second-b", "worker-b", "second", 7⟩, some ⟨.resourceGroup, some .charged⟩, .realization⟩]

private def onA : Snapshot.Alternative := ⟨"a", "worker-a", #[1, 0]⟩
private def onB : Snapshot.Alternative := ⟨"b", "worker-b", #[0, 1]⟩

private def hard : Snapshot :=
  ⟨"frozen-plan", #[⟨"a slots", 2, 0⟩, ⟨"b slots", 2, 1⟩],
    #[⟨"first/0", .realization, #[onA]⟩, ⟨"second/0", .realization, #[onA, onB]⟩]⟩

private def moved (snapshot : Snapshot) (planned : Except String Snapshot.Plan) : Bool :=
  planned == .ok ⟨snapshot.id,
    #[⟨"first/0", .realization, onA⟩, ⟨"second/0", .realization, onB⟩]⟩

private def checkNativeKinds (file : System.FilePath) (config : Config) (chosen : Offer)
    (source : RetainedProfile) : IO Unit := do
  let fields ← IO.ofExcept (toJson chosen).getObj?
  let legacy : Offer ← IO.ofExcept (fromJson? (Json.obj ((fields.erase "kind").erase "archiveMeasurement")))
  expect (legacy.kind == .realization && legacy.archiveMeasurement.isNone)
    "an untagged offer must retain the legacy realization meaning"
  let fields ← IO.ofExcept (toJson source).getObj?
  let old := Json.obj (fields.erase "kind")
  let evalOffer : Offer ← IO.ofExcept (fromJson? ((toJson chosen).setObjVal! "kind" (.str "evaluation")))
  for invalid in [Json.null, .str "other", Json.mkObj [("evaluation", .null)]] do
    expect (!(fromJson? (α := Offer) ((toJson chosen).setObjVal! "kind" invalid)).isOk &&
      !(fromJson? (α := RetainedProfile) (old.setObjVal! "kind" invalid)).isOk)
      "an invalid explicit work kind cannot fall back to realization"
  let evaluation := { source with
    kind := .evaluation
    execution := ⟨"evaluator", "evaluation/0", "capture"⟩
    points := #[⟨50, none, none, some 3⟩, ⟨50, none, none, some 0⟩] }
  let native (rows : Array Json) (offers : Array Offer) := do
    IO.FS.writeFile file (toJson rows).compress
    generate none { config with offers }
  for (row, offer) in [(old, evalOffer), (toJson evaluation, legacy)] do
    let mismatch ← native #[row] #[offer]
    expect (mismatch.offers.isEmpty && mismatch.observed.isEmpty &&
      (mismatch.issues[0]?.map (·.reason)) == some "profile work kind differs from the offer")
      "native telemetry must match the requested work kind in both directions"
  let both ← native #[old, toJson evaluation] #[legacy, { evalOffer with request := "evaluation/0" }]
  expect (both.issues.isEmpty && both.offers.map (·.charges) == #[#[0, 7], #[3, 0]] &&
    both.observed.map (·.execution) == #[some source.execution, some evaluation.execution] &&
    both.observed.map (·.kind) == #[.realization, .evaluation])
    "identical citations across kinds must preserve independent observations and charges"
  let repeated ← native #[old, toJson evaluation, toJson evaluation] #[evalOffer]
  expect (repeated.offers.isEmpty &&
    (repeated.issues[0]?.map (·.reason)) == some "expected one exact native profile")
    "a matching work kind must not resolve duplicate native observations"
  let unbound := { evaluation with execution := { evaluation.execution with occurrence := " " } }
  let rejected ← native #[toJson unbound] #[evalOffer]
  expect (rejected.offers.isEmpty &&
    (rejected.issues[0]?.map (·.reason)) == some "native profile lacks an exact execution binding")
    "native evaluation telemetry requires an attributed physical occurrence"
  let missing := { evaluation with points := evaluation.points.modify 1 fun p => { p with memoryBytes := none } }
  let incomplete ← native #[toJson missing] #[evalOffer]
  expect (incomplete.offers.isEmpty && incomplete.observed.map (·.execution) == #[some evaluation.execution] &&
    (incomplete.issues[0]?.map (·.reason)) == some "profile point has no usable reading")
    "a missing evaluation reading must preserve attribution without supplying an estimated zero"

private def checkGuards (output : System.FilePath) (input : Json) (legacy : Report) (mixed : Snapshot)
    (expected : Snapshot.Plan) : IO Unit := do
  let read (json : Json) : IO Config := IO.ofExcept (fromJson? json)
  let other := { mixed with id := "different-snapshot" }
  let movedOther := { expected with snapshotId := other.id }
  let plan (report : Report) (snapshot : Snapshot) (now : Option Nat) :=
    PhaseAdvice.plan snapshot (report.forecast snapshot.id now)
  let fields ← IO.ofExcept (toJson legacy).getObj?
  expect (!fields.contains "snapshotId" && !fields.contains "validUntilMs" &&
    fields.get? "originMs" == some (toJson grid.originMs) && plan legacy other none == .ok movedOther)
    "the grid origin alone should leave a legacy forecast reusable"
  let bound := input.setObjVal! "snapshotId" (toJson mixed.id)
  let expiry := toJson (20 : Nat)
  let timed := input.setObjVal! "validUntilMs" expiry
  let byId ← generate none (← read bound)
  let byTime ← generate none (← read timed)
  expect (plan byId mixed none == .ok expected && plan byId other none == other.plan)
    "a snapshot guard alone must prevent relabeling without requiring a clock"
  expect (plan byTime other (some 10) == .ok movedOther && plan byTime other none == other.plan)
    "a deadline alone must require a clock without binding a snapshot"
  let both := bound.setObjVal! "validUntilMs" expiry
  let config ← read both
  let report ← generate none config
  let fields ← IO.ofExcept (toJson report).getObj?
  expect (fields.get? "snapshotId" == some (toJson mixed.id) &&
    fields.get? "originMs" == some (toJson grid.originMs) && fields.get? "validUntilMs" == some expiry)
    "the report must publish both supplied guards alongside the original grid origin"
  expect (plan report mixed (some 10) == .ok expected && plan report mixed (some 19) == .ok expected &&
    plan report other (some 10) == other.plan)
    "direct forecasts must match the snapshot even inside the validity window"
  for now in [none, some 9, some 20, some 21] do
    expect (plan report mixed now == mixed.plan)
      s!"missing time or time outside [10,20) must preserve baseline at {repr now}"
  let consume := Hydra.Controller.DurableQueue.planLocal (some output)
  IO.FS.writeFile output (toJson byId).compress
  expect ((← consume mixed) == .ok expected && (← consume other) == other.plan)
    "the queue must honor the snapshot guard in a generated report"
  IO.FS.writeFile output (toJson report).compress
  expect ((← consume mixed) == mixed.plan)
    "the queue must decline a generated forecast that expired 20 ms after the Unix epoch"
  for (key, value) in [("snapshotId", Json.null), ("snapshotId", toJson "  "),
      ("snapshotId", toJson (1 : Nat)), ("validUntilMs", .null), ("validUntilMs", toJson "20"),
      ("validUntilMs", toJson (9 : Nat)), ("validUntilMs", toJson grid.originMs),
      ("originMs", toJson grid.originMs)] do
    expect (!(fromJson? (α := Config) (both.setObjVal! key value)).isOk)
      s!"invalid producer field accepted: {key}={value.compress}"
  for invalid in [{ config with snapshotId := some " " },
      { config with validUntilMs := some grid.originMs }] do
    expect (!(← (generate none invalid).toBaseIO).isOk)
      "typed configurations must also reject invalid guards"

private def checkMixed (file output : System.FilePath) (mixed : Snapshot) : IO Unit := do
  let planned := offers.modify 0 fun offer => { offer with kind := .evaluation }
  let profiles : Array RetainedProfile := planned.map fun offer => {
    citation := offer.profile
    execution := ⟨"native-authority", offer.request, offer.profile.build⟩
    points := #[1, 1, 1, 7].map fun n => ⟨100, some (n * 100), none, some n⟩
    clock := grid.clock
    scope := some ⟨"native-meter", offer.profile.build, .resourceGroup, some .charged⟩
    kind := offer.kind
  }
  IO.FS.writeFile file (toJson profiles).compress
  let input := Json.mkObj [("profiles", toJson file), ("history", toJson "native-mixed"),
    ("offers", toJson planned), ("grid", Json.mkObj [("originMs", toJson grid.originMs),
      ("slotUsec", toJson grid.slotUsec), ("slots", toJson grid.slots),
      ("series", toJson grid.series), ("clock", toJson grid.clock)])]
  let config : Config ← IO.ofExcept (fromJson? input)
  let report ← generate none config
  expect (report.issues.isEmpty && report.offers.map (·.kind) ==
    #[.evaluation, .realization, .realization]) "each vector must retain its observed work kind"
  let expected : Snapshot.Plan :=
    ⟨mixed.id, #[⟨"first/0", .evaluation, onA⟩, ⟨"second/0", .realization, onB⟩]⟩
  expect (mixed.plan != .ok expected && PhaseAdvice.plan mixed (report.forecast mixed.id) == .ok expected)
    "a native evaluation and realization should move the second placement together"
  checkGuards (output.withExtension "guarded.json") input report mixed expected
  expect (PhaseAdvice.plan hard (report.forecast hard.id) == hard.plan)
    "the same request and alternative cannot consume an evaluation as a realization"
  IO.FS.writeFile output (toJson report).compress
  expect ((← Hydra.Controller.DurableQueue.planLocal (some output) mixed) == .ok expected &&
    (← Hydra.Controller.DurableQueue.planLocal (some output) hard) == hard.plan)
    "serialized mixed advice and in-memory projection should agree on the request kinds"

def main (args : List String) : IO Unit := do
  let [sqlite, database, output] := args | throw (IO.userError "expected SQLite, archive and forecast paths")
  populate sqlite database
  let config : Config := ⟨some sqlite, some database, none, "archive-namespace", grid, offers, none, none⟩
  let report ← generate (some sqlite) config
  expect (report.issues.isEmpty && report.resources.size == 16 && report.offers.size == 3)
    "complete persisted profiles should yield three aligned forecasts"
  let some recorded := report.observed[2]? | throw (IO.userError "missing archive observation")
  let some chosen := offers[2]? | throw (IO.userError "missing test offer")
  expect (recorded.offer.profile == chosen.profile && recorded.resultRow == some 3 && recorded.execution.isNone &&
    recorded.acquiredAtMs > 10 && recorded.trackedUsec == 400 && recorded.clock == some .running &&
    recorded.scope.isNone && recorded.offer.archiveMeasurement.isSome)
    "the forecast should retain the selected archive row, observed binding, acquisition and running span"
  expect ((report.offers[2]?.map (·.charges)) ==
    some #[0, 0, 0, 0, 0, 0, 0, 0, 1000, 1000, 1000, 7000, 1, 1, 1, 7])
    "the forecast should preserve consumed CPU and sampled memory in worker and slot order"
  expect (moved hard (PhaseAdvice.plan hard (report.forecast hard.id)))
    "the aligned archive profiles should place the second job on the worker with an early burst"
  IO.FS.writeFile output (toJson report).compress
  let published ← Hydra.Controller.DurableQueue.planLocal (some output) hard
  expect (moved hard published) "the durable queue should consume the forecast file"
  let differentKind := { hard with requests := hard.requests.modify 0 fun prior => { prior with kind := .evaluation } }
  let chose ← Hydra.Controller.DurableQueue.planLocal (some output) differentKind
  expect (chose == differentKind.plan) "realization observations should leave an evaluation on the baseline"
  let relabeled ← generate (some sqlite) { config with offers := #[{ chosen with kind := .evaluation }] }
  expect (relabeled.offers.isEmpty && relabeled.observed.isEmpty &&
    (relabeled.issues[0]?.map (·.reason)) == some "profile work kind differs from the offer")
    "an archived build cannot supply evaluation telemetry"
  let archived ← readTribuchet sqlite database chosen.profile
  let changed ← IO.ofExcept (project config.history grid
    #[({ chosen with kind := .evaluation }, .ok { archived with kind := .evaluation })])
  expect (changed.offers.isEmpty &&
    (changed.issues[0]?.map (·.reason)) == some "archived build profiles require realization provenance")
    "the direct projection must also reject an archive row labeled as evaluation"
  let differentMachine := { hard with requests := hard.requests.modify 1 fun prior =>
    { prior with alternatives := #[onA, { onB with machine := "worker-c" }] } }
  let chose ← Hydra.Controller.DurableQueue.planLocal (some output) differentMachine
  expect (chose == differentMachine.plan) "an offer whose worker changed should use baseline placement"
  let legacyOffers := report.offers.map fun offer => Json.mkObj [
    ("request", toJson offer.request), ("alternative", toJson offer.alternative), ("charges", toJson offer.charges)]
  let legacy := (System.FilePath.mk output).withExtension "legacy.json"
  IO.FS.writeFile legacy ((toJson report).setObjVal! "offers" (toJson legacyOffers)).compress
  expect (moved hard (← Hydra.Controller.DurableQueue.planLocal (some legacy) hard))
    "existing untagged forecast files should still work"
  expect ((← Hydra.Controller.DurableQueue.planLocal (some legacy) differentKind) == differentKind.plan)
    "untagged forecast charges cannot stand in for evaluation observations"
  let invalid := (System.FilePath.mk output).withExtension "invalid.json"
  let invalidOffers := legacyOffers.modify 0 fun offer => offer.setObjVal! "kind" .null
  IO.FS.writeFile invalid ((toJson report).setObjVal! "offers" (toJson invalidOffers)).compress
  expect ((← Hydra.Controller.DurableQueue.planLocal (some invalid) hard) == hard.plan)
    "an explicit null kind must not be accepted as a legacy realization charge"
  let missing := { config with offers := offers.modify 2 fun offer =>
    { offer with profile := { offer.profile with build := "missing-memory", recordedAtMs := 8 } } }
  let incomplete ← generate (some sqlite) missing
  expect (incomplete.offers.size == 2 && incomplete.issues.size == 1 &&
    (incomplete.issues[0]?.bind (·.dimension)).isSome)
    "the missing Tribuchet memory reading should suppress the entire attempted offer vector"
  expect (PhaseAdvice.plan hard (incomplete.forecast hard.id) == hard.plan)
    "a missing offer forecast should preserve hard placement"
  let unknownArchive ← generate (some sqlite) { config with offers := #[{ chosen with archiveMeasurement := none }] }
  expect (unknownArchive.offers.isEmpty &&
    (unknownArchive.issues[0]?.map (·.reason)) == some "profile measurement domain is unavailable")
    "a grid declaration alone supplies no archive scope evidence"
  let populationOnly := { chosen with archiveMeasurement := some ⟨.resourceGroup, none⟩ }
  let archiveBasis ← generate (some sqlite) { config with offers := #[populationOnly] }
  expect (archiveBasis.offers.isEmpty &&
    (archiveBasis.issues[0]?.map (·.reason)) == some "profile memory basis is unavailable")
    "an archive with only the population attested supplies no memory accounting basis"
  let wrongClock ← generate (some sqlite) { config with grid := { grid with clock := some .elapsed } }
  expect (wrongClock.offers.isEmpty &&
    (wrongClock.issues[0]?.map (·.reason)) == some "profile clock is incompatible with the grid")
    "running archive intervals must not supply an elapsed grid"
  let unknownHeld := { grid with series := grid.series.modify 0 fun item =>
    { item with held := item.held.set! 0 none } }
  let incomplete ← generate (some sqlite) { config with grid := unknownHeld }
  expect (incomplete.resources.isEmpty && incomplete.offers.isEmpty && incomplete.issues.size == 1)
    "uncertain baseline load should publish no forecast"
  let future ← generate (some sqlite) { config with grid := { grid with originMs := 6 } }
  expect (future.offers.size == 2 && future.issues.size == 1)
    "observations after the grid origin should not inform the plan"
  let wrongWorker := { config with offers := offers.modify 2 fun offer =>
    { offer with profile := { offer.profile with worker := "worker-a" } } }
  let incomplete ← generate (some sqlite) wrongWorker
  expect (incomplete.offers.size == 2 && incomplete.issues.size == 1)
    "the archive reader should match the exact worker, not only build and acquisition time"
  discard <| Hydra.Completion.Sql.run sqlite #[database,
    "INSERT INTO result VALUES (5, 7, 'second-b', 'worker-c', 'another', 0)"]
  let ambiguous ← generate (some sqlite) config
  expect (ambiguous.offers.size == 2 && ambiguous.issues.size == 1)
    "a profile with an ambiguous archive join must not be attributed to one result"
  let file := (System.FilePath.mk output).withExtension "profiles.json"
  checkMixed file ((System.FilePath.mk output).withExtension "mixed.json") differentKind
  let grid : Grid := ⟨10, 50, 2,
    #[⟨"worker-b", .memoryBytes, 8, #[some 0, some 0], some ⟨.resourceGroup, some .charged⟩⟩], some .elapsed⟩
  let source : RetainedProfile :=
    ⟨chosen.profile, ⟨"hydra-worker-b", "second/0", "assigned-execution"⟩,
      #[⟨50, some 0, none, some 0⟩, ⟨50, some 140, some 3000, some 7⟩],
      some .elapsed, some ⟨"other-cgroup-provider", "native-run", .resourceGroup, some .charged⟩, .realization⟩
  let config : Config := ⟨none, none, some file, "independent-collector", grid, #[chosen], none, none⟩
  checkNativeKinds file config chosen source
  IO.FS.writeFile file (toJson #[source]).compress
  let report ← generate none config
  expect ((report.offers[0]?.map (·.charges)) == some #[0, 7] && report.issues.isEmpty)
    "native profile input should preserve an exact measured zero without requiring SQLite"
  expect ((report.observed[0]?.bind (·.execution)).map (·.occurrence) == some "assigned-execution")
    "native profile input should retain the supplied execution identity"
  let longerGrid := { config with grid := { grid with slotUsec := 75 } }
  let uncovered ← generate none longerGrid
  expect (uncovered.offers.isEmpty && uncovered.issues.size == 1)
    "a slot extending past the recorded span must report a missing estimate"
  let projected ← generate none { longerGrid with offers := #[{ chosen with assumeFinished := true }] }
  expect ((projected.offers[0]?.map (·.charges)) == some #[7, 7])
    "resampling should include overlapping phase values and apply the explicit tail assumption"
  let oldGridJson := r#"{
    "originMs": 10, "slotUsec": 50, "slots": 2,
    "series": [{"worker": "worker-b", "metric": "memoryBytes", "limit": 8, "held": [0, 0]}]
  }"#
  let olderGrid : Grid ← IO.ofExcept (Json.parse oldGridJson >>= fromJson?)
  let unavailable ← generate none { config with grid := olderGrid }
  expect (unavailable.offers.isEmpty &&
    (unavailable.issues[0]?.map (·.reason)) == some "grid clock is unavailable")
    "older grid JSON should still parse, and report unknown clock separately from incompatible clock"
  let unavailable ← generate none { config with grid := { olderGrid with clock := some .elapsed } }
  expect (unavailable.offers.isEmpty &&
    (unavailable.issues[0]?.map (·.reason)) == some "grid measurement domain is unavailable")
    "a clock alone supplies no measurement population"
  let sourceFields ← IO.ofExcept (toJson source).getObj?
  let unscopedSource := Json.obj (sourceFields.erase "scope")
  IO.FS.writeFile file (toJson #[unscopedSource]).compress
  let unscoped ← generate none config
  expect (unscoped.offers.isEmpty &&
    (unscoped.issues[0]?.map (·.reason)) == some "profile measurement domain is unavailable")
    "native input without scope should parse, and archive assumptions should not apply to it"
  let unclockedSource := Json.obj (sourceFields.erase "clock")
  IO.FS.writeFile file (toJson #[unclockedSource]).compress
  let unclocked ← generate none config
  expect (unclocked.offers.isEmpty &&
    (unclocked.issues[0]?.map (·.reason)) == some "profile clock is unavailable")
    "native input without a clock should parse, and must not imply a time basis"
