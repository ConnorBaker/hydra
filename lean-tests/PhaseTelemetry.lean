import Batteries.Data.Except
import Hydra.Completion.Sql
import Hydra.Scheduler.PhaseTelemetry
import Hydra.Controller.DurableQueue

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
  ⟨"first/0", "a", false, ⟨"first-a", "worker-a", "first", 5⟩, some ⟨.resourceGroup, some .charged⟩⟩,
  ⟨"second/0", "a", false, ⟨"second-a", "worker-a", "second", 6⟩, some ⟨.resourceGroup, some .charged⟩⟩,
  ⟨"second/0", "b", false, ⟨"second-b", "worker-b", "second", 7⟩, some ⟨.resourceGroup, some .charged⟩⟩]

private def onA : Snapshot.Alternative := ⟨"a", "worker-a", #[1, 0]⟩
private def onB : Snapshot.Alternative := ⟨"b", "worker-b", #[0, 1]⟩

private def hard : Snapshot :=
  ⟨"frozen-plan", #[⟨"a slots", 2, 0⟩, ⟨"b slots", 2, 1⟩],
    #[⟨"first/0", .realization, #[onA]⟩, ⟨"second/0", .realization, #[onA, onB]⟩]⟩

private def moved (snapshot : Snapshot) (planned : Except String Snapshot.Plan) : Bool :=
  planned == .ok ⟨snapshot.id,
    #[⟨"first/0", .realization, onA⟩, ⟨"second/0", .realization, onB⟩]⟩

def main (args : List String) : IO Unit := do
  let [sqlite, database, output] := args | throw (IO.userError "expected SQLite, archive and forecast paths")
  populate sqlite database
  let config : Config := ⟨some sqlite, some database, none, "archive-namespace", grid, offers⟩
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
  let grid : Grid := ⟨10, 50, 2,
    #[⟨"worker-b", .memoryBytes, 8, #[some 0, some 0], some ⟨.resourceGroup, some .charged⟩⟩], some .elapsed⟩
  let source : RetainedProfile :=
    ⟨chosen.profile, ⟨"hydra-worker-b", "second/0", "assigned-execution"⟩,
      #[⟨50, some 0, none, some 0⟩, ⟨50, some 140, some 3000, some 7⟩],
      some .elapsed, some ⟨"other-cgroup-provider", "native-run", .resourceGroup, some .charged⟩⟩
  IO.FS.writeFile file (toJson #[source]).compress
  let config : Config := ⟨none, none, some file, "independent-collector", grid, #[chosen]⟩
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
