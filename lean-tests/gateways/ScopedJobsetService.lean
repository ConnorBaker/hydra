import HydraWeb.Jobsets.Remote
import HydraWebLocal.Http
import HydraTestSupport.Assertions

open Hydra.Jobset Hydra.Web.Jobsets.Scoped
open Hydra.TestSupport (check)

-- The payload type fixes the projection, not the actual selection or reported count.
open Hydra.Protocol.JobsetGateway in
#guard Id.run do
  let key : InputKey := ⟨"p", "n", "e", 1, ⟨["a.b"], "out"⟩⟩
  let q := ParityQuery.readSubscribers key
  let row := BuildSubscribers.mkCanonical key #[]
  let check := checkReply ⟨false, false⟩ (.parityQuery q)
  let .observed ⟨.found _, _⟩ := check (.found row) | return false
  let .observed ⟨.notFound, _⟩ := check .notFound | return false
  let .observed ⟨.unsupported, _⟩ := check .unsupported | return false
  for wrong in [{row with project := "q"}, {row with name := "m"}, {row with epoch := "x"},
      {row with runId := 2}, {row with selection.name := ["a", "b"]}, {row with selection.output := "dev"},
      {row with activeCount := 1}] do
    let .unavailable := check (.found wrong) | return false
  return true

-- Neither configurations nor observations are sets: match the first target
-- by exact output, but emit every unmatched occurrence, in its own order.
#guard Id.run do
  let a : Selection := ⟨["a.b"], "out"⟩
  let b : Selection := ⟨["a", "b"], "out"⟩
  let dev := { a with output := "dev" }
  let empty : RunDetail := ⟨"p", "n", "e", #[], {id := 1, source := "rev"}, none⟩
  let noChange := compareRunDetails empty empty
  unless noChange.diffs.isEmpty && noChange.inputDiffs.isEmpty && noChange.configuredDiffs.isEmpty do return false
  let build : Build := { selection := a, status := .running, derivationPath := "d" }
  let inputs : DeclaredInputs := ⟨⟨"p", "n", "e", 1, a⟩, "d", "o", #[], #[]⟩
  let before := { build with declaredInputs := some { inputs with
    sources := #["keep", "old", "old"], derivations := #[⟨"old-drv", #["out"]⟩] } }
  let after := { build with status := .failed, declaredInputs := some { inputs with
    sources := #["new", "keep"], derivations := #[⟨"new-drv", #[]⟩, ⟨"new", #[]⟩] } }
  let removed := { build with selection := b }
  let added := { build with selection := dev }
  let base := { empty with
    selections := #[b, a, b]
    run.builds := #[removed, before, build, {build with declaredInputs := some inputs}, removed] }
  let target := { empty with selections := #[a, dev, dev], run.builds := #[added, after, build, added] }
  let diff := compareRunDetails base target
  -- Cross the scan/index cutoff on both sides, with duplicate build keys and paths.
  let old := Array.replicate 19 "old"
  let new := Array.replicate 19 "new"
  let observed := fun paths => { build with declaredInputs := some { inputs with sources := paths } }
  let many := fun row => { empty with selections := Array.replicate 19 a, run.builds := Array.replicate 19 row }
  let right := many (observed new)
  let expanded := compareRunDetails (many (observed old)) { right with run.builds := right.run.builds.push build }
  unless expanded.diffs.isEmpty && expanded.configuredDiffs.isEmpty &&
      expanded.inputDiffs == Array.replicate 19 ⟨a, new, old⟩ do return false
  let equal := many (observed #["new"])
  unless (compareRunDetails equal right).inputDiffs.isEmpty do return false
  let extra := many (observed #["new", "old", "old"])
  unless (compareRunDetails extra right).inputDiffs == Array.replicate 19 ⟨a, #[], #["old", "old"]⟩ &&
      (compareRunDetails right extra).inputDiffs == Array.replicate 19 ⟨a, #["old", "old"], #[]⟩ do return false
  let changed : SelectionDiff := ⟨a, .changed .running .failed "d" "d"⟩
  return diff.diffs == #[⟨b, .removed⟩, changed, changed, changed, ⟨b, .removed⟩, ⟨dev, .added⟩, ⟨dev, .added⟩] &&
    diff.configuredDiffs == #[⟨b, .removed⟩, ⟨b, .removed⟩, ⟨dev, .added⟩, ⟨dev, .added⟩] &&
    diff.inputDiffs == #[⟨a, #["new", "new-drv", "new"], #["old", "old", "old-drv"]⟩,
      ⟨a, #["new", "keep", "new-drv", "new"], #[]⟩] &&
    (compareRunDetails base { target with run.builds := #[build, after] }).inputDiffs.isEmpty

-- A caller must not be able to pair one report's name index with another's rows.
open Hydra.Web.Jobsets in
example : EvaluatedJobs := by
  fail_if_success constructor
  fail_if_success unfold EvaluatedJobs; apply Std.Shrink.deflate
  exact .ofArray #[]

open Hydra.Web.Jobsets in
private def paritySelections : IO Unit := do
  let a : Selection := ⟨["a.b"], "out"⟩
  let b : Selection := ⟨["a", "b"], "out"⟩
  let dev := { a with output := "dev" }
  let extra := { b with output := "dev" }
  let build : Build := {selection := dev, status := .failed, derivationPath := "d"}
  let run : Run := { id := 1, source := "rev", builds := #[build, {build with selection := a, status := .running},
    {build with selection := a}, {build with selection := extra}, {build with selection := extra}] }
  let d : Detail := ⟨"p", "n", true, "rev", #[b, a, b], some run, some "e"⟩
  let ops : Operations := {
    mode := .scheduled, machines := #[], jobsets := #[⟨"p", "n", true, some (.observed 1 "e" run.summary)⟩]
    realizationRoutes := some #[7, 9, 7], realizationChecks := some #[⟨7, .skipped⟩, ⟨7, .answered⟩]
    realizationHolds := some #[⟨7, 2⟩, ⟨7, 5⟩], realizationLoads := some #[⟨7, "p", .process, none, .stale 8⟩] }
  let queued : CatalogBuild := {selection := b, work := {status := some .pending}}
  let cat : CatalogRun := {
    project := "p", name := "n", handle := ⟨some "e", 1⟩, evaluation := {}
    builds := #[{queued with selection := a}, queued, queued, {queued with selection := dev}]}
  let svc : Service := {
    list := pure ops.jobsets, read := fun _ _ => pure (some d), trigger := fun _ _ _ _ => pure .unknown
    operations := pure ops, catalog := fun _ => pure (.page ⟨.scheduled, "1", #[cat, {cat with name := "m"}], none⟩) }
  let q := ParityQuery.evaluatedJobs "p" "n"
  let .found rows ← Remote.readParity svc "/nix/store" q | throw (IO.userError "missing rows")
  let absent : EvaluatedJobRow := ⟨b.name, #["out"], true, none⟩
  check (rows == #[absent, ⟨a.name, #["out"], true, some .running⟩, absent]) "first exact status"
  let jobs := #[(a.name, #["dev", "out"]), (a.name, #[])]
  let initial : ParityStore := {}
  let stored : ProjectInfo := { name := "p", displayName := "P", owner := "owner", jobsets := #["old", "old"] }
  let store ← Std.Mutex.new { initial with
    projects := initial.projects.insert "p" stored
    evaluatedByJobset := initial.evaluatedByJobset.insert ("p", "n") (.ofArray jobs) }
  let hooks : ParityHooks := {
    base := svc, upsertJobsetEntry := fun _ => pure (.ok ()), cloneJobsetEntry := fun _ => pure (.ok ())
    deleteJobsetEntry := fun _ _ => pure (.ok ()), deleteProjectEntries := fun _ => pure (.ok 0)
    clearNonCurrentEntries := pure 0, cancelBuildEntry := fun _ _ _ _ _ => pure false }
  let .found localRows ← handleParityQuery store hooks q | throw (IO.userError "missing local rows")
  let unselected : EvaluatedJobRow := ⟨b.name, #["dev"], false, some .failed⟩
  check (localRows == #[⟨a.name, #["dev", "out"], true, some .failed⟩, ⟨a.name, #[], true, some .failed⟩,
    absent, absent, unselected, unselected]) "reported names, remaining selections and unselected builds"
  let snapshot ← store.atomically get
  let updated := (snapshot.recordEvaluated "p" "n" b.name #[]).recordEvaluated "p" "n" a.name #["new"]
  check (updated.evaluatedByJobset[("p", "n")]?.map EvaluatedJobs.toArray ==
    some #[(a.name, #["new"]), (a.name, #[]), (b.name, #[])] &&
    snapshot.evaluatedByJobset[("p", "n")]?.map EvaluatedJobs.toArray == some jobs) "first replacement and snapshot"
  let live : Summary := ⟨"p", "n", true, none⟩
  let other := {live with project := "a"}
  let roster := {svc with list := pure #[live, other, { live with name := "old" }, live, other]}
  let localHooks := {hooks with base := roster}
  let .found projects ← handleParityQuery store localHooks .projects | throw (IO.userError "missing projects")
  let .found first ← handleParityQuery store localHooks (.project "a") | throw (IO.userError "missing project")
  let .found second ← handleParityQuery store localHooks (.project "p") | throw (IO.userError "missing metadata")
  check (projects == #[{ first with jobsets := #["n"] }, second] && first.owner == "operator" &&
    first.jobsets == #["n", "n"] && second == {stored with jobsets := #["old", "old", "n"]})
    "stored duplicates, live additions or project ordering"
  let .found remote ← Remote.readParity roster "/nix/store" .projects | throw (IO.userError "missing remote projects")
  check (remote.map (fun p => (p.name, p.owner, p.jobsets)) == #[ ("a", "", #["n"]), ("p", "", #["n", "old"]) ])
    "remote projects lost stable order or acquired local ownership"
  let .found queue ← Remote.readParity svc "/nix/store" .globalQueue | throw (IO.userError "missing queue")
  check (queue.entries.map (·.selection) == #[a, b, dev, a, b, dev] &&
    queue.entries.map (·.position) == #[1, 2, 3, 4, 5, 6] &&
    queue.workers.map (fun w => (w.alive, w.activeBuilds, w.lastHeartbeatMs)) ==
      #[(false, 2, some 8), (false, 0, none), (false, 2, some 8)]) "scoped queue keys or worker order"

private def unavailable (action : IO α) : IO Unit := do
  check (← action.toBaseIO).isOk.not "expected unavailability"

private def service (effects : IO.Ref (Array (String × String))) (project : String)
    (held : Nat) : Service :=
  let row : Summary := ⟨project, "release", true, some (.registered 1 (some project))⟩
  { list := pure #[row]
    read := fun _ _ => pure none
    trigger := fun p n _ token => do
      check (p == project && n == "release") "crossed trigger scope"
      effects.modify (·.push (project, token.getD "missing"))
      if token == some "lost" then throw (IO.userError "lost acknowledgement")
      return .registered 1 false
    run := fun p n epoch invocation => do
      check (p == project && n == "release" && invocation == 1) "crossed run scope"
      effects.modify (·.push (project, epoch))
      return none
    history := fun p n => pure (some ⟨p, n, #[]⟩)
    steps := pure #[Summary.registrationSteps row]
    operations := pure {
      mode := .scheduled, machines := #[{ role := .evaluation, name := "Evaluator 1" }], jobsets := #[row]
      realizationSlots := some 2, realizationRoutes := some #[7], resources := some #[⟨"cpu", 2, 0, by decide⟩]
      realizationLoads := some #[⟨7, project, .resourceGroup, none, .unavailable⟩]
      realizationChecks := some #[⟨7, .skipped⟩], realizationHolds := some #[⟨7, held⟩] } }

private def independentOpens (a b : Lane) : IO Unit := do
  let entered ← IO.Promise.new (α := Unit)
  let release ← IO.Promise.new (α := Unit)
  let delayed := {a with acquire := do
    entered.resolve ()
    discard <| IO.wait release.result?
    a.acquire }
  let portfolio ← compose #[delayed, b]
  let some first := portfolio.registration "a" "release" | throw (IO.userError "missing first action")
  let some second := portfolio.registration "b" "release" | throw (IO.userError "missing second action")
  let slow ← IO.asTask (prio := .dedicated) first
  discard <| IO.wait entered.result?
  let other ← IO.asTask (prio := .dedicated) second
  try
    for _ in [:500] do
      if ← IO.hasFinished other then break
      IO.sleep 10
    check (← IO.hasFinished other) "blocked opener held another scope"
  finally release.resolve ()
  let left ← IO.ofExcept (← IO.wait slow)
  let right ← IO.ofExcept (← IO.wait other)
  check (left.project == "a" && right.project == "b") "concurrent registration reads crossed"

private def capabilities (curl : String) : IO Unit := do
  let effects ← IO.mkRef #[]
  let opened ← IO.mkRef (#[] : Array String)
  let lane := fun project (logs restart : Bool) => Lane.mk project "release" do
    opened.modify (·.push project)
    let base := service effects project 0
    return {base with
      read := fun p n => pure (some ⟨p, n, true, "source", #[], none, none⟩)
      logReader := if logs then some fun _ => pure none else none
      restart := if restart then some fun _ _ _ _ => pure .disabled else none }
  let group ← compose #[lane "a" true false, lane "b" false true]
  let routes ← Hydra.Web.Http.Routes.create group.members 300
  let request := fun (port : UInt16) (path method code : String) => do
    let result ← IO.Process.output {cmd := curl, args := #["-q", "-s", "--max-time", "4", "-X", method,
      "-w", "\n%{http_code}", s!"http://127.0.0.1:{port}/api/v1/{path}"]}
    let [body, status] := result.stdout.trimAscii.toString.splitOn "\n"
      | throw (IO.userError s!"missing HTTP response for {path}")
    check (result.exitCode == 0 && status == code) s!"unexpected HTTP {status} for {path}"
    IO.ofExcept (Lean.Json.parse body)
  Hydra.Web.Http.withServer group.service 0 (routes := some routes) fun server => do
    let some (.v4 address) := server.localAddr | throw (IO.userError "missing listener")
    let fetch := request address.port
    discard <| fetch "jobsets/a/release/operations" "POST" "405"
    discard <| fetch "jobsets/a/release/ready" "POST" "405"
    discard <| fetch "jobsets/missing/release/ready" "POST" "405"
    discard <| fetch "jobsets/a/release/other" "GET" "404"
    discard <| fetch "jobsets/c/release" "GET" "404"
    check (← opened.get).isEmpty "invalid request opened a scope"
    for (project, logs, restart) in [("a", true, false), ("b", false, true)] do
      let response ← fetch s!"jobsets/{project}/release" "GET" "200"
      let detail ← IO.ofExcept (response.getObjVal? "jobset")
      check ((detail.getObjVal? "logsEnabled").toOption == (if logs then some (.bool true) else none) &&
        (detail.getObjVal? "restartEnabled").toOption == (if restart then some (.bool true) else none))
        "advertised another scope's capability"
  Hydra.Web.Http.withServer {group.service with list := pure #[]} 0 fun server => do
    let some (.v4 address) := server.localAddr | throw (IO.userError "missing plain listener")
    discard <| request address.port "ready" "GET" "200"

def main (args : List String) : IO Unit := do
  let [curl] := args | throw (IO.userError "expected curl")
  paritySelections
  capabilities curl
  let effects ← IO.mkRef #[]
  let opened ← IO.mkRef (#[] : Array String)
  let offline ← IO.mkRef true
  let lane := fun p count => Lane.mk p "release" do
    opened.modify (·.push p)
    if p == "a" && (← offline.get) then throw (IO.userError "unavailable opener")
    return service effects p count
  let a := lane "a" 1
  let b := lane "b" 0
  unavailable (compose #[])
  unavailable (compose #[a, a])
  unavailable (compose #[{a with project := "a/b"}])
  let portfolio ← compose #[a, b]
  let composed := portfolio.service
  let .unknown ← composed.trigger "other" "release" false (some "same")
    | throw (IO.userError "unknown trigger did not fail closed")
  let _ ← composed.run "a" "other" "missing" 1
  check ((portfolio.operations "other" "release").isNone &&
    (portfolio.registration "a" "other").isNone && (← opened.get).isEmpty) "opened an unrelated authority"
  let some first := portfolio.registration "a" "release" | throw (IO.userError "missing first registration")
  let some seenA := portfolio.operations "a" "release" | throw (IO.userError "missing first route")
  let some seenB := portfolio.operations "b" "release" | throw (IO.userError "missing second route")
  unavailable first
  check ((← opened.get) == #["a"]) "scoped registration opened another scope"
  unavailable composed.list
  unavailable composed.operations
  unavailable seenA
  let .registered 1 false _ ← composed.trigger "b" "release" false (some "same")
    | throw (IO.userError "healthy jobset unavailable")
  check ((← seenB).realizationHolds == some #[⟨7, 0⟩]) "lost explicit zero on healthy route"
  offline.set false
  check ((← first).project == "a" && (← seenA).realizationHolds == some #[⟨7, 1⟩]) "failed opener did not recover"
  let .registered 1 false _ ← composed.trigger "a" "release" false (some "same")
    | throw (IO.userError "first trigger was misrouted")
  let _ ← composed.run "b" "release" "historical-b" 1
  unavailable (composed.trigger "a" "release" true (some "lost"))
  check ((← effects.get) == #[("b", "same"), ("a", "same"), ("b", "historical-b"), ("a", "lost")])
    "crossed scope or replayed an uncertain submission"
  let rows ← composed.list
  check (rows.map (fun row => (row.project, row.runId, row.epoch)) ==
    #[("a", some 1, some "a"), ("b", some 1, some "b")]) "joined unrelated invocation histories"
  let ops ← composed.operations
  check (ops.machines.map (·.name) == #["a/release · Evaluator 1", "b/release · Evaluator 1"] &&
    ops.realizationSlots.isNone && ops.realizationRoutes.isNone && ops.realizationChecks.isNone &&
    ops.realizationLoads.isNone && ops.realizationHolds.isNone && ops.resources.isNone && ops.topology.isNone)
    "invented a shared authority observation"
  let openedLog ← opened.get
  check (openedLog == #["a", "a", "b", "a", "a", "a"] || openedLog == #["a", "b", "a", "a", "a", "a"])
    "acquisition crossed scopes or reopened a service"
  let wrong := service effects "b" 1
  let crossed ← compose #[{a with acquire := pure {wrong with history := fun _ _ => wrong.history "b" "release"}}, b]
  unavailable crossed.service.list
  unavailable crossed.service.steps
  unavailable crossed.service.operations
  unavailable (crossed.service.history "a" "release")
  let original := service effects "a" 1
  let status ← original.operations
  for rows in [#[], status.jobsets ++ status.jobsets] do
    let broken := {original with list := pure rows, operations := pure {status with jobsets := rows}}
    let bad ← compose #[{a with acquire := pure broken}]
    unavailable bad.service.list
    unavailable bad.service.operations
  let mismatch := {original with operations := pure {status with realizationHolds := some #[⟨8, 1⟩]}}
  unavailable (← compose #[{a with acquire := pure mismatch}]).service.operations
  let crossedLoad := {original with operations := pure {status with
    realizationLoads := some #[⟨8, "other", .resourceGroup, none, .unavailable⟩]}}
  unavailable (← compose #[{a with acquire := pure crossedLoad}]).service.operations
  let repeated := {status with
    realizationRoutes := some #[7, 7], realizationChecks := none, realizationLoads := none
    realizationHolds := some #[⟨7, 1⟩, ⟨7, 1⟩]}
  let duplicate := {original with operations := pure repeated}
  unavailable (← compose #[{a with acquire := pure duplicate}]).service.operations
  let direct := {status with topology := some ⟨.tool, .store, .direct⟩}
  let wrongMode := {original with operations := pure direct}
  unavailable (← compose #[{a with acquire := pure wrongMode}]).service.operations
  independentOpens a b
