import HydraWeb.Jobsets.Remote
import HydraWebLocal.Http

open Hydra.Jobset Hydra.Web.Jobsets.Scoped

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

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
