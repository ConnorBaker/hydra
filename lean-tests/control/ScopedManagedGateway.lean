import Std.Async
import HydraEvaluationSQLite.JournalAuthority
import HydraElasticityPostgres.Managed
import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import HydraQueuePostgres.NamedEvaluationMaterialization.Group
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Roster

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Evaluator Std.Async Std.Net
open NamedEvaluationMaterialization.Postgres PostgresAdmission.Identity

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def prepare (tx : Sql.Postgres.Transaction) (c : Config)
    (mode : ResourceReservedPostgres.Mode) : IO Unit := do
  discard <| PostgresJobsetRunRegistry.openWith tx
  discard <| PostgresRealizationRegistration.openWith tx firstRealization lastRealization
  provisionSource tx c
  provisionLedger tx tx c mode
  provisionCaller tx tx c mode
  provisionEnrollment tx tx c mode

private def history (service : Sql.Postgres.ServiceTarget) (c : Config) :=
  Json.mkObj [("registry", toJson service), ("ledger", toJson service),
    ("evaluationOrigin", toJson c.origin.evaluation), ("realizationOrigin", toJson c.origin.realization),
    ("ledgerHistory", toJson c.pin.identity), ("pool", toJson c.pool), ("resourceLimits", toJson c.limits)]

private def install (psql sqlite dir : System.FilePath) (project : String) (wire : Char)
    (holds grouped : Bool) : IO (Json × Json) := do
  let services := dir / s!"{project}.conf"
  let id ← JournalAuthority.SQLite.provision sqlite (dir / s!"{project}.sqlite")
  let service := fun name => (⟨name, services⟩ : Sql.Postgres.ServiceTarget)
  let tx := ((service "evaluation").connection psql).transaction
  let target := ((service "destination").connection psql).transaction
  let evalLimits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]
  let destLimits : Array ResourceReservation.Limit :=
    if grouped then #[⟨"on-demand", 1⟩, ⟨"spot", 1⟩] else #[⟨"cpu", 1⟩]
  let store ← ResourceReservedPostgres.openWith tx "evaluation" evalLimits
  let some ep := store.authority.lineage | throw (IO.userError "missing evaluation ledger")
  let scope := (toJson (project, "ci")).compress
  let e : Config := ⟨ep, ← freshOrigin, "evaluation", evalLimits, #[scope], none, none⟩
  prepare tx e .ordinary
  let pin := fun c => String.ofList (List.replicate 64 c)
  let claimants : Array UInt64 := if grouped then #[19, 20] else #[19]
  let fleet ← WarmPool.Postgres.Managed.provision target ⟨"", pin wire, "warm", destLimits, pin 'c', claimants⟩
  let pool ← WarmPool.Postgres.Managed.reopen target fleet 19
  let some dp := pool.store.lineage | throw (IO.userError "missing destination ledger")
  let d : Config := ⟨dp, ← freshOrigin, "warm", destLimits, #[], none, none⟩
  prepare target d .managedWarm
  let placements : Array NamedPlacement :=
    if grouped then #[
      { id := "on-demand", worker := "builder-a", operation := 81, claimant := 19, profile := "ci",
        targetStore := "local", demand := #[⟨"on-demand", 1⟩] },
      { id := "spot", worker := "builder-b", operation := 82, claimant := 20, profile := "ci",
        targetStore := "local", demand := #[⟨"spot", 1⟩] }]
    else #[
      { id := "early", worker := "builder", operation := 81, claimant := 19, profile := "ci",
        targetStore := "local", demand := #[⟨"cpu", 1⟩] }]
  let rule : NamedEvaluationMaterialization.Rule :=
    { authority := id.val, profile := "source", name := ["early"], output := "out"
      originStore := "local", placements }
  let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, #[⟨"cpu", 1⟩]⟩
  if grouped then
    let glink : ManagedWarm.GroupLink := ⟨⟨tx, tx, e⟩, ⟨target, target, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, rule⟩
    ManagedWarm.installGroup glink
  else
    let link : ManagedWarm.Link := ⟨⟨tx, tx, e⟩, ⟨target, target, d⟩, fleet.route 19, rule⟩
    ManagedWarm.install link
  let queue := Json.mkObj [("evaluator", history (service "evaluation") e),
    ("destination", history (service "destination") d), ("wireHistory", toJson fleet.wireHistory),
    ("scope", toJson fleet.scope), ("evaluationPlacement", toJson placement), ("rule", toJson rule)]
  let job := Json.mkObj [("project", toJson project), ("name", "ci"), ("source", toJson (dir / "release.nix")),
    ("selections", .arr #[.mkObj [("name", toJson rule.name), ("output", "out")]])]
  let remote := Json.mkObj [
    ("managedWarmQueue", queue.setObjVal! "readRouteHolds" (toJson holds)),
    ("registry", .mkObj [("backend", "postgres"), ("postgres", toJson (service "evaluation")),
      ("executable", toJson psql)]),
    ("evaluator", .mkObj [("authority", toJson id.val), ("host", "127.0.0.1"),
      ("port", toJson 50060), ("iets", toJson (dir / "iets"))]),
    ("profiles", .arr #[.mkObj [("project", toJson project), ("jobset", "ci"), ("profile", "source")]])]
  let member := Json.mkObj [("project", toJson project), ("jobset", "ci"), ("remote", remote)]
  let member := if grouped then
      (member.setObjVal! "groupedManaged" true).setObjVal! "reserveWhileCold" true
    else member
  return (job, member)

private def eventually (test : IO Bool) (message : String) : IO Unit := do
  for _ in [:200] do
    if ← test then return
    IO.sleep 50
  throw (IO.userError message)

private def blocked (client : Sql.Postgres.Service) (body : IO Unit) : IO Unit := do
  let lock ← IO.Process.spawn { ← client.client with stdin := .piped, stdout := .null }
  try
    lock.stdin.putStrLn "BEGIN; LOCK TABLE hydra_jobset_run_registry.runs IN ACCESS EXCLUSIVE MODE;"
    lock.stdin.flush
    eventually (do
      return (← client.transaction "SELECT count(*) FROM pg_locks
        WHERE relation = 'hydra_jobset_run_registry.runs'::regclass AND mode = 'AccessExclusiveLock' AND granted" true) == "1")
      "could not block registration reads"
    body
  finally
    lock.stdin.putStrLn "ROLLBACK;\n\\q"
    lock.stdin.flush
    discard lock.wait

def main (args : List String) : IO Unit := do
  let [psql, sqlite, gateway, curl, directory] := args
    | throw (IO.userError "expected psql sqlite gateway curl directory")
  let dir := System.FilePath.mk directory
  let (ja, a) ← install psql sqlite dir "alpha" 'a' false true
  let (jb, b) ← install psql sqlite dir "beta" 'b' true false
  let file := dir / "gateway.json"
  let settings := fun (members : Array Json) => Json.mkObj [
    ("jobsets", toJson #[ja, jb]), ("remote", .mkObj [
      ("managedWarmQueues", .arr members), ("readinessBudgetMs", toJson 300)])]
  let socket ← TCP.Socket.Server.mk
  let port ← try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    pure (← socket.getSockName).port
  finally socket.close
  let command : IO.Process.SpawnArgs := {cmd := gateway, args := #[file.toString, toString port]}
  let config := settings #[b, a]
  let remote ← IO.ofExcept (config.getObjVal? "remote")
  let invalidBudget := config.setObjVal! "remote" (remote.setObjVal! "readinessBudgetMs" (toJson 0))
  let wrongName := settings #[a.setObjVal! "project" "other", b]
  let alpha ← IO.ofExcept (a.getObjVal? "remote")
  let queue ← IO.ofExcept (alpha.getObjVal? "managedWarmQueue")
  let change := fun (role field : String) (value : Json) => do
    let h ← IO.ofExcept (queue.getObjVal? role)
    let updated := queue.setObjVal! role (h.setObjVal! field value)
    return settings #[a.setObjVal! "remote" (alpha.setObjVal! "managedWarmQueue" updated), b]
  let blank ← change "destination" "pool" " "
  let duplicate ← change "evaluator" "resourceLimits" (toJson (#[⟨"cpu", 1⟩, ⟨"cpu", 1⟩] : Array ResourceReservation.Limit))
  for (bad, reason) in [(blank, "distinct named resources"), (duplicate, "distinct named resources"),
      (settings #[a, a], "distinct protected histories"),
      (wrongName, "expected one managed route"), (invalidBudget, "positive readiness budget")] do
    IO.FS.writeFile file bad.compress
    let invalid ← IO.Process.output command
    check (invalid.exitCode != 0 && invalid.stderr.contains reason) s!"missing configuration check: {reason}"
  IO.FS.writeFile file config.compress
  let hide := fun (p : String) => IO.FS.rename (dir / s!"{p}.conf") (dir / s!"{p}.offline")
  let restore := fun (p : String) => IO.FS.rename (dir / s!"{p}.offline") (dir / s!"{p}.conf")
  let request := fun (suffix : String) (trigger : Bool) => do
    let args := if trigger then #["--json", "{\"force\":true,\"triggerId\":\"same\"}"] else #[]
    IO.Process.output {cmd := curl, args := #["-q", "-s", "--max-time", "4", "-w", "\n%{http_code}",
      s!"http://127.0.0.1:{port}/api/v1/{suffix}"] ++ args}
  let expect := fun path (code : String) => do
    let result ← request path (path.endsWith "/trigger")
    let [body, status] := result.stdout.trimAscii.toString.splitOn "\n"
      | throw (IO.userError s!"missing HTTP response for {path}")
    check (result.exitCode == 0 && status == code) s!"unexpected HTTP {status} for {path}: {body}"
    IO.ofExcept (Json.parse body)
  let submit := fun p replay => do
    let result ← expect s!"jobsets/{p}/ci/trigger" "202"
    check ((result.getObjValAs? Bool "replayed").toOption == some replay &&
      (result.getObjValAs? Nat "runId").toOption == some 1) "shared trigger history"
  let checkHolds := fun p (rows : Json) => do
    let answer ← expect s!"jobsets/{p}/ci/operations" "200"
    let ops ← IO.ofExcept (answer.getObjVal? "operations")
    check ((← IO.ofExcept (ops.getObjVal? "realizationHolds")) == rows) "wrong scoped hold count"
  hide "alpha"
  let process ← IO.Process.spawn command
  try
    eventually (do return (← request "ready" false).stdout.endsWith "\n200") "healthy jobset held offline"
    discard <| expect "jobsets/alpha/ci/ready" "503"
    discard <| expect "jobsets/alpha/ci/operations" "503"
    discard <| expect "jobsets/alpha/ci/trigger" "503"
    discard <| expect "jobsets/missing/ci/ready" "404"
    discard <| expect "jobsets/missing/ci/trigger" "404"
    discard <| expect "jobsets" "500"
    discard <| expect "operations" "500"
    submit "beta" false
    checkHolds "beta" (.arr #[.mkObj [("claimant", "19"), ("held", toJson 0)]])
    restore "alpha"
    submit "alpha" false
    checkHolds "alpha" .null
    let ops ← IO.ofExcept ((← expect "operations" "200").getObjVal? "operations")
    check ((← IO.ofExcept (ops.getObjVal? "realizationHolds")) == .null &&
      (← IO.ofExcept (ops.getObjValAs? (Array Json) "jobsets")).size == 2) "invalid combined observation"
    let client := (⟨"evaluation", dir / "alpha.conf"⟩ : Sql.Postgres.ServiceTarget).connection psql
    blocked client do
      discard <| expect "jobsets/alpha/ci/ready" "503"
      discard <| expect "ready" "200"
      discard <| expect "jobsets/beta/ci/ready" "200"
      submit "beta" true
      check ((← client.transaction "SELECT count(*) FROM pg_locks
        WHERE relation = 'hydra_jobset_run_registry.runs'::regclass AND NOT granted" true) == "1")
        "blocked probes were duplicated or never reached the locked provider"
    submit "alpha" true
    hide "alpha"
    hide "beta"
    discard <| expect "ready" "503"
    restore "alpha"
    restore "beta"
    discard <| expect "ready" "200"
    discard <| expect "jobsets" "200"
    IO.println "Independent managed jobsets survived cold, blocked and unavailable registration histories"
  finally
    if (← process.tryWait).isNone then process.kill
    discard process.wait
