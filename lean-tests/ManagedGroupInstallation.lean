import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluationSQLite.JournalAuthority
import HydraWeb.Jobsets.Durable
import HydraElasticityPostgres.Managed
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Evaluator RemoteEvaluationWork Std.Async Std.Net
open NamedEvaluationMaterialization.Postgres PostgresAdmission.Identity

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

-- Interrupt a live coordinator only after its protected comparison.
-- The caller checks effects separately, since a failed visit can also advance.
private def poll (exe file : String) (ledger : Sql.Postgres.Transaction) : IO Unit := do
  let revision := ledger "SELECT revision FROM hydra_resource_reserved.trigger_cursor" true
  let some before := (← revision).toNat? | throw (IO.userError "missing grouped cursor")
  let process ← IO.Process.spawn {
    cmd := exe, args := #["--poll-roster", file],
    stdout := .piped, stderr := .piped }
  let live ← try
    for _ in [:300] do
      if (← revision) != toString before || (← process.tryWait).isSome then break
      IO.sleep 100
    pure ((← revision) == toString (before + 1) && (← process.tryWait).isNone)
  finally
    if (← process.tryWait).isNone then process.kill
  let status ← process.wait
  let output ← process.stdout.readToEnd
  let errors ← process.stderr.readToEnd
  let after ← revision
  check (live && status != 0 && after == toString (before + 1) && errors.isEmpty)
    s!"group poll {before} -> {after}, live {live}, exit {status}: {output} {errors}"

def main (args : List String) : IO Unit := do
  let [psql, services, setup, exe, dir, sqlite, evaluator, producer] := args
    | throw (IO.userError "expected psql services setup reconciler directory sqlite evaluator producer")
  let directory := System.FilePath.mk dir
  IO.FS.createDirAll directory
  let file := (directory / "visit.json").toString
  let release := directory / "release.nix"
  let journal := directory / "journal.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite journal
  let profile : Profiles.Profile := {key := "source", source := release.toString}
  let socket ← TCP.Socket.Server.mk
  let port ← try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    pure (← socket.getSockName).port
  finally socket.close
  let address : Hydra.Evaluator.Grpc.Endpoint := ⟨"127.0.0.1", port, 5000⟩
  let service := fun name => (⟨name, services⟩ : Sql.Postgres.ServiceTarget)
  let src := service "source"
  let ledger := service "ledger"
  let managed := service "managed"
  let tx := (managed.connection psql).transaction
  let one : Array ResourceReservation.Charge := #[⟨"cpu", 1⟩]
  let first : NamedPlacement := ⟨"early", "builder", 81, 19, "ci", "local", one⟩
  let other : NamedPlacement := ⟨"alternative", "alternate", 82, 20, "ci", "local", one⟩
  let rule : NamedEvaluationMaterialization.Rule :=
    { authority := id.val, profile := profile.key, name := ["early"], output := "out"
      originStore := "local", placements := #[first, other] }
  let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, one⟩
  let config := Json.mkObj [("source", toJson src), ("ledger", toJson ledger),
    ("managed", toJson managed), ("host", "127.0.0.1"), ("port", toJson port.toNat),
    ("evaluationPlacement", toJson placement), ("rule", toJson rule), ("groupedManaged", true),
    ("project", "demo"), ("jobset", "ci")]
  let provision := fun (input : Json) => do
    IO.FS.writeFile file input.compress
    IO.Process.output {cmd := setup, args := #[file]}
  let replace := fun offers => toJson {rule with placements := offers}
  for bad in [config.setObjVal! "issue" .null, config.setObjVal! "controllerTerm" .null,
      config.setObjVal! "realizationEligibility" (.mkObj []), config.setObjVal! "controlledIntake" true,
      config.setObjVal! "reserveWhileCold" true, config.setObjVal! "groupedManaged" false,
      config.setObjVal! "groupedManaged" "true", config.setObjVal! "rule" (replace #[first]),
      config.setObjVal! "rule" (replace #[first, other, first]),
      config.setObjVal! "rule" (replace #[first, { other with claimant := 19 }]),
      config.setObjVal! "rule" (replace #[first, { other with demand := #[] }]),
      config.setObjVal! "managed" (toJson src)] do
    check ((← provision bad).exitCode != 0) "invalid or mixed group installed"
  -- Success requires all three databases to remain fresh after the refusals.
  let installed ← provision config
  check (installed.exitCode == 0) installed.stderr
  let receipt ← IO.ofExcept (Json.parse installed.stdout)
  let path := (directory / "receipt.json").toString
  IO.FS.writeFile path receipt.compress
  let queue ← IO.ofExcept (receipt.getObjVal? "managedWarmQueue")
  let c : ScheduledConfig.Config ← IO.ofExcept (fromJson? queue)
  check ((← IO.ofExcept (receipt.getObjValAs? Bool "groupedManaged")) &&
    toJson c.rule == toJson rule && toJson c.evaluationPlacement == toJson placement &&
    toJson c.evaluator.registry == toJson src && toJson c.evaluator.ledger == toJson ledger &&
    toJson c.destination.registry == toJson managed && toJson c.destination.ledger == toJson managed)
    "setup did not preserve rule, order or services"
  let fleet : WarmPool.Postgres.Config :=
    ⟨c.destination.ledgerHistory, c.wireHistory, c.destination.pool, c.destination.resourceLimits, c.scope, #[19, 20]⟩
  for who in fleet.claimants do
    let pool ← WarmPool.Postgres.Managed.reopen tx fleet who
    check ((← pool.store.held).isEmpty && (← WarmPool.Postgres.Managed.admitted tx fleet who).isNone)
      "fresh worker already admitted or charged"
  let invoke := fun args => IO.Process.output {cmd := exe, args}
  let run := fun args expected => do
    let result ← invoke args
    check (result.exitCode == 0 && result.stdout == expected) s!"{args}: {result.stderr} {result.stdout}"
  check ((← invoke #["--visit-roster", path]).exitCode != 0) "group scan installed a missing cursor"
  let installedRoster ← invoke #["--install-roster", path]
  check (installedRoster.exitCode == 0) installedRoster.stderr
  run #["--visit-roster", path] "empty\n"
  let source ← PostgresJobsetRunRegistry.recoverWith (src.connection psql).transaction
  let job : Hydra.Web.Jobsets.Jobset := {
    project := "demo", name := "ci", source := profile.source
    selections := #[⟨rule.name, rule.output⟩] }
  let service ← Hydra.Web.Jobsets.openDurable #[job] source fun _ => do
    return {profile := profile.key, journalSource := profile.binding producer,
            authority := some id.val, operation := some (← IO.getRandomBytes 32)
            historyEpoch := some (← Hydra.Web.Jobsets.freshEpoch true)}
  let registered := service.withField "evaluationPlacement" (toJson placement) fun json =>
    discard (EvaluationEnrollment.Schedule.decode json)
  let .accepted trigger false ← registered.register ("demo", "ci") "ready" false
    | throw (IO.userError "registration failed")
  let changed := fun key v => receipt.setObjVal! "managedWarmQueue" (queue.setObjVal! key v)
  let dest ← IO.ofExcept (queue.getObjVal? "destination")
  let singleton := (changed "rule" (replace #[first])).setObjVal! "groupedManaged" false
  let crossed := "hydra-journal-v1:" ++ String.ofList (List.replicate 64 'd')
  let foreignRule := replace #[first, { other with operation := 95 }]
  for invalid in [singleton, receipt.setObjVal! "groupedManaged" false, receipt.setObjVal! "jobset" "other",
      receipt.setObjVal! "managedSuccessorPolling" "visit", changed "rule" (replace #[other, first]),
      changed "rule" (toJson {rule with authority := crossed}),
      changed "destination" (dest.setObjVal! "ledgerHistory" (toJson c.evaluator.ledgerHistory)),
      changed "rule" foreignRule, changed "wireHistory" (toJson c.scope),
      changed "evaluationPlacement" (toJson {placement with operation := 5}),
      changed "destination" (dest.setObjVal! "registry" (toJson src)),
      changed "destination" (dest.setObjVal! "admissionPolicy" .null)] do
    IO.FS.writeFile file invalid.compress
    check ((← invoke #[file, "ready"]).exitCode != 0) "crossed grouped trigger"
  let store ← ResourceReservedPostgres.openWith (ledger.connection psql).transaction
    c.evaluator.pool c.evaluator.resourceLimits
  check (← store.authority.held).isEmpty "invalid request obtained evaluator grant"
  let d := (← c.destination.open psql #[] .managedWarm).config
  let inventory := PostgresRealizationRegistration.byAttemptUsing (read tx d) trigger.attempt
  let launches := directory / "release.nix.starts"
  IO.FS.writeFile launches ""
  let journalRows := fun sql => do
    let rows ← IO.Process.run {cmd := sqlite, args := #["-readonly", "-cmd", ".timeout 5000",
      journal.toString, sql]}
    return rows.trimAscii.toString
  let config := directory / "evaluator.json"
  IO.FS.writeFile config (Json.mkObj [("journal", toJson journal), ("sqlite", toJson sqlite),
    ("iets", toJson producer), ("profiles", toJson #[profile]), ("prelaunchAuthority", toJson id.val)]).compress
  let child ← IO.Process.spawn {cmd := evaluator, args := #[config.toString, s!"127.0.0.1:{port}"]}
  let (item, key) ← try
    for _ in [:100] do
      if (← child.tryWait).isSome then throw (IO.userError "evaluator exited before readiness")
      if (← Hydra.Evaluator.Grpc.readPageAtAuthority address id ⟨101, 0⟩ 0 1).isOk then break
      IO.sleep 40
    IO.FS.writeFile file (receipt.setObjVal! "interval" (toJson 60000)).compress
    let turn := poll exe file (ledger.connection psql).transaction
    turn
    let held ← store.authority.held
    check (held.size == 1 && (← inventory).isEmpty) "expected one evaluation and no selected child"
    IO.FS.writeFile (directory / "release.nix.report") "ready"
    let report := journalRows s!"SELECT count(*) FROM hydra_eval_reports
      JOIN hydra_eval_attempts USING(invocation,number)
      WHERE invocation='{trigger.attempt.invocation}' AND number='0' AND ordinal='0' AND outcome IS NULL"
    for _ in [:200] do
      if (← report) == "1" then break
      IO.sleep 50
    check ((← report) == "1") "first coordinator did not start the retained report producer"
    turn
    let #[(item, key)] ← inventory | throw (IO.userError "expected one selected child")
    let observed ← NamedRealizationConsumer.Postgres.ManagedObservation.observe (tx · true) d
      c.wireHistory c.scope rule item key
    check (observed.winner.isNone && observed.discovery.offers.map (·.claimant) == #[19, 20])
      "expected both alternatives in order before assignment"
    run #[path, "ready"] "transferred\n"
    check (decide ((← store.authority.held) = held) && (← IO.FS.readFile launches) == "started\n" &&
        (← journalRows "SELECT count(*) FROM hydra_eval_attempts") == "1")
      "replay changed the evaluation hold or launched twice"
    pure (item, key)
  finally
    IO.FS.writeFile (directory / "release.nix.report") "ready"
    IO.FS.writeFile release "ready"
    if (← child.tryWait).isNone then child.kill
    discard child.wait
  IO.FS.writeFile file (changed "rule" foreignRule).compress
  check ((← invoke #["--recover-selection", file, "ready"]).exitCode != 0) "crossed group recovered"
  run #["--recover-selection", path, "ready"] "recovered\n"
  check (decide ((← inventory) = #[(item, key)])) "changed selected child on offline recovery"
  IO.println "Grouped setup and roster transferred one ordered child and recovered offline"
