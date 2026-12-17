import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraWeb.Jobsets.Durable
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Group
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
private def poll (exe file : String) (ledger : Sql.Postgres.Transaction) (state : System.FilePath) : IO Unit := do
  let revision := ledger "SELECT revision FROM hydra_resource_reserved.trigger_cursor" true
  let some before := (← revision).toNat? | throw (IO.userError "missing grouped cursor")
  let process ← IO.Process.spawn {
    cmd := exe, cwd := some state, args := #["--poll-roster", file],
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

private def unusedPort : IO UInt16 := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    return (← socket.getSockName).port
  finally socket.close

private def listen (evaluator : String) (config : Json) (id : JournalAuthority.Id)
    (state : System.FilePath) (port : UInt16) (body : Hydra.Evaluator.Grpc.Endpoint → IO α) : IO α := do
  IO.FS.createDir state
  let file := state / "evaluator.json"
  IO.FS.writeFile file (config.setObjVal! "prelaunchAuthority" (toJson id.val)).compress
  let address : Hydra.Evaluator.Grpc.Endpoint := ⟨"127.0.0.1", port, 5000⟩
  let child ← IO.Process.spawn {
    cmd := evaluator, cwd := some state,
    args := #["--serve-postgres", file.toString, s!"127.0.0.1:{port}"],
    env := #[("HYDRA_EVALUATOR_SQLITE", none)]}
  try
    for _ in [:200] do
      if (← child.tryWait).isSome then throw (IO.userError "evaluator exited before readiness")
      if let .ok .unknown ← ((Hydra.Evaluator.Grpc.readerAtAuthority address id).reader.readPage
          ⟨101, 0⟩ 0 1).toBaseIO then
        return ← body address
      IO.sleep 40
    throw (IO.userError "evaluator did not reopen the protected journal")
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

private def openPage (address : Hydra.Evaluator.Grpc.Endpoint) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) : IO (ByteArray × ByteArray) := do
  let reader := (Hydra.Evaluator.Grpc.readerAtAuthority address id).reader
  for _ in [:200] do
    if let .page page ← reader.readPage attempt 0 2 then
      if let #[row] := page.reports then
        check (page.attempt == attempt && page.start == 0 && row.ordinal == 0 && page.terminal.isNone)
          "expected exactly the first unsealed report"
        return (page.source, row.report)
    IO.sleep 50
  throw (IO.userError "missing retained open report")

def main (args : List String) : IO Unit := do
  let [psql, services, setup, exe, dir, evaluator, producer] := args
    | throw (IO.userError "expected psql services setup reconciler directory evaluator producer")
  let directory := System.FilePath.mk dir
  IO.FS.createDirAll directory
  let file := (directory / "visit.json").toString
  let release := directory / "release.nix"
  let profile : Profiles.Profile := {key := "source", source := release.toString}
  let journal := Json.mkObj [("service", "journal"), ("serviceFile", toJson services), ("epoch", toJson 0)]
  let evaluatorConfig := Json.mkObj [("postgresJournal", journal), ("psql", toJson psql),
    ("iets", toJson producer), ("profiles", toJson #[profile])]
  IO.FS.writeFile file evaluatorConfig.compress
  let raw ← IO.Process.run {
    cmd := evaluator, args := #["--provision-journal", file],
    env := #[("HYDRA_EVALUATOR_SQLITE", none)]}
  let id ← IO.ofExcept (JournalAuthority.parse raw.trimAscii.toString)
  let port ← unusedPort
  let serviceTarget := fun name => (⟨name, services⟩ : Sql.Postgres.ServiceTarget)
  let src := serviceTarget "source"
  let ledger := serviceTarget "ledger"
  let managed := serviceTarget "managed"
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
  let turn := fun (state : System.FilePath) (address : Hydra.Evaluator.Grpc.Endpoint) => do
    let client := (state / "poll.json").toString
    let policy := receipt.setObjVal! "port" (toJson address.port.toNat)
    IO.FS.writeFile client (policy.setObjVal! "interval" (toJson 60000)).compress
    poll exe client (ledger.connection psql).transaction state
    pure client
  let initial := directory / "first"
  let (held, page, nextPort) ← try
    listen evaluator evaluatorConfig id initial port fun address => do
      discard <| turn initial address
      let held ← store.authority.held
      check (held.size == 1 && (← inventory).isEmpty) "expected one evaluation and no selected child"
      IO.FS.writeFile (directory / "release.nix.report") "ready"
      let page ← openPage address id trigger.attempt
      return (held, page, ← unusedPort)
  finally
    -- Release the test producer after its listener has stopped. There is
    -- no surviving command owner to publish a terminal marker.
    IO.FS.writeFile (directory / "release.nix.report") "ready"
    IO.FS.writeFile release "ready"
  let replacement := directory / "replacement"
  let (item, key) ← listen evaluator evaluatorConfig id replacement nextPort fun address => do
    check (decide ((← openPage address id trigger.attempt) = page))
      "listener replacement changed the attempt, producer binding or open report"
    let client ← turn replacement address
    let #[(item, key)] ← inventory | throw (IO.userError "expected one selected child")
    let observed ← NamedRealizationConsumer.Postgres.ManagedObservation.observe (tx · true) d
      c.wireHistory c.scope rule item key
    check (observed.winner.isNone && observed.discovery.offers.map (·.claimant) == #[19, 20])
      "expected both alternatives in order before assignment"
    run #[client, "ready"] "transferred\n"
    check (decide ((← store.authority.held) = held) && (← IO.FS.readFile launches) == "started\n" &&
        (← ((serviceTarget "journal").connection psql).transaction
          "SELECT count(*) FROM hydra_evaluation_journal.attempts" true) == "1" &&
        decide ((← openPage address id trigger.attempt) = page))
      "replay changed the evaluation hold or launched twice"
    pure (item, key)
  IO.FS.writeFile file (changed "rule" foreignRule).compress
  check ((← invoke #["--recover-selection", file, "ready"]).exitCode != 0) "crossed group recovered"
  run #["--recover-selection", path, "ready"] "recovered\n"
  check (decide ((← inventory) = #[(item, key)])) "changed selected child on offline recovery"
  -- Both listeners are gone. Reopen the gateway's read adapters from
  -- the original configuration without using the producer or a journal path.
  let scope := (toJson ("demo", "ci")).compress
  let evaluatorHistory ← c.evaluator.open psql #[scope] .ordinary
  let destinationHistory ← c.destination.open psql #[] .managedWarm
  let link : ManagedWarm.GroupLink := ⟨
    ⟨fun sql _ => evaluatorHistory.source sql, fun sql _ => evaluatorHistory.ledger sql, evaluatorHistory.config⟩,
    ⟨fun sql _ => destinationHistory.ledger sql, fun sql _ => destinationHistory.ledger sql, destinationHistory.config⟩,
    ⟨c.wireHistory, c.scope⟩, rule⟩
  let inspect := ScheduledObservation.inspectGroup link (NamedPlacement.encodeOffer d.limits)
    scope "ready".toUTF8 placement
  let .error _ ← (inspect (← JournalAuthority.fresh)).toBaseIO
    | throw (IO.userError "accepted a foreign evaluator journal on replacement")
  let some (parent, some child) ← inspect id | throw (IO.userError "missing offline grouped selection")
  check (parent.assignment == 0 && parent.authority == id.val &&
      parent.call.key.request == trigger.attempt.invocation &&
      parent.call.key.generation == trigger.attempt.number && decide (child = (item, key)))
    "offline inspection changed the evaluator grant or selected child"
  IO.println "Grouped setup and roster transferred one ordered child and recovered offline"
