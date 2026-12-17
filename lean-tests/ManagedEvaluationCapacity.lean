import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraWeb.Jobsets.Durable
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraSqlPostgres.Service

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Evaluator Std.Async Std.Net
open NamedEvaluationMaterialization.Postgres

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private structure Producer where
  file : System.FilePath
  authority : JournalAuthority.Id
  port : UInt16

private def provision (evaluator psql producer : String) (dir : System.FilePath)
    (target : Sql.Postgres.ServiceTarget) (profile : Profiles.Profile) : IO Producer := do
  let socket ← TCP.Socket.Server.mk
  let port ← try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    pure (← socket.getSockName).port
  finally socket.close
  let file := dir / (target.service ++ ".json")
  let settings := Json.mkObj [("profiles", toJson #[profile]), ("iets", toJson producer),
    ("psql", toJson psql), ("postgresJournal", (toJson target).setObjVal! "epoch" (toJson 0))]
  IO.FS.writeFile file settings.compress
  let id ← IO.Process.run {cmd := evaluator, args := #["--provision-journal", file.toString]}
  let authority ← IO.ofExcept (JournalAuthority.parse id.trimAscii.toString)
  IO.FS.writeFile file (settings.setObjVal! "prelaunchAuthority" (toJson authority.val)).compress
  return ⟨file, authority, port⟩

private def withProducer (evaluator : String) (p : Producer) (use : IO Unit) : IO Unit := do
  let address : Hydra.Evaluator.Grpc.Endpoint := ⟨"127.0.0.1", p.port, 5000⟩
  let child ← IO.Process.spawn {
    cmd := evaluator,
    args := #["--serve-postgres", p.file.toString, s!"127.0.0.1:{p.port}"]}
  try
    for _ in [:100] do
      if (← child.tryWait).isSome then throw (IO.userError "evaluator exited before readiness")
      if (← Hydra.Evaluator.Grpc.readPageAtAuthority address p.authority ⟨101, 0⟩ 0 1).isOk then
        return ← use
      IO.sleep 40
    throw (IO.userError "evaluator readiness timeout")
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

private def run (overlap grouped : Bool) (psql services setup exe evaluator producer : String)
    (directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let service := fun name => (⟨name, services⟩ : Sql.Postgres.ServiceTarget)
  let sql := fun name query => ((service name).connection psql).transaction query true
  let release := directory / "release.nix"
  let profile : Profiles.Profile := {key := "source", source := release.toString}
  let old ← provision evaluator psql producer directory (service "original") profile
  let next ← provision evaluator psql producer directory (service "successor") profile
  let cpu : ResourceReservation.Charge := ⟨"cpu", 1⟩
  let demand := if overlap then #[cpu, ⟨"io", 2⟩] else #[cpu]
  let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, demand⟩
  let rule : NamedEvaluationMaterialization.Rule :=
    { authority := old.authority.val, profile := profile.key, name := ["later"], output := "out"
      originStore := "local", placements := #[⟨"early", "builder", 81, 19, "ci", "local", #[cpu]⟩] }
  let rule := if grouped then
    {rule with placements := rule.placements.push ⟨"second", "other", 82, 20, "ci", "local", #[cpu]⟩} else rule
  let base := Json.mkObj [("source", toJson (service "source")), ("ledger", toJson (service "ledger")),
    ("managed", toJson (service "managed")), ("host", "127.0.0.1"), ("port", toJson old.port.toNat),
    ("evaluationPlacement", toJson placement), ("rule", toJson rule),
    (if grouped then "groupedManaged" else "reserveWhileCold", true),
    ("project", "demo"), ("jobset", "ci")]
  let file := directory / "setup.json"
  let install := fun (json : Json) => do
    IO.FS.writeFile file json.compress
    IO.Process.output {cmd := setup, args := #[file.toString]}
  let limits := fun (ls : Array ResourceReservation.Limit) => toJson ls
  let bounded := base.setObjVal! "evaluationResourceLimits"
  let full := bounded (limits #[⟨"io", 4⟩, ⟨"cpu", 2⟩])
  if overlap && !grouped then
    for bad in [base, bounded .null, bounded (limits #[]), bounded (limits #[⟨"cpu", 2⟩]),
        bounded (limits #[⟨"cpu", 0⟩, ⟨"io", 4⟩]), bounded (limits #[⟨"cpu", 2⟩, ⟨"io", 1⟩]),
        bounded (limits #[⟨"cpu", 2⟩, ⟨"io", 4⟩, ⟨"cpu", 2⟩]),
        bounded (limits #[⟨"cpu", 2⟩, ⟨"io", 9223372036854775808⟩]),
        full.setObjVal! "evaluationPlacement" (toJson {placement with demand := #[cpu, cpu]})] do
      check ((← install bad).exitCode != 0) "invalid evaluator resource policy installed"
  let result ← install (if overlap then full else base)
  check (result.exitCode == 0) result.stderr
  let pins ← IO.ofExcept (Json.parse result.stdout)
  let queue ← IO.ofExcept (pins.getObjVal? "managedWarmQueue")
  let bind := fun key target source ledger => do
    let h ← IO.ofExcept (queue.getObjVal? key)
    return Json.setObjVal! target key ((h.setObjVal! "registry" (toJson (service source))).setObjVal!
      "ledger" (toJson (service ledger)))
  let bound ← bind "evaluator" queue "source" "ledger"
  let bound ← bind "destination" bound "managed" "managed"
  let c : ScheduledConfig.Config ← IO.ofExcept (fromJson? bound)
  let expected := if overlap then limits #[⟨"cpu", 2⟩, ⟨"io", 4⟩] else limits #[⟨"cpu", 1⟩]
  check (toJson c.evaluator.resourceLimits == expected &&
    toJson c.destination.resourceLimits == limits #[⟨"cpu", 1⟩]) "crossed or changed resource limits"
  let endpoint := Json.mkObj [("authority", toJson next.authority.val), ("host", "127.0.0.1"),
    ("port", toJson next.port.toNat), ("maxConcurrent", toJson 1)]
  let ordinary := pins.setObjVal! "managedWarmQueue" bound
  let operator := ordinary.setObjVal! "managedSuccessor" endpoint
  let client := if grouped then operator else operator.setObjVal! "managedSuccessorPolling" "visit"
  let regular := (directory / "ordinary.json").toString
  IO.FS.writeFile regular (if grouped then ordinary else client).compress
  let path := (directory / "coordinator.json").toString
  IO.FS.writeFile path client.compress
  let invoke := fun args => IO.Process.output {cmd := exe, args}
  let command := fun args => IO.Process.run {cmd := exe, args}
  discard <| command #["--install-managed-successors", path]
  discard <| command #["--install-roster", regular]
  if grouped then
    check ((← invoke #["--install-managed-successor-selection", path]).exitCode != 0)
      "grouped replacement selection enabled"
    check ((← invoke #["--visit-roster", path]).exitCode != 0) "ordinary roster accepted replacement route"
  let source ← PostgresJobsetRunRegistry.recoverWith ((service "source").connection psql).transaction
  let job : Hydra.Web.Jobsets.Jobset := {
    project := "demo", name := "ci", source := profile.source
    selections := #[⟨rule.name, rule.output⟩] }
  let service ← Hydra.Web.Jobsets.openDurable #[job] source fun _ => do
    return {profile := profile.key, journalSource := profile.binding producer,
            authority := some old.authority.val, operation := some (← IO.getRandomBytes 32)
            historyEpoch := some (← Hydra.Web.Jobsets.freshEpoch true)}
  let registered := service.withField "evaluationPlacement" (toJson placement) fun json =>
    discard (EvaluationEnrollment.Schedule.decode json)
  let .accepted trigger false ← registered.register ("demo", "ci") "ready" false
    | throw (IO.userError "registration failed")
  let invocation := trigger.attempt.invocation
  let entry := Json.mkObj [("trigger", "ready"), ("request", toJson invocation), ("generation", "0"),
    ("frontier", toJson 1), ("nextAttempt", "1"), ("nextOperation", "9"),
    ("nextToken", toJson ((← IO.getRandomBytes 32).data.map UInt8.toNat))]
  let manifest := Json.mkObj [("action", "reserve-managed-successors"), ("project", "demo"),
    ("jobset", "ci"), ("evaluatorHistory", toJson c.evaluator.ledgerHistory),
    ("destinationHistory", toJson c.destination.ledgerHistory), ("originalAuthority", toJson old.authority.val),
    ("successorAuthority", toJson next.authority.val), ("claimant", "4"), ("operation", "3"),
    ("entries", toJson #[entry])]
  let request := directory / "request.json"
  IO.FS.writeFile request manifest.compress
  let held := sql "ledger" "SELECT string_agg(operation::text || ':' || charges::text, ',' ORDER BY operation)
      FROM hydra_resource_reserved.slot_grants WHERE held"
  let attempts := sql "successor" "SELECT count(*) FROM hydra_evaluation_journal.attempts"
  let transfers := sql "ledger" "SELECT count(*) FROM hydra_resource_reserved.report_successors"
  let charges := if overlap then "{1,2}" else "{1}"
  let original := "3:" ++ charges
  IO.FS.writeFile (directory / "release.nix.report") "ready"
  try
    withProducer evaluator old do
      for _ in [:8] do
        check ((← command #[regular, "ready"]) == "pending\n") "unexpected transfer"
        if (← sql "ledger" "SELECT count(*) FROM hydra_resource_reserved.report_cursor WHERE frontier=1") == "1" then
          break
      check ((← held) == original && (← sql "ledger"
        "SELECT count(*) FROM hydra_resource_reserved.report_rows") == "1") "missing predecessor prefix"
      if grouped then
        check ((← command #["--resume-grouped-successor", path, "ready"]) == "missing\n")
          "unreserved group appeared active"
        let epoch ← IO.Process.run {cmd := evaluator, args := #["--advance-journal-epoch", old.file.toString]}
        let address : Hydra.Evaluator.Grpc.Endpoint := ⟨"127.0.0.1", old.port, 5000⟩
        check (epoch.trimAscii == "1" &&
          !(← Hydra.Evaluator.Grpc.readPageAtAuthority address old.authority trigger.attempt 0 1).isOk)
          "obsolete listener supplied a report"
    IO.FS.removeFile old.file
    withProducer evaluator next do
      let reserve := invoke #["--reserve-managed-successors", path, request.toString]
      let reply ← reserve
      if !overlap then
        check (reply.exitCode != 0 && reply.stdout == s!"invocation {invocation} unconfirmed\n" &&
          (← held) == original && (← attempts) == "0" && (← transfers) == "0")
          "one-unit pool displaced the original hold"
        return
      check (reply.exitCode == 0 && reply.stdout == s!"invocation {invocation} recorded\n" &&
        (← transfers) == "1" && (← attempts) == "0") s!"reservation failed: {reply.stderr}"
      check ((← reserve).exitCode == 0) "exact reservation replay failed"
      if grouped then
        let alt := (directory / "crossed.json").toString
        let placements := rule.placements
        let some second := placements[1]? | throw (IO.userError "missing second placement")
        for changed in [placements.reverse, placements.set! 1 {second with operation := 83},
            placements.take 1] do
          let crossed := bound.setObjVal! "rule" (toJson {rule with placements := changed})
          IO.FS.writeFile alt (client.setObjVal! "managedWarmQueue" crossed).compress
          check ((← invoke #["--resume-grouped-successor", alt, "ready"]).exitCode != 0)
            "crossed group policy confirmed"
        IO.FS.writeFile alt (client.setObjVal! "managedSuccessor"
          (endpoint.setObjVal! "authority" (toJson (← JournalAuthority.fresh).val))).compress
        let conflict ← invoke #["--resume-grouped-successor", alt, "ready"]
        check (conflict.exitCode != 0 && conflict.stderr.contains "crossed successor grant")
          s!"crossed authority returned absence: {conflict.stderr}"
        IO.FS.writeFile alt (client.setObjVal! "managedSuccessor"
          (endpoint.setObjVal! "authority" (toJson old.authority.val))).compress
        check ((← invoke #["--resume-grouped-successor", alt, "ready"]).exitCode != 0 &&
          (← invoke #["--resume-grouped-successor", path, "other"]).exitCode != 0 &&
          (← invoke #[regular, "ready"]).exitCode != 0 && (← attempts) == "0")
          "crossed recovery, stale coordinator or premature Start"
        IO.FS.writeFile request (manifest.setObjVal! "action" "visit-managed-successors").compress
        let reply ← command #["--visit-managed-successors", path, request.toString]
        check (reply.contains "deferred" || reply.contains "matched") "group visit refused"
      IO.FS.removeFile request
      let fresh := directory / "fresh"
      IO.FS.createDir fresh
      let restored := (fresh / "config.json").toString
      IO.FS.rename path restored
      let resume := if grouped then #["--resume-grouped-successor", restored, "ready"]
        else #["--visit-roster", restored]
      for _ in [:8] do
        let visit ← command resume
        if visit.contains "matched" then break
        IO.sleep 100
      let again ← command resume
      let message := if grouped then "matched\n" else s!"successor prefix matched\ninvocation {invocation} advanced\npending\n"
      check (again == message &&
        (← sql "ledger" "SELECT count(*) FROM hydra_resource_reserved.report_cursor WHERE frontier=1") == "1" &&
        (← attempts) == "1" && (← held) == original ++ ",9:" ++ charges && (← transfers) == "1")
        s!"fresh process did not confirm both charges and one replacement: {again}"
    check ((← sql "managed" "SELECT count(*) FROM hydra_realization_registration.bindings") == "0")
      "reservation or prefix comparison selected a child"
  finally
    IO.FS.writeFile release "done"

def main (args : List String) : IO Unit := do
  let [psql, setup, exe, evaluator, producer, dir] := args
    | throw (IO.userError "expected psql setup reconciler evaluator producer directory")
  for (mode, overlap) in [("single", false), ("overlap", true), ("grouped", true)] do
    run overlap (mode == "grouped") psql (dir ++ "/" ++ mode ++ ".conf") setup exe evaluator producer (System.FilePath.mk dir / mode)
  IO.println "Installed limits preserved the open evaluator and bounded explicit overlap"
