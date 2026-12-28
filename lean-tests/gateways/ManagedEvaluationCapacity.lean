import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraWeb.Jobsets.Durable
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraSqlPostgres.Service
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
import HydraTestSupport.Assertions

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Evaluator Std.Async Std.Net
open NamedEvaluationMaterialization.Postgres
open Hydra.TestSupport (check)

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

private def scope := (toJson ("demo", "ci")).compress

private def groupLink (psql : String) (c : ScheduledConfig.Config) : IO ManagedWarm.GroupLink := do
  let e ← c.evaluator.open psql #[scope] .ordinary
  let d ← c.destination.open psql #[] .managedWarm
  let writer := (c.destination.ledger.connection psql).transaction
  return ⟨⟨(c.evaluator.registry.connection psql).transaction,
    (c.evaluator.ledger.connection psql).transaction, e.config⟩,
    ⟨writer, writer, d.config⟩, ⟨c.wireHistory, c.scope⟩, c.rule⟩

private def transfer (link : ManagedWarm.GroupLink) (placement : EvaluationEnrollment.Placement)
    (id : JournalAuthority.Id) : IO Successor.Discovery := do
  let old ← IO.ofExcept (JournalAuthority.parse link.rule.authority)
  let some found ← Successor.discover link scope placement old id "ready".toUTF8
    | throw (IO.userError "missing grouped transfer")
  check (found.active && found.receipt.original.assignment == 0 &&
    found.receipt.successor.operation == 9 && found.decision.receipt == some (.recorded (.granted 1)))
    "changed grouped successor grant"
  return found

private def selectChild (link : ManagedWarm.GroupLink) (placement : EvaluationEnrollment.Placement)
    (next : Producer) (select : IO String) : IO Unit := do
  let d ← transfer link placement next.authority
  let render := NamedPlacement.encodeOffer link.destination.config.limits
  let address : Hydra.Evaluator.Grpc.Endpoint := ⟨"127.0.0.1", next.port, 5000⟩
  let route := RemoteEvaluationWork.Protected.grpc next.authority placement.claimant address
  let accept := fun l => Successor.Selection.acceptGroup l render d.intent route ⟨d.receipt.successor, 1⟩
  let e := link.evaluator
  let flip := {link with rule.placements := link.rule.placements.reverse}
  let tickets := e.writer "SELECT count(*) FROM hydra_resource_reserved.successor_selection" true
  check ((← (accept flip).toBaseIO).toOption.isNone && (← tickets) == "0") "accepted a reordered policy"
  check ((← select) == "accepted\n" && (← tickets) == "1") "command failed to accept first ticket"
  let interrupt : Sql.Postgres.Transaction := fun sql ro => do
    let answer ← e.writer sql ro
    if sql.contains "INSERT INTO hydra_resource_reserved.successor_selection" then
      throw (IO.userError "lost grouped ticket reply")
    return answer
  let .error (.userError "lost grouped ticket reply") ←
      (accept {link with evaluator.writer := interrupt}).toBaseIO
    | throw (IO.userError "missing successor continuation")
  check ((← select) == "accepted\n") "ticket replay failed"
  check ((← tickets) == "1") "expected one accepted successor selection"

-- Exercise the observer with every SQL connection restricted to reads.
private def readGroup (link : ManagedWarm.GroupLink) (placement : EvaluationEnrollment.Placement)
    (id : JournalAuthority.Id) (hide : Option String := none) := do
  let read := fun (tx : Sql.Postgres.Transaction) => fun (sql : String) (ro : Bool) => do
    unless ro do throw (IO.userError "write attempted by grouped observer")
    let query := match hide with
      | none => sql
      | some name =>
        let table := "hydra_resource_reserved." ++ name
        sql.replace table s!"(SELECT * FROM {table} WHERE false)"
    tx ("SET LOCAL ROLE successor_reader; " ++ query) true
  let e := link.evaluator
  let dest := link.destination
  let pinned := {link with
    evaluator := {e with source := read e.source, writer := read e.writer}
    destination := {dest with source := read dest.source, writer := read dest.writer}}
  let old ← IO.ofExcept (JournalAuthority.parse link.rule.authority)
  Successor.Observation.inspectGroup pinned (NamedPlacement.encodeOffer dest.config.limits)
    scope "ready".toUTF8 placement old id

-- Run without a listener on either authority. The second pass reopens
-- every provider after PostgreSQL itself has restarted.
private def repairChild (psql exe : String) (dir : System.FilePath) (restart : Bool) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "fresh" / "config.json")))
  let c : ScheduledConfig.Config ← IO.ofExcept (json.getObjValAs? _ "managedWarmQueue")
  let peer ← IO.ofExcept (json.getObjVal? "managedSuccessor")
  let id ← IO.ofExcept (peer.getObjValAs? String "authority" >>= JournalAuthority.parse)
  let link ← groupLink psql c
  let d ← transfer link c.evaluationPlacement id
  let render := NamedPlacement.encodeOffer link.destination.config.limits
  let repair := fun l target => Successor.Selection.repairGroup l render d.intent target
    c.evaluationPlacement.claimant
  let repairCommand := IO.Process.run {
    cmd := exe,
    args := #["--repair-grouped-successor", (dir / "fresh" / "config.json").toString, "ready"]}
  let e := link.evaluator.writer
  let dest := link.destination.writer
  let children := dest "SELECT count(*) FROM hydra_realization_registration.bindings" true
  let delivered := e "SELECT child FROM hydra_resource_reserved.successor_delivery" true
  -- The evaluator checks its original enrollment under a row lock.
  -- No new delivery receipt or destination write is needed on replay.
  let ledger : Sql.Postgres.Transaction := fun sql ro => do
    if sql.contains "INSERT INTO" then throw (IO.userError "unexpected delivery write")
    e sql ro
  let checked := {link with evaluator.writer := ledger, destination.writer := fun sql _ => dest sql true}
  if !restart then
    check ((← (repair link d.intent.original).toBaseIO).toOption.isNone &&
      (← (repair link (← JournalAuthority.fresh)).toBaseIO).toOption.isNone &&
      (← (repair {link with rule.placements := c.rule.placements.reverse} id).toBaseIO).toOption.isNone &&
      (← children) == "0") "crossed recovery registered a child"
    let interrupt : Sql.Postgres.Transaction := fun sql ro => do
      if sql.contains "DO $enroll$" then throw (IO.userError "before enrollment")
      dest sql ro
    let .error (.userError "before enrollment") ←
        (repair {link with destination.writer := interrupt} id).toBaseIO
      | throw (IO.userError "missed registration cut")
    check ((← children) == "1" && (← delivered).isEmpty) "registration sealed delivery"
    let result ← repairCommand
    let child ← delivered
    check (!child.isEmpty && result == s!"repaired {child} 0\n") "command missed interrupted delivery"
  else
    discard <| e "DO $r$ BEGIN
      IF NOT EXISTS (SELECT FROM pg_roles WHERE rolname='successor_reader') THEN
        CREATE ROLE successor_reader NOLOGIN;
      END IF;
      END $r$" false
    for (tx, schemas) in [(link.evaluator.source, "hydra_jobset_run_registry, hydra_realization_registration"),
        (e, "hydra_resource_reserved, hydra_grant_proposals"),
        (dest, "hydra_resource_reserved, hydra_grant_proposals, hydra_realization_registration,
          hydra_jobset_run_registry")] do
      discard <| tx s!"GRANT USAGE ON SCHEMA {schemas} TO successor_reader;
        GRANT SELECT ON ALL TABLES IN SCHEMA {schemas} TO successor_reader" false
    let denied ← (e "SET LOCAL ROLE successor_reader;
      UPDATE hydra_resource_reserved.pool SET singleton=singleton WHERE false" false).toBaseIO
    check denied.toOption.isNone "successor reader could write the evaluator ledger"
    for bad in [readGroup link c.evaluationPlacement (← JournalAuthority.fresh),
        readGroup {link with rule.placements := link.rule.placements.reverse} c.evaluationPlacement id,
        readGroup {link with rule.placements := link.rule.placements.take 1} c.evaluationPlacement id] do
      check (← bad.toBaseIO).toOption.isNone "crossed grouped observation"
    for (table, reason) in [("report_successors", "missing grouped successor transfer"),
        ("successor_selection", "invalid grouped successor ticket"),
        ("report_rows", "missing or changed successor ticket")] do
      let .error (.userError why) ← (readGroup link c.evaluationPlacement id (some table)).toBaseIO
        | throw (IO.userError s!"incomplete history accepted without {table}")
      check (why == reason) s!"unexpected failure hiding {table}: {why}"
    let some (p, none) ← readGroup link c.evaluationPlacement id (some "successor_delivery")
      | throw (IO.userError "child visible without a delivery")
    check (p.assignment == 1 && p.authority == id.val) "reverted to predecessor after lost delivery"
    -- Leave the actual immutable enrollment intact. Present a missing
    -- second alternative in this isolated PostgreSQL fixture only.
    discard <| dest "ALTER TABLE hydra_resource_reserved.proposal_enrollment RENAME TO saved;
      CREATE VIEW hydra_resource_reserved.proposal_enrollment AS
        SELECT * FROM hydra_resource_reserved.saved WHERE operation <> 82;
      GRANT SELECT ON hydra_resource_reserved.proposal_enrollment TO successor_reader" false
    try
      check (← (readGroup link c.evaluationPlacement id).toBaseIO).toOption.isNone
        "observer collapsed a partial group"
      check (← (repair checked id).toBaseIO).toOption.isNone "delivery masked a missing alternative"
    finally
      discard <| dest "DROP VIEW hydra_resource_reserved.proposal_enrollment;
        ALTER TABLE hydra_resource_reserved.saved RENAME TO proposal_enrollment" false
  let (item, key) ← repair (if restart then checked else link) id
  if restart then
    let some (p, some (observed, child)) ← readGroup link c.evaluationPlacement id
      | throw (IO.userError "missing observed grouped child")
    check (p.assignment == 1 && p.authority == id.val && p.operation == d.receipt.successor.operation &&
      p.attempt == d.producer.attempt && p.source == d.producer.source &&
      decide (observed = item) && decide (child = key)) "changed grouped producer or logical child"
  let text ← e "SELECT encode(ticket,'hex') FROM hydra_resource_reserved.successor_selection" true
  let some bytes := Sql.decodeBlob text | throw (IO.userError "missing ticket")
  let saved ← IO.ofExcept (Successor.Selection.decode link render d.intent.trigger d.receipt.original bytes)
  let observation ← NamedRealizationConsumer.Postgres.ManagedObservation.observe
    (dest · true) link.destination.config c.wireHistory c.scope c.rule item key
  let offers := Array.ofFn fun i => ((observation.inputs i).call.operation, (observation.inputs i).call.request.claimant)
  check (decide (item = saved.selection.registered) && item.ordinal == 1 &&
    item.origin.attempt == d.intent.trigger.run.attempt && saved.selection.producer.origin.attempt == d.producer.attempt &&
    item.evidence == saved.selection.producer.evidence && offers == #[(81, 19), (82, 20)] &&
    (← children) == "1" && (← delivered) == toString key.request &&
    (← dest "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants" true) == "0" &&
    (← e "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants" true) == "2")
    "lost original, successor attribution or complete alternatives"
  check ((← repairCommand) == s!"repaired {key.request} {key.generation}\n" && (← children) == "1")
    "command failed to recover the same logical child"
  let proof := (toJson (text, key.request, key.generation)).compress
  if restart then
    check ((← IO.FS.readFile (dir / "expected")) == proof) "restart changed grouped delivery"
    IO.println "Recovered one child with the same grouped assignment-one ticket after PostgreSQL restart"
  else IO.FS.writeFile (dir / "expected") proof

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
  let client := if grouped then operator else operator.setObjVal! "managedSuccessorPolicy"
    (Json.mkObj [("repair", toJson false), ("autoSelect", toJson false), ("autoSettle", toJson false)])
  let regular := (directory / "ordinary.json").toString
  IO.FS.writeFile regular (if grouped then ordinary else client).compress
  let path := (directory / "coordinator.json").toString
  IO.FS.writeFile path client.compress
  let invoke := fun args => IO.Process.output {cmd := exe, args}
  let command := fun args => IO.Process.run {cmd := exe, args}
  discard <| command #["--install-managed-successors", path]
  discard <| command #["--install-roster", regular]
  if grouped then
    check ((← command #["--install-managed-successor-selection", path]) == "installed\n")
      "grouped replacement selection missing"
    check ((← invoke #["--visit-roster", path]).exitCode != 0) "ordinary roster accepted replacement route"
  let delivery := #["--select-grouped-successor", "--repair-grouped-successor"]
  if !grouped then
    for action in delivery do
      check ((← invoke #[action, path, "ready"]).stderr.contains "expected grouped recovery")
        "single-placement configuration enabled grouped delivery"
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
    ("nextToken", toJson (Hydra.Hex.HexBytes.mk (← IO.getRandomBytes 32)))]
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
        for action in delivery do
          check ((← command #[action, path, "ready"]) == "missing\n") "missing transfer touched a producer"
        let epoch ← IO.Process.run {cmd := evaluator, args := #["--advance-journal-epoch", old.file.toString]}
        let address : Hydra.Evaluator.Grpc.Endpoint := ⟨"127.0.0.1", old.port, 5000⟩
        check (epoch.trimAscii == "1" &&
          !(← Hydra.Evaluator.Grpc.readPageAtAuthority address old.authority trigger.attempt 0 1).isOk)
          "obsolete listener supplied a report"
    IO.FS.removeFile old.file
    if grouped then
      IO.FS.writeFile (directory / "release.nix.pause") "wait"
      IO.FS.writeFile (directory / "release.nix.successor") "emit"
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
        IO.FS.writeFile alt (client.setObjVal! "managedSuccessorPolicy"
          (Json.mkObj [("repair", toJson false), ("autoSelect", toJson false), ("autoSettle", toJson false)])).compress
        for action in delivery do
          check ((← invoke #[action, alt, "ready"]).exitCode != 0) "mixed operator and polling configuration"
        let placements := rule.placements
        let some second := placements[1]? | throw (IO.userError "missing second placement")
        for changed in [placements.reverse, placements.set! 1 {second with operation := 83},
            placements.take 1] do
          let crossed := bound.setObjVal! "rule" (toJson {rule with placements := changed})
          IO.FS.writeFile alt (client.setObjVal! "managedWarmQueue" crossed).compress
          for action in delivery.push "--resume-grouped-successor" do
            check ((← invoke #[action, alt, "ready"]).exitCode != 0) "crossed group policy confirmed"
        IO.FS.writeFile alt (client.setObjVal! "managedSuccessor"
          (endpoint.setObjVal! "authority" (toJson (← JournalAuthority.fresh).val))).compress
        for action in delivery do
          check ((← invoke #[action, alt, "ready"]).exitCode != 0 &&
            (← invoke #[action, path, "other"]).exitCode != 0) "crossed delivery command"
        let conflict ← invoke #["--resume-grouped-successor", alt, "ready"]
        check (conflict.exitCode != 0 && conflict.stderr.contains "crossed successor grant")
          s!"crossed authority returned absence: {conflict.stderr}"
        IO.FS.writeFile alt (client.setObjVal! "managedSuccessor"
          (endpoint.setObjVal! "authority" (toJson old.authority.val))).compress
        let same ← invoke #["--resume-grouped-successor", alt, "ready"]
        let other ← invoke #["--resume-grouped-successor", path, "other"]
        let stale ← invoke #[regular, "ready"]
        check (same.exitCode != 0 && same.stderr.contains "invalid managed successor configuration" &&
          other.exitCode != 0 && other.stderr.contains "missing scheduled trigger") "crossed recovery"
        let reason := "pending grouped transfer requires the successor coordinator"
        check (stale.exitCode != 0 && stale.stdout.isEmpty && stale.stderr.contains reason)
          "stale exact visit accepted pending work"
        let scan ← invoke #["--visit-roster", regular]
        check (scan.exitCode != 0 && scan.stdout == s!"invocation {invocation} advanced\n" &&
          scan.stderr.contains ("visit failed (advanced): " ++ reason) &&
          (← attempts) == "0" && (← held) == original ++ ",9:" ++ charges && (← transfers) == "1" &&
          (← sql "ledger" "SELECT count(*) FROM hydra_resource_reserved.successor_selection") == "0" &&
          (← sql "managed" "SELECT count(*) FROM hydra_realization_registration.bindings") == "0")
          s!"stale coordinator accepted pending work or disturbed the transfer: {stale.stderr}"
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
      if grouped then
        for action in delivery do
          check ((← command #[action, restored, "ready"]) == "pending\n")
            "an open continuation gap selected or delivered a child"
        check ((← sql "ledger" "SELECT count(*) FROM hydra_resource_reserved.successor_selection") == "0")
          "open prefix accepted a selection"
        IO.FS.removeFile (directory / "release.nix.pause")
        let reports := sql "successor" "SELECT count(*) FROM hydra_evaluation_journal.reports"
        for _ in [:100] do
          if (← reports) == "2" then break
          IO.sleep 50
        check ((← reports) == "2") "missing grouped successor continuation"
        selectChild (← groupLink psql c) placement next (command #["--select-grouped-successor", restored, "ready"])
    check ((← sql "managed" "SELECT count(*) FROM hydra_realization_registration.bindings") == "0")
      "reservation or prefix comparison selected a child"
  finally
    IO.FS.writeFile release "done"
  if grouped then repairChild psql exe directory false

def main (args : List String) : IO Unit := do
  if let ["recover", psql, exe, dir] := args then return ← repairChild psql exe dir true
  let [suite, psql, setup, exe, evaluator, producer, dir] := args
    | throw (IO.userError "expected suite psql setup reconciler evaluator producer directory")
  let cases ← match suite with
    | "ordinary" => pure [("single", false), ("overlap", true)]
    | "grouped" => pure [("grouped", true)]
    | _ => throw (IO.userError "expected ordinary or grouped capacity suite")
  for (mode, overlap) in cases do
    run overlap (mode == "grouped") psql (dir ++ "/" ++ mode ++ ".conf") setup exe evaluator producer
      (System.FilePath.mk dir / mode)
  IO.println s!"Verified {suite} evaluator capacity"
