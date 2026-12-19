import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraWeb.Jobsets.Durable
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import HydraQueueNix.NamedPlacement.Offer
import HydraSqlPostgres.Service
import HydraQueuePostgresLaws.NamedEvaluationMaterialization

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

private def waitFor (test : IO String) (expected : String) : IO Unit := do
  for _ in [:150] do
    if (← test) == expected then return
    IO.sleep 50
  throw (IO.userError s!"timed out waiting for {expected}")

def main (args : List String) : IO Unit := do
  let [psql, setup, exe, evaluator, producer, services, dir] := args
    | throw (IO.userError "expected psql setup reconciler evaluator producer services directory")
  let directory := System.FilePath.mk dir
  IO.FS.createDirAll directory
  let service := fun name => (⟨name, services⟩ : Sql.Postgres.ServiceTarget)
  let sql := fun name query => ((service name).connection psql).transaction query true
  let release := directory / "release.nix"
  let profile : Profiles.Profile := {key := "source", source := release.toString}
  let old ← provision evaluator psql producer directory (service "original") profile
  let next ← provision evaluator psql producer directory (service "successor") profile
  let cpu : ResourceReservation.Charge := ⟨"cpu", 1⟩
  let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, #[cpu]⟩
  let rule : NamedEvaluationMaterialization.Rule :=
    { authority := old.authority.val, profile := profile.key, name := ["later"], output := "out"
      originStore := "local", placements := #[⟨"early", "builder", 81, 19, "ci", "local", #[cpu]⟩,
        ⟨"second", "other", 82, 20, "ci", "local", #[cpu]⟩] }
  let base := Json.mkObj [("source", toJson (service "source")), ("ledger", toJson (service "ledger")),
    ("managed", toJson (service "managed")), ("host", "127.0.0.1"), ("port", toJson old.port.toNat),
    ("evaluationPlacement", toJson placement), ("rule", toJson rule), ("groupedManaged", true),
    ("evaluationResourceLimits", toJson (#[⟨"cpu", 5⟩] : Array ResourceReservation.Limit)),
    ("project", "demo"), ("jobset", "ci")]
  let file := directory / "setup.json"
  IO.FS.writeFile file base.compress
  let raw ← IO.Process.run {cmd := setup, args := #[file.toString]}
  let pins ← IO.ofExcept (Json.parse raw)
  let ordinary := pins.setObjVal! "trustDirectSuccess" true
  let queue ← IO.ofExcept (pins.getObjVal? "managedWarmQueue")
  let c : ScheduledConfig.Config ← IO.ofExcept (fromJson? queue)
  let endpoint := Json.mkObj [("authority", toJson next.authority.val), ("host", "127.0.0.1"),
    ("port", toJson next.port.toNat), ("maxConcurrent", toJson 1)]
  let operator := ordinary.setObjVal! "managedSuccessor" endpoint
  let policy := operator.setObjVal! "managedSuccessorPolling" "select-group"
  let path := (directory / "operator.json").toString
  let roster := (directory / "poll.json").toString
  let crossed := (directory / "crossed.json").toString
  IO.FS.writeFile path operator.compress
  IO.FS.writeFile roster policy.compress
  let invoke := fun args => IO.Process.output {cmd := exe, args}
  let command := fun args => IO.Process.run {cmd := exe, args}
  let scan := command #["--visit-roster", roster]
  let refuse := fun args => do
    let result ← invoke args
    check (result.exitCode != 0) s!"unexpected success: {args}"
  discard <| command #["--install-managed-successors", path]
  refuse #["--install-roster", roster]
  discard <| command #["--install-managed-successor-selection", path]
  IO.FS.writeFile crossed ordinary.compress
  discard <| command #["--install-roster", roster]
  refuse #["--install-roster", crossed]
  refuse #["--visit-roster", crossed]
  check ((← scan) == "empty\n") "expected empty authenticated roster"
  let revision := sql "ledger" "SELECT revision FROM hydra_resource_reserved.trigger_cursor"
  let wrong := endpoint.setObjVal! "authority" (toJson (← JournalAuthority.fresh).val)
  let changed := queue.setObjVal! "rule" (toJson {rule with placements := rule.placements.reverse})
  let moved := queue.setObjVal! "evaluationPlacement" (toJson {placement with operation := 8})
  for bad in [policy.setObjVal! "managedWarmQueue" moved, policy.setObjVal! "managedSuccessor" wrong, policy.setObjVal! "managedWarmQueue" changed,
      policy.setObjVal! "trustDirectSuccess" false, operator, operator.setObjVal! "managedSuccessorPolling" "visit"] do
    IO.FS.writeFile crossed bad.compress
    refuse #["--visit-roster", crossed]
  check ((← revision) == "0") "crossed config moved roster"
  let writer := (service "ledger").connection psql
  let managed := (service "managed").connection psql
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
  let held := sql "ledger" s!"SELECT count(*) FROM hydra_resource_reserved.slot_grants
      WHERE request_id = {invocation} AND held"
  let children := sql "managed" "SELECT count(*) FROM hydra_realization_registration.bindings"
  let attempts := sql "successor" "SELECT count(*) FROM hydra_evaluation_journal.attempts"
  let tickets := sql "ledger" "SELECT count(*) FROM hydra_resource_reserved.successor_selection"
  let delivery := sql "ledger" "SELECT child FROM hydra_resource_reserved.successor_delivery"
  IO.FS.writeFile (directory / "release.nix.report") "ready"
  try
    withProducer evaluator old do
      refuse #[roster, "ready"]
      check ((← held) == "0") "exact command bypassed the pinned roster"
      let checkpoint := sql "ledger" "SELECT count(*) FROM hydra_resource_reserved.report_cursor WHERE frontier=1"
      for _ in [:6] do
        check ((← scan).endsWith "pending\n") "unexpected ordinary selection"
        if (← checkpoint) == "1" then break
      check ((← checkpoint) == "1" && (← held) == "1" && (← attempts) == "0") "missing original prefix"
      -- A later source seal is available to any stale ordinary visitor.
      IO.FS.writeFile release "complete"
      waitFor (sql "original" "SELECT count(*) FROM hydra_evaluation_journal.attempts WHERE outcome IS NOT NULL") "1"
      IO.FS.removeFile release
    -- Unreachability and an open checkpoint do not authorize reservation.
    refuse #["--visit-roster", roster]
    check ((← attempts) == "0" && (← held) == "1") "automatic replacement"
    IO.FS.writeFile (directory / "release.nix.successor") "ready"
    withProducer evaluator next do
      discard <| command #["--reserve-managed-successors", path, request.toString]
      IO.FS.removeFile request
      check ((← held) == "2" && (← attempts) == "0") "reservation started or released work"
      -- Fail registration after acceptance. A cursor advance is not proof of delivery.
      discard <| managed.transaction "CREATE FUNCTION block_insert() RETURNS trigger LANGUAGE plpgsql AS
        $$ BEGIN RAISE EXCEPTION 'blocked child'; END $$;
        CREATE TRIGGER blocked BEFORE INSERT ON hydra_realization_registration.bindings
        FOR EACH ROW EXECUTE FUNCTION block_insert()" false
      let mut interrupted := false
      for _ in [:6] do
        let result ← invoke #["--visit-roster", roster]
        if result.exitCode != 0 then
          interrupted := true
          break
      check (interrupted && (← attempts) == "1" && (← tickets) == "1" && (← children) == "0")
        "missing accepted ticket before registration"
      discard <| managed.transaction "DROP TRIGGER blocked ON hydra_realization_registration.bindings" false
    let store ← ResourceReservedPostgres.reopen writer.transaction c.evaluator.pool
      c.evaluator.resourceLimits c.evaluator.ledgerHistory
    let .committed ← store.authority.resolve ⟨invocation, 0⟩ placement.claimant 1 .cancelled
      | throw (IO.userError "missing terminal cut")
    check ((← scan).endsWith "transferred\n" && (← children) == "1" && (← held) == "2")
      "terminal ticket did not repair offline"
    let saved ← delivery
    check (!saved.isEmpty && (← scan).endsWith "transferred\n" && (← delivery) == saved)
      "completed ticket changed on replay"
    let .accepted other false ← registered.register ("demo", "ci") "ordinary" false
      | throw (IO.userError "second registration failed")
    withProducer evaluator old do
      let mut observed := false
      -- A prior bounded page may have captured only the two old holds.
      -- Before B's first Start its journal lookup reports absence.
      let mut gap := false
      for _ in [:10] do
        let result ← invoke #["--visit-roster", roster]
        if result.exitCode != 0 then
          check (!gap && result.stderr.contains "visit failed (advanced): failed managed report lookup")
            result.stderr
          gap := true
        else if result.stdout == s!"invocation {other.attempt.invocation} advanced\ntransferred\n" then
          observed := true
          break
      check (observed && (← children) == "2" && (← held) == "2" && (← attempts) == "1" &&
        (← tickets) == "1" && (← delivery) == saved)
        "ordinary visit lost progress or touched the transferred holds"
    -- Item #5B: Automatic in-flight Iets successor routing ("auto-select-group")!
    -- Install an auto-select-group roster while the original evaluator is still healthy,
    -- let a new trigger commit its prefix report (frontier = 1), then kill the original
    -- evaluator and verify the reconciler automatically reserves, verifies, and delivers
    -- the successor onto the surviving authority without any manual request file.
    let autoRoster := (directory / "auto-roster.json").toString
    let rosterJson ← IO.ofExcept (Json.parse (← IO.FS.readFile roster))
    IO.FS.writeFile autoRoster
      (rosterJson.setObjVal! "managedSuccessorPolling" (toJson "auto-select-group")).compress
    let autoScan := command #["--visit-roster", autoRoster]
    IO.FS.removeFile (directory / "release.nix.successor")
    withProducer evaluator old do
      let .accepted autoTrig false ← registered.register ("demo", "ci") "auto" false
        | throw (IO.userError "third registration failed")
      let autoInv := autoTrig.attempt.invocation
      let autoCheckpoint := sql "ledger"
        s!"SELECT count(*) FROM hydra_resource_reserved.report_cursor WHERE request_id = {autoInv} AND frontier = 1"
      for _ in [:8] do
        discard <| autoScan
        if (← autoCheckpoint) == "1" then break
      check ((← autoCheckpoint) == "1" && (← children) == "2")
        "missing in-flight prefix report on original evaluator for auto-route trigger"
    -- Original evaluator is now DEAD (host + disk lost mid-evaluation!).
    -- Without any manual request.json or --reserve-managed-successors, auto-select-group
    -- automatically derives the deterministic assignment-1 successor on `next`, verifies
    -- the retained prefix, accepts the selection, and enrolls child #3!
    IO.FS.writeFile (directory / "release.nix.successor") "ready"
    withProducer evaluator next do
      let mut delivered := false
      for _ in [:10] do
        let res ← invoke #["--visit-roster", autoRoster]
        if res.exitCode == 0 && res.stdout.endsWith "transferred\n" && (← children) == "3" then
          delivered := true
          break
      check (delivered && (← children) == "3" && (← attempts) == "2" && (← tickets) == "2")
        "auto-select-group did not automatically route in-flight evaluation to surviving successor"
      -- Re-invoking --auto-route-successor is strictly idempotent ("existing").
      let idem ← command #["--auto-route-successor", path, "auto"]
      check (idem.trimAscii.toString == "existing")
        s!"expected idempotent existing from --auto-route-successor, got {repr idem}"
    -- Verify read-only grouped transfer inspection & authentication for both
    -- assignment-0 ("ordinary") and assignment-1 ("ready", "auto") with both evaluators offline.
    let scope := (toJson ("demo", "ci")).compress
    let e ← c.evaluator.open psql #[scope] .ordinary
    let d ← c.destination.open psql #[] .managedWarm
    let readOnly := fun (read : String → IO String) (sql : String) (ro : Bool) => do
      unless ro do throw (IO.userError "unexpected write during grouped transfer inspection")
      read sql
    let link : ManagedWarm.GroupLink :=
      ⟨⟨readOnly e.source, readOnly e.ledger, e.config⟩,
        ⟨readOnly d.ledger, readOnly d.ledger, d.config⟩,
        ⟨c.wireHistory, c.scope⟩, c.rule⟩
    let render := NamedPlacement.encodeOffer d.config.limits
    -- 1. Assignment-0-only inspectGroup rejects assignment-1 manual & auto transfers.
    for tok in ["ready", "auto"] do
      let .error _ ← (ScheduledObservation.inspectGroup link render scope tok.toUTF8
          c.evaluationPlacement old.authority).toBaseIO
        | throw (IO.userError s!"expected assignment-0 inspectGroup to reject {tok}")
    -- 2. inspectAnyGroup & authenticateTransfer succeed for manual assignment-1 ("ready").
    let some (pReady, some (itemReady, keyReady)) ← Successor.Observation.inspectAnyGroup link render
        scope "ready".toUTF8 c.evaluationPlacement old.authority
      | throw (IO.userError "missing manual assignment-1 grouped transfer")
    check (pReady.assignment == 1 && pReady.authority == next.authority.val && pReady.operation == 9)
      "unexpected producer metadata on manual assignment-1 transfer"
    PostgresAdmission.ManagedWarm.Group.authenticateTransfer link render scope c.evaluationPlacement
      itemReady keyReady
    -- 3. inspectAnyGroup & authenticateTransfer succeed for auto-select-group assignment-1 ("auto").
    let some (pAuto, some (itemAuto, keyAuto)) ← Successor.Observation.inspectAnyGroup link render
        scope "auto".toUTF8 c.evaluationPlacement old.authority
      | throw (IO.userError "missing auto-select-group assignment-1 grouped transfer")
    check (pAuto.assignment == 1 && pAuto.authority == next.authority.val)
      "unexpected producer metadata on auto assignment-1 transfer"
    PostgresAdmission.ManagedWarm.Group.authenticateTransfer link render scope c.evaluationPlacement
      itemAuto keyAuto
    -- 4. inspectAnyGroup & authenticateTransfer succeed for assignment-0 ("ordinary").
    let some (pOrd, some (itemOrd, keyOrd)) ← Successor.Observation.inspectAnyGroup link render
        scope "ordinary".toUTF8 c.evaluationPlacement old.authority
      | throw (IO.userError "missing assignment-0 grouped transfer")
    check (pOrd.assignment == 0 && pOrd.authority == old.authority.val)
      "unexpected producer metadata on assignment-0 transfer"
    PostgresAdmission.ManagedWarm.Group.authenticateTransfer link render scope c.evaluationPlacement
      itemOrd keyOrd
    -- 5. Negative counterexamples fail closed.
    let .accepted _ false ← registered.register ("demo", "ci") "pending0" false
      | throw (IO.userError "fourth registration failed")
    check ((← Successor.Observation.inspectAnyGroup link render scope "pending0".toUTF8
        c.evaluationPlacement old.authority).isNone)
      "expected none for unreserved grouped trigger"
    for (badItem, badKey) in [
        ({ itemAuto with ordinal := itemAuto.ordinal + 1 }, keyAuto),
        (itemAuto, { keyAuto with request := keyAuto.request + 1 }),
        (itemReady, keyAuto)] do
      let .error _ ← (PostgresAdmission.ManagedWarm.Group.authenticateTransfer link render scope
          c.evaluationPlacement badItem badKey).toBaseIO
        | throw (IO.userError "authenticateTransfer accepted tampered grouped transfer")
  finally
    IO.FS.writeFile release "done"
  IO.println "Grouped roster repaired an accepted transfer offline, served the next original trigger, and auto-routed an in-flight failure to its successor"

