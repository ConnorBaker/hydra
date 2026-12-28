import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraWeb.Jobsets.Durable
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraQueueNix.NamedPlacement.Offer
import HydraSqlPostgres.Service
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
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
    ("evaluationResourceLimits", toJson (#[⟨"cpu", 6⟩] : Array ResourceReservation.Limit)),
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
  let policy := operator.setObjVal! "managedSuccessorPolicy"
    (Json.mkObj [("repair", toJson true), ("autoSelect", toJson false), ("autoSettle", toJson false)])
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
      policy.setObjVal! "trustDirectSuccess" false, operator,
      operator.setObjVal! "managedSuccessorPolicy" (toJson "visit"),
      operator.setObjVal! "managedSuccessorPolling" (toJson "select-group")] do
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
    ("nextToken", toJson (Hydra.Hex.HexBytes.mk (← IO.getRandomBytes 32)))]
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
      -- Seal attempt 1 ("ready") while its live producer is still running so H8 can later settle it.
      IO.FS.writeFile release "complete"
      waitFor (sql "successor" "SELECT count(*) FROM hydra_evaluation_journal.attempts WHERE outcome IS NOT NULL") "1"
      IO.FS.removeFile release
    let store ← ResourceReservedPostgres.reopen writer.transaction c.evaluator.pool
      c.evaluator.resourceLimits c.evaluator.ledgerHistory
    let .committed ← store.authority.resolve ⟨invocation, 0⟩ placement.claimant 1 .cancelled
      | throw (IO.userError "missing terminal cut")
    -- Repair-only polling may deliver the accepted ticket, not settle either grant.
    let holds := sql "ledger" s!"SELECT string_agg(g.assignment::text || ':' || s.held::text, ',' ORDER BY g.assignment)
      FROM hydra_resource_reserved.slot_grants s JOIN hydra_resource_reserved.recoverable_grants g
        USING (request_id, generation, operation)
      WHERE s.request_id = {invocation} AND s.generation = 0"
    check ((← holds) == "0:true,1:true" && (← children) == "0") "resolution changed the repair cut"
    check ((← scan).endsWith "transferred\n" && (← children) == "1" && (← held) == "2" &&
        (← holds) == "0:true,1:true")
      "terminal ticket did not repair offline"
    let saved ← delivery
    check (!saved.isEmpty && (← scan).endsWith "transferred\n" && (← delivery) == saved &&
        (← holds) == "0:true,1:true")
      "completed ticket changed on replay"
    let .accepted other false ← registered.register ("demo", "ci") "ordinary" false
      | throw (IO.userError "second registration failed")
    withProducer evaluator old do
      let mut observed := false
      -- Even with the two prior holds occupying the old held_cursor window,
      -- pre-Start lookup returns pending (exit 0) instead of failing.
      for _ in [:10] do
        let result ← invoke #["--visit-roster", roster]
        check (result.exitCode == 0) result.stderr
        if result.stdout == s!"invocation {other.attempt.invocation} advanced\ntransferred\n" then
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
      (rosterJson.setObjVal! "managedSuccessorPolicy"
        (Json.mkObj [("repair", toJson true), ("autoSelect", toJson true), ("autoSettle", toJson false)])).compress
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
      -- H8 pre-check: an unsealed successor MUST report {"status":"open"} and retain both holds.
      let openJson ← IO.ofExcept (Json.parse (← command #["--settle-grouped-successor", path, "auto"]))
      check ((openJson.getObjValAs? String "status").toOption == some "open")
        s!"expected open status for unsealed auto, got {openJson.compress}"
      -- Seal attempt 2 ("auto") while its live producer is still running so H8 can settle it after offline checks.
      IO.FS.writeFile release "complete"
      waitFor (sql "successor" "SELECT count(*) FROM hydra_evaluation_journal.attempts WHERE outcome IS NOT NULL") "2"
      IO.FS.removeFile release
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
    let checkTransfer (tok : String) (expectedAssign : Nat) (expectedAuth : String)
        (expectedOp : Option UInt64 := none) := do
      let some (p, some (item, key)) ← Successor.Observation.inspectAnyGroup link render
          scope tok.toUTF8 c.evaluationPlacement old.authority
        | throw (IO.userError s!"missing {tok} grouped transfer")
      check (p.assignment == expectedAssign && p.authority == expectedAuth &&
          expectedOp.all (· == p.operation))
        s!"unexpected producer metadata on {tok} transfer"
      PostgresAdmission.ManagedWarm.Group.authenticateTransfer link render scope c.evaluationPlacement
        item key
      return (item, key)
    -- 2-4. inspectAnyGroup & authenticateTransfer succeed for manual ("ready"), auto ("auto"), and assignment-0 ("ordinary").
    let (itemReady, _) ← checkTransfer "ready" 1 next.authority.val (some 9)
    let (itemAuto, keyAuto) ← checkTransfer "auto" 1 next.authority.val
    discard <| checkTransfer "ordinary" 0 old.authority.val
    -- 5. H8 pre-Start regression under autoSelect=true while both `auto` holds remain in place:
    --    a newly submitted trigger must defer cleanly (exit 0, no P0001) before its first Start.
    --    Run before registering `pending0` so `autoFollow` claims the 6th CPU slot directly.
    let .accepted autoFollow false ← registered.register ("demo", "ci") "auto-follow" false
      | throw (IO.userError "fourth registration failed")
    withProducer evaluator old do
      let mut observed := false
      for _ in [:10] do
        let res ← invoke #["--visit-roster", autoRoster]
        check (res.exitCode == 0) s!"autoSelect pre-Start visit failed: {res.stderr}"
        if res.stdout.startsWith s!"invocation {autoFollow.attempt.invocation} advanced\n" && (← children) == "4" then
          observed := true
          break
      check (observed && (← children) == "4")
        "autoSelect pre-Start trigger did not advance cleanly while prior transfer holds remained"
    -- 6. Negative counterexamples fail closed.
    let .accepted _ false ← registered.register ("demo", "ci") "pending0" false
      | throw (IO.userError "fifth registration failed")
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
    -- H8: Fenced grouped successor settlement & predecessor retirement!
    -- 1. Negative control: --retire-grouped-predecessor --predecessor-quiescent against
    --    an offline/unreachable predecessor MUST refuse and leave holds intact.
    let savedDeliveries ← delivery
    let autoHeld := sql "ledger" s!"SELECT count(*) FROM hydra_resource_reserved.slot_grants
      WHERE request_id = {itemAuto.origin.attempt.invocation} AND held"
    check ((← autoHeld) == "2") "expected 2 held grants on auto trigger before H8 settlement"
    refuse #["--retire-grouped-predecessor", path, "auto", "--predecessor-quiescent"]
    check ((← autoHeld) == "2") "unreachable predecessor retirement released a hold"
    -- 2. Settle assignment-1 successor on "auto" with the sealed successor journal online;
    --    only assignment-1's hold releases while assignment-0 predecessor stays held!
    withProducer evaluator next do
      let settleJson ← IO.ofExcept (Json.parse (← command #["--settle-grouped-successor", path, "auto"]))
      check ((settleJson.getObjValAs? String "status").toOption == some "settled")
        s!"expected settled status for auto, got {settleJson.compress}"
      -- Idempotent replay of settlement
      let settleAgain ← IO.ofExcept (Json.parse (← command #["--settle-grouped-successor", path, "auto"]))
      check ((settleAgain.getObjValAs? String "status").toOption == some "settled" &&
          (settleAgain.getObjValAs? Bool "released").toOption == some false)
        s!"expected idempotent already-settled replay, got {settleAgain.compress}"
    check ((← autoHeld) == "1") "expected assignment 1 released and assignment 0 still held"
    -- 3. Retire assignment-0 predecessor with explicit external termination evidence.
    let retJson ← IO.ofExcept (Json.parse (← command #["--retire-grouped-predecessor", path, "auto",
      "--host-termination", "aws", "i-0123456789abcdef0", "proof-auto"]))
    check ((retJson.getObjValAs? String "status").toOption == some "retired" &&
        (retJson.getObjValAs? String "mode").toOption == some "external-termination" &&
        (retJson.getObjValAs? Bool "released").toOption == some true)
      s!"unexpected predecessor retirement reply: {retJson.compress}"
    check ((← autoHeld) == "0") "expected both holds released after H8 settlement + retirement"
    -- Idempotent replay with same evidence succeeds with released=false.
    let retAgain ← IO.ofExcept (Json.parse (← command #["--retire-grouped-predecessor", path, "auto",
      "--host-termination", "aws", "i-0123456789abcdef0", "proof-auto"]))
    check ((retAgain.getObjValAs? Bool "released").toOption == some false)
      s!"expected idempotent retirement replay, got {retAgain.compress}"
    -- Conflicting evidence is refused!
    refuse #["--retire-grouped-predecessor", path, "auto",
      "--host-termination", "aws", "i-0123456789abcdef0", "proof-conflict"]
    -- Frozen ticket, child count, and delivery remain intact!
    check ((← children) == "4" && (← tickets) == "2" && (← delivery) == savedDeliveries)
      "H8 settlement/retirement altered ticket, child count, or delivery"
    -- 4. Returning sealed predecessor on "ready" retires cleanly via --predecessor-quiescent.
    let readyHeld := sql "ledger" s!"SELECT count(*) FROM hydra_resource_reserved.slot_grants
      WHERE request_id = {itemReady.origin.attempt.invocation} AND held"
    withProducer evaluator next do
      let sReady ← IO.ofExcept (Json.parse (← command #["--settle-grouped-successor", path, "ready"]))
      check ((sReady.getObjValAs? String "status").toOption == some "settled" &&
          (sReady.getObjValAs? Bool "released").toOption == some true && (← holds) == "0:true,1:false")
        s!"expected settled status for ready, got {sReady.compress}"
    withProducer evaluator old do
      let rReady ← IO.ofExcept (Json.parse (← command #["--retire-grouped-predecessor", path, "ready",
        "--predecessor-quiescent"]))
      check ((rReady.getObjValAs? String "status").toOption == some "retired" &&
          (rReady.getObjValAs? String "mode").toOption == some "journal-quiescent")
        s!"unexpected journal-quiescent retirement reply: {rReady.compress}"
    check ((← readyHeld) == "0") "expected ready holds released after settlement + journal-quiescent retirement"
  finally
    IO.FS.writeFile release "done"
  IO.println "Grouped roster repaired an accepted transfer offline, served the next original trigger, auto-routed an in-flight failure to its successor, and settled/retired both H8 holds"

