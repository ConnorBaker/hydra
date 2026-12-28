import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraWeb.Jobsets.Durable
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraElasticityPostgres.Managed
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraTestSupport.Assertions

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Evaluator RemoteEvaluationWork Std.Async Std.Net
open NamedEvaluationMaterialization.Postgres PostgresAdmission.Identity
open Hydra.TestSupport (check)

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

-- The producer has stopped and neither worker has started. Inspecting a
-- trigger must not advance either ledger, even when inspection refuses.
private def inspectColdBurst (scheduler file : String) (source ledger managed : Sql.Postgres.Transaction)
    (a b : Journal.Attempt) (placements : Array NamedPlacement) : IO Unit := do
  let runs := "hydra_jobset_run_registry.runs"
  let bindings := "hydra_realization_registration.bindings"
  let registries := [runs, "hydra_jobset_run_registry.queue_origin", bindings,
    "hydra_realization_registration.allocator"]
  let table := "hydra_resource_reserved"
  let requests := s!"{table}.recoverable_requests"
  let histories := [requests, s!"{table}.recoverable_grants", s!"{table}.slot_grants",
    s!"{table}.registration_cursor", s!"{table}.held_cursor", s!"{table}.proposal_enrollment",
    "hydra_grant_proposals.calls"]
  let rows := fun (tx : Sql.Postgres.Transaction) (tables : List String) =>
    let parts := tables.map fun name => s!"(SELECT json_agg(t ORDER BY t::text) FROM {name} t)"
    let counter := "(SELECT json_build_array(last_value, is_called) FROM hydra_jobset_run_registry.invocations)"
    let parts := if tables.contains runs then counter :: parts else parts
    tx ("SELECT json_build_array(" ++ String.intercalate "," parts ++ ")") true
  let snapshot := do
    let registrations ← rows source registries
    let parents ← rows ledger (histories ++ [s!"{table}.trigger_cursor", s!"{table}.report_cursor",
      s!"{table}.report_rows", s!"{table}.report_policy"])
    let children ← rows managed (histories ++ registries ++ [s!"{table}.launches",
      s!"{table}.warm_fleet", s!"{table}.warm_workers"])
    pure (registrations, parents, children)
  let original ← snapshot
  let cmd := "inspect-assignment-managed-warm-group"
  let strict := "--single-selection"
  let args := fun token => #[cmd, file, token]
  let invoke := fun argv => do
    let before ← snapshot
    let result ← IO.Process.output {cmd := scheduler, args := argv}
    check ((← snapshot) == before) s!"inspection changed cold state: {argv}"
    pure result
  let success := fun argv => do
    let result ← invoke argv
    check (result.exitCode == 0) s!"{argv}: {result.stderr}"
    pure result.stdout
  let refuse := fun argv => do
    let result ← invoke argv
    check (result.exitCode != 0 && result.stdout.isEmpty) s!"expected silent refusal: {argv}"
  -- Use the registered attempt and held grant, not the standard command,
  -- as the oracle. HiGHS can choose either worker for either trigger.
  let inspect := fun (token : String) (attempt : Journal.Attempt) => do
    let #[(_, key)] ← PostgresRealizationRegistration.byAttemptUsing (managed · true) attempt
      | throw (IO.userError s!"expected one realization for {token}")
    let who ← managed s!"SELECT g.claimant FROM {table}.recoverable_grants g
      JOIN {table}.slot_grants s USING (request_id, generation, operation)
      JOIN {requests} r USING (request_id, generation)
      WHERE g.request_id = {key.request} AND g.generation = 0 AND g.assignment = 0
        AND s.held AND r.state = 'pending' AND r.winning_operation = g.operation" true
    let some offer := placements.find? (fun p => toString p.claimant == who)
      | throw (IO.userError s!"no matching held worker for {token}")
    let op := toJson (toString offer.operation)
    let expected := Json.mkObj [
      ("project", "demo"), ("jobset", "ci"), ("trigger", toJson token),
      ("invocation", toJson (toString attempt.invocation)), ("request", toJson (toString key.request)),
      ("generation", "0"), ("state", "pending"), ("winning", op),
      ("occupied", toJson #["19", "20"]), ("assignments", Json.arr #[Json.mkObj [
        ("assignment", toJson 0), ("operation", op), ("claimant", toJson who), ("held", true),
        ("launch", .null), ("actor", .null), ("quiet", .null)]])]
    let normal ← success (args token)
    let raw ← success ((args token).push strict)
    check ((← IO.ofExcept (Json.parse raw)) == expected && normal == raw &&
      (← success ((args token).push strict)) == raw) s!"wrong or unstable inspection for {token}: {raw}"
    pure (key.request, raw)
  let (request, first) ← inspect "burst-1" a
  let (_, second) ← inspect "burst-2" b
  let ordinary := args "burst-1"
  let single := ordinary.push strict
  let otherFile := file ++ ".other.json"
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  try
    IO.FS.writeFile otherFile (config.setObjVal! "jobset" "other").compress
    let crossed := #[cmd, otherFile, "burst-1"]
    refuse crossed
    refuse (crossed.push strict)
  finally
    if ← (System.FilePath.mk otherFile).pathExists then IO.FS.removeFile otherFile
  let unknown := args "no such ' trigger"
  for bad in [#[cmd, file], #[cmd, file, strict], #[cmd, file, strict, "burst-1"],
      single.push strict, ordinary.push "--unknown", unknown, unknown.push strict] do
    refuse bad
  let inconsistent := fun (tx : Sql.Postgres.Transaction) (change restore : String) (stillScoped : Bool) => do
    let changed ← tx (change ++ " RETURNING 1") false
    try
      check (changed == "1") s!"expected exactly one changed row: {change}"
      if stillScoped then
        check ((← success ordinary) == first) "ambiguity changed the standard scoped lookup"
      else
        refuse ordinary
      refuse single
      check ((← success ((args "burst-2").push strict)) == second) "unrelated trigger was affected"
    finally
      check ((← tx (restore ++ " RETURNING 1") false) == "1") s!"failed to restore: {restore}"
    check ((← snapshot) == original && (← success single) == first) "cold inspection did not recover"
  let scope := "convert_to('[\"demo\",\"ci\"]','UTF8')"
  let wrong := "convert_to('[\"demo\",\"other\"]','UTF8')"
  let run := s!"invocation = {a.invocation} AND trigger_id = convert_to('burst-1','UTF8')"
  inconsistent source
    s!"UPDATE {runs} SET scope = {wrong} WHERE {run} AND scope = {scope}"
    s!"UPDATE {runs} SET scope = {scope} WHERE {run} AND scope = {wrong}" false
  -- This dedicated registry has no range pin. Skip the other live invocation.
  inconsistent source
    s!"INSERT INTO {runs} (invocation, scope, trigger_id, submission, binding)
       SELECT invocation + 2, {wrong}, trigger_id, submission, binding FROM {runs} WHERE {run}"
    s!"DELETE FROM {runs} WHERE invocation = {a.invocation} + 2 AND scope = {wrong}" true
  -- A different attempt is invisible to an attempt-only lookup, and a
  -- binding without a request is invisible to an inner join on requests.
  inconsistent managed
    s!"INSERT INTO {bindings} (request_id, invocation, attempt, name, selection, ordinal, evidence)
       SELECT b.request_id + 2, b.invocation, b.attempt + 1, b.name, b.selection, b.ordinal, b.evidence
       FROM {bindings} b WHERE b.request_id = {request} AND b.invocation = {a.invocation}
         AND NOT EXISTS (SELECT FROM {requests} r WHERE r.request_id = b.request_id + 2)"
    s!"DELETE FROM {bindings} WHERE request_id = {request} + 2 AND invocation = {a.invocation}" true
  inconsistent managed
    s!"INSERT INTO {requests} (request_id, generation, state) VALUES ({request}, 1, 'pending')"
    s!"DELETE FROM {requests} WHERE request_id = {request} AND generation = 1" true

private def coldBurst (psql services setup exe scheduler adviser gateway curl dir evaluator producer : String) : IO Unit := do
  let directory := System.FilePath.mk dir
  IO.FS.createDirAll directory
  let file := (directory / "setup.json").toString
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
  let oneCpu : Array ResourceReservation.Charge := #[⟨"cpu", 1⟩]
  let first : NamedPlacement := ⟨"on-demand", "worker-a", 81, 19, "ci", "local", #[⟨"on-demand", 1⟩]⟩
  let other : NamedPlacement := ⟨"spot", "worker-b", 82, 20, "ci", "local", #[⟨"spot", 1⟩]⟩
  let destLimits : Array ResourceReservation.Limit := #[⟨"on-demand", 1⟩, ⟨"spot", 1⟩]
  let rule : NamedEvaluationMaterialization.Rule :=
    { authority := id.val, profile := profile.key, name := ["early"], output := "out"
      originStore := "local", placements := #[first, other] }
  let evalLimits : Array ResourceReservation.Limit := #[⟨"cpu", 2⟩]
  let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, oneCpu⟩
  let config := Json.mkObj [("source", toJson src), ("ledger", toJson ledger),
    ("managed", toJson managed), ("host", "127.0.0.1"), ("port", toJson port.toNat),
    ("evaluationPlacement", toJson placement), ("evaluationResourceLimits", toJson evalLimits),
    ("realizationResourceLimits", toJson destLimits), ("rule", toJson rule),
    ("groupedManaged", true), ("reserveWhileCold", true), ("scalerElection", true),
    ("project", "demo"), ("jobset", "ci")]
  IO.FS.writeFile file config.compress
  let installed ← IO.Process.output {cmd := setup, args := #[file]}
  check (installed.exitCode == 0) installed.stderr
  let receipt ← IO.ofExcept (Json.parse installed.stdout)
  let path := (directory / "receipt.json").toString
  IO.FS.writeFile path receipt.compress
  check ((← IO.ofExcept (receipt.getObjValAs? Bool "groupedManaged")) &&
    (← IO.ofExcept (receipt.getObjValAs? Bool "reserveWhileCold")) &&
    (← IO.ofExcept (receipt.getObjValAs? Bool "scalerElection")))
    "cold grouped setup did not preserve flags"
  let queue ← IO.ofExcept (receipt.getObjVal? "managedWarmQueue")
  let c : ScheduledConfig.Config ← IO.ofExcept (fromJson? queue)
  check (c.destination.resourceLimits == destLimits) "setup did not preserve realizationResourceLimits"
  check ((← IO.Process.output {cmd := exe, args := #["--install-roster", path]}).exitCode == 0)
    "install-roster failed on cold grouped receipt"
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
  let .accepted burst1 false ← registered.register ("demo", "ci") "burst-1" false
    | throw (IO.userError "first cold trigger registration failed")
  let .accepted burst2 false ← registered.register ("demo", "ci") "burst-2" false
    | throw (IO.userError "second cold trigger registration failed")
  IO.FS.writeFile (directory / "release.nix.report") "ready"
  let evalDir := directory / "eval"
  try
    listen evaluator evaluatorConfig id evalDir port fun address => do
      let recFile := (evalDir / "reconcile.json").toString
      IO.FS.writeFile recFile (receipt.setObjVal! "port" (toJson address.port.toNat)).compress
      for tok in #["burst-1", "burst-2"] do
        let mut transferred := false
        for _ in [:20] do
          let r ← IO.Process.output {cmd := exe, args := #[recFile, tok]}
          check (r.exitCode == 0) r.stderr
          if r.stdout == "transferred\n" then
            transferred := true
            break
          IO.sleep 100
        check transferred s!"failed to transfer {tok}"
  finally
    IO.FS.writeFile release "ready"
  -- Start HiGHS planner and run schedule-managed-warm-group --once while BOTH
  -- worker Pods are completely cold (0 replicas, gates closed, unregistered).
  let plannerPort ← unusedPort
  let plannerProc ← IO.Process.spawn {
    cmd := adviser, args := #[s!"127.0.0.1:{plannerPort.toNat}"],
    stdin := .null, stdout := .piped, stderr := .piped }
  try
    let mut ready := false
    for _ in [:50] do
      if (← plannerProc.tryWait).isSome then
        throw (IO.userError "HiGHS planner exited early")
      IO.sleep 100
      let probe ← IO.Process.output {cmd := curl, args := #["--http2-prior-knowledge", "-s",
        s!"http://127.0.0.1:{plannerPort.toNat}/"]}
      if probe.exitCode != 7 then
        ready := true
        break
    check ready "HiGHS planner did not listen"
    let workerPort1 ← unusedPort
    let workerPort2 ← unusedPort
    let routes := Json.arr #[
      Json.mkObj [("claimant", "19"), ("host", "127.0.0.1"), ("port", toJson workerPort1.toNat)],
      Json.mkObj [("claimant", "20"), ("host", "127.0.0.1"), ("port", toJson workerPort2.toNat)]]
    let schedConfig := receipt
      |>.setObjVal! "routes" routes
      |>.setObjVal! "admissionBatch" (toJson 2)
      |>.setObjVal! "realizationBatch" (toJson 2)
      |>.setObjVal! "remotePlanner" (Json.mkObj [("host", "127.0.0.1"), ("port", toJson plannerPort.toNat)])
    let schedFile := (directory / "schedule.json").toString
    IO.FS.writeFile schedFile schedConfig.compress
    let r1 ← IO.Process.output {cmd := scheduler, args := #["schedule-managed-warm-group", schedFile, "--once"]}
    check (r1.exitCode == 0) s!"cold group schedule failed: {r1.stderr}"
    let held ← tx "SELECT g.claimant::text FROM hydra_resource_reserved.recoverable_grants g JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation) WHERE s.held ORDER BY g.claimant" true
    check (held == "19\n20") s!"expected both cold workers charged concurrently, got: {held}"
    let gates ← tx "SELECT claimant::text || ':' || coalesce(convert_from(instance,'UTF8'),'') FROM hydra_resource_reserved.warm_workers ORDER BY claimant" true
    check (gates == "19:\n20:") s!"expected both worker gates still closed while cold, got: {gates}"
    inspectColdBurst scheduler schedFile (src.connection psql).transaction (ledger.connection psql).transaction
      tx burst1.attempt burst2.attempt rule.placements
    -- Verify web-gateway accepts groupedManaged + reserveWhileCold and serves /api/v1/ready.
    let gwPort ← unusedPort
    let gwFile := (directory / "gateway.json").toString
    let gwConfig := Json.mkObj [
      ("groupedManaged", true), ("reserveWhileCold", true),
      ("jobsets", Json.arr #[Json.mkObj [("project", "demo"), ("name", "ci"),
        ("source", toJson profile.source),
        ("selections", Json.arr #[Json.mkObj [("name", toJson rule.name), ("output", toJson rule.output)]])]]),
      ("remote", Json.mkObj [
        ("registry", Json.mkObj [("backend", "postgres"), ("executable", toJson psql), ("postgres", toJson src)]),
        ("managedWarmQueue", queue),
        ("evaluator", Json.mkObj [("authority", toJson id.val), ("host", "localhost"),
          ("port", toJson port.toNat), ("iets", toJson producer)]),
        ("profiles", Json.arr #[Json.mkObj [("project", "demo"), ("jobset", "ci"), ("profile", "source")]])])]
    let badRemote := (← IO.ofExcept (gwConfig.getObjVal? "remote")).setObjVal! "evaluator"
      (Json.mkObj [("authority", toJson id.val), ("host", "eval..svc"),
        ("port", toJson port.toNat), ("iets", toJson producer)])
    IO.FS.writeFile gwFile (gwConfig.setObjVal! "remote" badRemote).compress
    let badGw ← IO.Process.output {cmd := gateway, args := #[gwFile, toString gwPort.toNat]}
    check (badGw.exitCode != 0) "web-gateway accepted malformed evaluator DNS host"
    IO.FS.writeFile gwFile gwConfig.compress
    let gwProc ← IO.Process.spawn {
      cmd := gateway, args := #[gwFile, toString gwPort.toNat],
      stdin := .null, stdout := .piped, stderr := .piped }
    try
      let mut gwReady := false
      for _ in [:50] do
        let resp ← IO.Process.output {cmd := curl, args := #["-fsS",
          s!"http://127.0.0.1:{gwPort.toNat}/api/v1/ready"]}
        if resp.exitCode == 0 then
          gwReady := true
          break
        IO.sleep 100
      check gwReady "web-gateway did not serve /api/v1/ready for cold grouped config"
    finally
      gwProc.kill
      discard <| gwProc.wait
  finally
    plannerProc.kill
    discard <| plannerProc.wait
  IO.println "Cold grouped burst admitted both dormant workers via HiGHS and passed gateway readiness"

private def sharedBurst (psql services setup exe scheduler adviser gateway curl dir evaluator producer : String) : IO Unit := do
  let directory := System.FilePath.mk dir
  IO.FS.createDirAll directory
  let release := directory / "release.nix"
  let profileA : Profiles.Profile := {key := "lane-a", source := release.toString}
  let profileB : Profiles.Profile := {key := "lane-b", source := release.toString}
  let serviceTarget := fun name => (⟨name, services⟩ : Sql.Postgres.ServiceTarget)
  let journal := Json.mkObj [("service", "journal"), ("serviceFile", toJson services), ("epoch", toJson 0)]
  let evalCfg := Json.mkObj [("postgresJournal", journal), ("psql", toJson psql),
    ("iets", toJson producer), ("profiles", toJson #[profileA, profileB])]
  let evalFile := (directory / "eval-init.json").toString
  IO.FS.writeFile evalFile evalCfg.compress
  let raw ← IO.Process.run {
    cmd := evaluator, args := #["--provision-journal", evalFile],
    env := #[("HYDRA_EVALUATOR_SQLITE", none)]}
  let id ← IO.ofExcept (JournalAuthority.parse raw.trimAscii.toString)
  let port ← unusedPort
  let ranges := Json.arr #[
    Json.mkObj [("authority", "lane-a"), ("first", toJson 1), ("last", toJson 1000)],
    Json.mkObj [("authority", "lane-b"), ("first", toJson 1001), ("last", toJson 2000)]]
  let rangePin := fun owner => Json.mkObj [("owner", toJson owner), ("ranges", ranges)]
  let oneCpu : Array ResourceReservation.Charge := #[⟨"cpu", 1⟩]
  let first : NamedPlacement := ⟨"on-demand", "worker-a", 81, 19, "ci", "local", #[⟨"on-demand", 1⟩]⟩
  let other : NamedPlacement := ⟨"spot", "worker-b", 82, 20, "ci", "local", #[⟨"spot", 1⟩]⟩
  let destLimits : Array ResourceReservation.Limit := #[⟨"on-demand", 1⟩, ⟨"spot", 1⟩]
  let ruleFor := fun prof => ({
    authority := id.val, profile := prof, name := ["early"], output := "out"
    originStore := "local", placements := #[first, other] } : NamedEvaluationMaterialization.Rule)
  let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, oneCpu⟩
  let managed := serviceTarget "managed"
  -- 1. Provision demo/a with fresh source_a, ledger_a, and shared managed fleet.
  let cfgA := Json.mkObj [
    ("source", toJson (serviceTarget "source_a")), ("ledger", toJson (serviceTarget "ledger_a")),
    ("managed", toJson managed), ("host", "localhost"), ("port", toJson port.toNat),
    ("evaluationPlacement", toJson placement), ("realizationResourceLimits", toJson destLimits),
    ("rule", toJson (ruleFor "lane-a")), ("groupedManaged", true), ("reserveWhileCold", true),
    ("scalerElection", true), ("invocationRange", rangePin "lane-a"),
    ("project", "demo"), ("jobset", "a")]
  let setupA := (directory / "setup-a.json").toString
  IO.FS.writeFile setupA cfgA.compress
  let outA ← IO.Process.output {cmd := setup, args := #[setupA]}
  check (outA.exitCode == 0) s!"setup demo/a failed: {outA.stderr}"
  let receiptA ← IO.ofExcept (Json.parse outA.stdout)
  let pathA := (directory / "receipt-a.json").toString
  IO.FS.writeFile pathA receiptA.compress
  let queueA ← IO.ofExcept (receiptA.getObjVal? "managedWarmQueue")
  let destA ← IO.ofExcept (queueA.getObjVal? "destination")
  -- 2. Attach demo/b onto the EXACT SAME managed fleet database!
  let existingManaged := Json.mkObj [
    ("evaluationOrigin", ← IO.ofExcept (destA.getObjVal? "evaluationOrigin")),
    ("realizationOrigin", ← IO.ofExcept (destA.getObjVal? "realizationOrigin")),
    ("ledgerHistory", ← IO.ofExcept (destA.getObjVal? "ledgerHistory")),
    ("pool", ← IO.ofExcept (destA.getObjVal? "pool")),
    ("resourceLimits", ← IO.ofExcept (destA.getObjVal? "resourceLimits")),
    ("wireHistory", ← IO.ofExcept (queueA.getObjVal? "wireHistory")),
    ("scope", ← IO.ofExcept (queueA.getObjVal? "scope"))]
  let cfgB := Json.mkObj [
    ("source", toJson (serviceTarget "source_b")), ("ledger", toJson (serviceTarget "ledger_b")),
    ("managed", toJson managed), ("host", "localhost"), ("port", toJson port.toNat),
    ("evaluationPlacement", toJson placement), ("rule", toJson (ruleFor "lane-b")),
    ("groupedManaged", true), ("reserveWhileCold", true), ("scalerElection", true),
    ("invocationRange", rangePin "lane-b"), ("existingManaged", existingManaged),
    ("project", "demo"), ("jobset", "b")]
  let setupB := (directory / "setup-b.json").toString
  IO.FS.writeFile setupB cfgB.compress
  let outB ← IO.Process.output {cmd := setup, args := #["--attach-group", setupB]}
  check (outB.exitCode == 0) s!"attach demo/b failed: {outB.stderr}"
  let receiptB ← IO.ofExcept (Json.parse outB.stdout)
  let pathB := (directory / "receipt-b.json").toString
  IO.FS.writeFile pathB receiptB.compress
  let queueB ← IO.ofExcept (receiptB.getObjVal? "managedWarmQueue")
  -- Install rosters for both lanes.
  check ((← IO.Process.output {cmd := exe, args := #["--install-roster", pathA]}).exitCode == 0) "roster A"
  check ((← IO.Process.output {cmd := exe, args := #["--install-roster", pathB]}).exitCode == 0) "roster B"
  -- 3. Start ONE web-gateway portfolio serving BOTH demo/a and demo/b sharing managed!
  let gwPort ← unusedPort
  let memberFor := fun (jobset prof srcSvc : String) (q : Json) => Json.mkObj [
    ("project", "demo"), ("jobset", toJson jobset),
    ("groupedManaged", true), ("reserveWhileCold", true),
    ("remote", Json.mkObj [
      ("registry", Json.mkObj [("backend", "postgres"), ("executable", toJson psql),
        ("postgres", toJson (serviceTarget srcSvc))]),
      ("managedWarmQueue", q),
      ("evaluator", Json.mkObj [("authority", toJson id.val), ("host", "localhost"),
        ("port", toJson port.toNat), ("iets", toJson producer)]),
      ("profiles", Json.arr #[Json.mkObj [("project", "demo"), ("jobset", toJson jobset), ("profile", toJson prof)]])])]
  let jobObj := fun (name : String) => Json.mkObj [("project", "demo"), ("name", toJson name),
    ("source", toJson release.toString),
    ("selections", Json.arr #[Json.mkObj [("name", toJson (["early"] : List String)), ("output", "out")]])]
  let gwCfg := Json.mkObj [
    ("jobsets", Json.arr #[jobObj "a", jobObj "b"]),
    ("remote", Json.mkObj [
      ("managedWarmQueues", Json.arr #[memberFor "a" "lane-a" "source_a" queueA,
        memberFor "b" "lane-b" "source_b" queueB]),
      ("readinessBudgetMs", toJson 300)])]
  let gwFile := (directory / "gateway.json").toString
  IO.FS.writeFile gwFile gwCfg.compress
  let gwProc ← IO.Process.spawn {
    cmd := gateway, args := #[gwFile, toString gwPort.toNat],
    stdin := .null, stdout := .piped, stderr := .piped }
  try
    let mut ready := false
    for _ in [:50] do
      let r ← IO.Process.output {cmd := curl, args := #["-fsS", s!"http://127.0.0.1:{gwPort.toNat}/api/v1/ready"]}
      if r.exitCode == 0 then ready := true; break
      IO.sleep 100
    check ready "shared portfolio gateway did not become ready"
    let trig := fun (name tid : String) => do
      let r ← IO.Process.output {cmd := curl, args := #["-fsS", "--json",
        (Json.mkObj [("triggerId", toJson tid), ("force", true)]).compress,
        s!"http://127.0.0.1:{gwPort.toNat}/api/v1/jobsets/demo/{name}/trigger"]}
      check (r.exitCode == 0) s!"trigger {name} failed: {r.stderr}"
      let body ← IO.ofExcept (Json.parse r.stdout)
      IO.ofExcept (body.getObjValAs? Nat "runId")
    let runA ← trig "a" "shared-a"
    let runB ← trig "b" "shared-b"
    check (runA == 1 && runB == 1001) s!"expected disjoint invocation ranges (1, 1001), got ({runA}, {runB})"
  finally
    gwProc.kill
    discard <| gwProc.wait
  -- 4. Reconcile BOTH jobsets into the SAME managed database.
  IO.FS.writeFile (directory / "release.nix.report") "ready"
  let evalDir := directory / "eval"
  try
    listen evaluator evalCfg id evalDir port fun address => do
      for (recJson, recName, tok) in #[(receiptA, "rec-a.json", "shared-a"), (receiptB, "rec-b.json", "shared-b")] do
        let recFile := (evalDir / recName).toString
        IO.FS.writeFile recFile (recJson.setObjVal! "port" (toJson address.port.toNat)).compress
        let mut ok := false
        for _ in [:25] do
          let r ← IO.Process.output {cmd := exe, args := #[recFile, tok]}
          check (r.exitCode == 0) s!"reconcile {tok} failed: {r.stderr}"
          if r.stdout == "transferred\n" then ok := true; break
          IO.sleep 100
        check ok s!"failed to transfer {tok}"
  finally
    IO.FS.writeFile release "ready"
  -- 5. Schedule BOTH jobsets together via schedule-managed-warm-shared-group + HiGHS over DNS!
  let plannerPort ← unusedPort
  let plannerProc ← IO.Process.spawn {
    cmd := adviser, args := #[s!"127.0.0.1:{plannerPort.toNat}"],
    stdin := .null, stdout := .piped, stderr := .piped }
  try
    let mut ready := false
    for _ in [:50] do
      IO.sleep 100
      let probe ← IO.Process.output {cmd := curl, args := #["--http2-prior-knowledge", "-s",
        s!"http://127.0.0.1:{plannerPort.toNat}/"]}
      if probe.exitCode != 7 then ready := true; break
    check ready "HiGHS planner did not listen"
    let w1 ← unusedPort
    let w2 ← unusedPort
    let sharedCfg := Json.mkObj [
      ("groupedManaged", true), ("reserveWhileCold", true),
      ("lanes", Json.arr #[
        Json.mkObj [("project", "demo"), ("jobset", "a"), ("managedWarmQueue", queueA)],
        Json.mkObj [("project", "demo"), ("jobset", "b"), ("managedWarmQueue", queueB)]]),
      ("routes", Json.arr #[
        Json.mkObj [("claimant", "19"), ("host", "localhost"), ("port", toJson w1.toNat)],
        Json.mkObj [("claimant", "20"), ("host", "localhost"), ("port", toJson w2.toNat)]]),
      ("admissionBatch", toJson 2), ("realizationBatch", toJson 2),
      ("remotePlanner", Json.mkObj [("host", "localhost"), ("port", toJson plannerPort.toNat)])]
    let schedFile := (directory / "shared-schedule.json").toString
    IO.FS.writeFile schedFile sharedCfg.compress
    let res ← IO.Process.output {cmd := scheduler, args := #["schedule-managed-warm-shared-group", schedFile, "--once"]}
    check (res.exitCode == 0) s!"shared group schedule failed: {res.stderr}"
    let tx := (managed.connection psql).transaction
    let held ← tx "SELECT g.claimant::text FROM hydra_resource_reserved.recoverable_grants g JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation) WHERE s.held ORDER BY g.claimant" true
    check (held == "19\n20") s!"expected both cold workers charged across demo/a and demo/b, got: {held}"
  finally
    plannerProc.kill
    discard <| plannerProc.wait
  IO.println "Shared cold grouped fleet placed demo/a and demo/b concurrently via HiGHS"

def main (args : List String) : IO Unit := do
  if let ("shared" :: rest) := args then
    let [psql, services, setup, exe, scheduler, adviser, gateway, curl, dir, evaluator, producer] := rest
      | throw (IO.userError "usage: ManagedGroupInstallation shared ...")
    return ← sharedBurst psql services setup exe scheduler adviser gateway curl dir evaluator producer
  if let ("cold" :: rest) := args then
    let [psql, services, setup, exe, scheduler, adviser, gateway, curl, dir, evaluator, producer] := rest
      | throw (IO.userError "usage: ManagedGroupInstallation cold PSQL SERVICES SETUP RECONCILER SCHEDULER ADVISER GATEWAY CURL DIR EVALUATOR PRODUCER")
    return ← coldBurst psql services setup exe scheduler adviser gateway curl dir evaluator producer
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
      config.setObjVal! "reserveWhileCold" "true", config.setObjVal! "groupedManaged" false,
      config.setObjVal! "realizationResourceLimits" (.arr #[]),
      config.setObjVal! "realizationResourceLimits" (.arr #[.mkObj [("name", "a"), ("maximum", 1)]]),
      config.setObjVal! "groupedManaged" "true",
      config.setObjVal! "rule" (replace #[first, other, first]),
      config.setObjVal! "rule" (replace #[first, { other with claimant := 19 }]),
      config.setObjVal! "rule" (replace #[]),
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
      receipt.setObjVal! "managedSuccessorPolicy" (Json.mkObj [("repair", toJson false)]),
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
