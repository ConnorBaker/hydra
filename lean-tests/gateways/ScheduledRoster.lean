import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluationSQLite.JournalAuthority
import HydraWeb.Jobsets.Durable
import HydraElasticityPostgres.Managed
import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraTestSupport.Assertions

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Evaluator RemoteEvaluationWork Std.Async Std.Net
open NamedEvaluationMaterialization.Postgres PostgresAdmission.Identity
open Hydra.TestSupport (check reject)

-- A checked scope cannot be paired with a fabricated verifier.
example (t : Roster.Traversal) : Roster.Traversal := by
  fail_if_success constructor
  exact t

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

def main (args : List String) : IO Unit := do
  let [psql, services, exe, dir, sqlite, evaluator, producer] := args
    | throw (IO.userError "expected psql services reconciler directory sqlite evaluator producer")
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
  let tx := ((service "evaluation").connection psql).transaction
  let target := ((service "destination").connection psql).transaction
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]
  let store ← ResourceReservedPostgres.openWith tx "evaluation" limits
  let some ep := store.authority.lineage | throw (IO.userError "missing evaluation ledger")
  let scope := (toJson ("demo", "ci")).compress
  let e : Config := ⟨ep, ← freshOrigin, "evaluation", limits, #[scope], none, none⟩
  prepare tx e .ordinary
  let pin := fun c => String.ofList (List.replicate 64 c)
  let fleet ← WarmPool.Postgres.Managed.provision target ⟨"", pin 'b', "warm", limits, pin 'c', #[19]⟩
  let pool ← WarmPool.Postgres.Managed.reopen target fleet 19
  let some dp := pool.store.lineage | throw (IO.userError "missing destination ledger")
  let d : Config := ⟨dp, ← freshOrigin, "warm", limits, #[], none, none⟩
  prepare target d .managedWarm
  let rule : NamedEvaluationMaterialization.Rule :=
    { authority := id.val, profile := "source", name := ["early"], output := "out"
      originStore := "local", placements := #[{
        id := "early", worker := "builder", operation := 81, claimant := 19, profile := "ci",
        targetStore := "local", demand := #[⟨"cpu", 1⟩] }] }
  let link : ManagedWarm.Link := ⟨⟨tx, tx, e⟩, ⟨target, target, d⟩, fleet.route 19, rule⟩
  ManagedWarm.install link
  let c : Roster.Config := ⟨link, scope, ⟨"eval", 3, 4, #[⟨"cpu", 1⟩]⟩, false, none⟩
  let source ← Scheduled.registry link.evaluator
  let queue := Json.mkObj [("evaluator", history (service "evaluation") e),
    ("destination", history (service "destination") d), ("wireHistory", toJson fleet.wireHistory),
    ("scope", toJson fleet.scope), ("evaluationPlacement", toJson c.placement), ("rule", toJson rule)]
  let settings := Json.mkObj [("project", "demo"), ("jobset", "ci"), ("managedWarmQueue", queue)]
  let client := (settings.setObjVal! "host" "127.0.0.1").setObjVal! "port" (toJson port.toNat)
  IO.FS.writeFile file client.compress
  let setup := (directory / "install.json").toString
  let invoke := fun args => IO.Process.output {cmd := exe, args}
  let once := invoke #["--visit-roster", file]
  check ((← once).exitCode != 0) "missing cursor silently installed"
  let install := fun (json : Json) => do
    IO.FS.writeFile setup json.compress
    invoke #["--install-roster", setup]
  let changedRule := {rule with authority := "hydra-journal-v1:" ++ pin 'e'}
  let changed := settings.setObjVal! "managedWarmQueue" (queue.setObjVal! "rule" (toJson changedRule))
  let wrong ← install changed
  check (wrong.exitCode != 0 && wrong.stderr.contains "scheduled transfer policy differs")
    "installation did not check the original journal policy"
  check ((← install (settings.setObjVal! "jobset" "other")).exitCode != 0)
    "installation accepted a foreign jobset"
  let installed ← install settings
  check (installed.exitCode == 0) installed.stderr
  reject (c.traversal.install)
  for invalid in [settings, client.setObjVal! "host" "invalid..svc", client.setObjVal! "port" (toJson 0),
      client.setObjVal! "deadlineMs" (toJson 0), client.setObjVal! "reportReconstructionBytes" "invalid"] do
    IO.FS.writeFile setup invalid.compress
    check ((← invoke #["--visit-roster", setup]).exitCode != 0)
      "empty scan accepted a missing or invalid evaluator route"
    let denied ← invoke #[setup, "missing"]
    check (denied.exitCode != 0 && !denied.stderr.contains "missing scheduled trigger")
      "exact visit reached the trigger registry without a valid evaluator route"
  -- Configuration alone supplies no evidence of the DNS answer or peer.
  for host in ["hydra-evaluator", "hydra-evaluator.hydra.svc.cluster.local"] do
    IO.FS.writeFile setup (client.setObjVal! "host" (toJson host)).compress
    let result ← invoke #["--visit-roster", setup]
    check (result.exitCode == 0 && result.stdout == "empty\n") s!"invalid service route: {result.stderr}"
  let empty ← once
  check (empty.exitCode == 0 && empty.stdout == "empty\n") s!"expected empty roster: {empty.stderr}"
  for wrong in [{c with scope := "other"}, {c with placement.operation := 9},
      {c with trustDirectSuccess := true}, {c with link.route.scope := fleet.wireHistory},
      {c with link.evaluator.config.origin.evaluation := pin 'd'}] do
    reject (wrong.traversal.next)
  let endpoint := Protected.grpc id 4 address
  NamedEvaluationConsumer.Postgres.provision tx tx e #[Endpoint.bound endpoint]
  let job : Hydra.Web.Jobsets.Jobset := {
    project := "demo", name := "ci", source := profile.source
    selections := #[⟨rule.name, rule.output⟩] }
  let service ← Hydra.Web.Jobsets.openDurable #[job] source fun _ => do
    return {profile := profile.key, journalSource := profile.binding producer,
            authority := some id.val, operation := some (← IO.getRandomBytes 32)
            historyEpoch := some (← Hydra.Web.Jobsets.freshEpoch true)}
  let add := fun (token : String) => do
    let placement := if token == "unavailable" then {c.placement with operation := 9} else c.placement
    let registered := service.withField "evaluationPlacement" (toJson placement) fun json =>
      discard (EvaluationEnrollment.Schedule.decode json)
    let .accepted receipt false ← registered.register ("demo", "ci") token false
      | throw (IO.userError "registration failed")
    return receipt.attempt.invocation
  -- The same scope has IDs 7 and 42. Invocation 8 belongs to another
  -- jobset and can be neither an anchor nor a cut for this traversal.
  discard <| tx "SELECT setval('hydra_jobset_run_registry.invocations', 7, false)" false
  let first ← add "unavailable"
  let foreign ← PostgresJobsetRunRegistry.recoverWith tx
  let .accepted other ← foreign.ensure "foreign".toUTF8 "x".toUTF8 "x".toUTF8 "x".toUTF8
    | throw (IO.userError "missing foreign row")
  discard <| tx "SELECT setval('hydra_jobset_run_registry.invocations', 42, false)" false
  let second ← add "ready"
  check (first == 7 && other.attempt.invocation == 8 && second == 42) "expected sparse invocations"
  let witness := PostgresJobsetRunRegistry.firstThroughUsing (read tx e) scope.toUTF8
  reject (witness 0 8)
  reject (witness 8 second)
  reject (witness 0 41)
  let some old ← c.traversal.next | throw (IO.userError "missing initial page")
  check (old.trigger.run.attempt.invocation == first && old.through == second) "wrong first row"
  -- Omit the actual minimum only from the candidate subquery. Row 42
  -- passes the range and point checks but disagrees with the witness.
  let skipFirst : Sql.Postgres.Transaction := fun sql ro =>
    tx (sql.replace "ORDER BY invocation LIMIT 1" "ORDER BY invocation LIMIT 1 OFFSET 1") ro
  let (least, rows) ← PostgresJobsetRunRegistry.firstThroughUsing (read skipFirst e) scope.toUTF8 0 second
  let (token, run) ← IO.ofExcept (Roster.select 0 second rows)
  check (least == first && run.attempt.invocation == second) "failed to isolate candidate omission"
  discard <| Scheduled.lookup link.evaluator ⟨scope, token, run⟩
  let called ← IO.mkRef false
  let .error fault ← (({c with link.evaluator.source := skipFirst} : Roster.Config).traversal.runOnce fun _ => do
    called.set true
    return false).toBaseIO | throw (IO.userError "accepted skipped row")
  check (fault.toString.contains "skipped scheduled registration" && !(← called.get))
    "skipped row reached the visitor or failed for the wrong reason"
  let skipAll : Sql.Postgres.Transaction := fun sql ro =>
    tx (sql.replace "ORDER BY invocation LIMIT 1" "ORDER BY invocation LIMIT 1 OFFSET 2") ro
  reject (({c with link.evaluator.source := skipAll} : Roster.Config).traversal.next)
  let some again ← c.traversal.next | throw (IO.userError "lost registration after refusal")
  check (again.saved.after.isNone && again.trigger.run.attempt.invocation == first)
    "cursor moved past an unverified page"
  let fail := do
    let failed ← once
    check (failed.exitCode != 0 && failed.stderr.contains "visit failed (advanced)" &&
      failed.stderr.contains "changed scheduled evaluation placement" &&
      failed.stdout.contains s!"invocation {first} advanced") s!"lost failed visit: {failed.stderr}"
  fail
  let late ← add "late"
  let config := directory / "evaluator.json"
  IO.FS.writeFile config (Json.mkObj [("journal", toJson journal), ("sqlite", toJson sqlite),
    ("iets", toJson producer), ("profiles", toJson #[profile]), ("prelaunchAuthority", toJson id.val)]).compress
  let child ← IO.Process.spawn {cmd := evaluator, args := #[config.toString, s!"127.0.0.1:{port}"]}
  try
    for _ in [:100] do
      if (← child.tryWait).isSome then throw (IO.userError "evaluator exited before readiness")
      if (← Hydra.Evaluator.Grpc.readPageAtAuthority address id ⟨101, 0⟩ 0 1).isOk then break
      IO.sleep 40
    let pending ← once
    check (pending.exitCode == 0 && pending.stdout == s!"invocation {second} advanced\npending\n")
      s!"missing independent visit: {pending.stderr} {pending.stdout}"
    let exact ← invoke #[file, "ready"]
    check (exact.exitCode == 0 && exact.stdout == "pending\n" && (← store.authority.held).size == 1)
      s!"direct replay changed the grant: {exact.stderr}"
    fail
    -- Pad one valid answer beyond the unary page. Only the reader's
    -- budget changes across visits. Neither ledger nor the producer restarts.
    let charged ← store.authority.held
    IO.FS.writeFile (directory / "release.nix.range") "pad"
    IO.FS.writeFile (directory / "release.nix.report") "ready"
    let attempt : Journal.Attempt := ⟨second, 0⟩
    let retained := do
      let sql := s!"SELECT length(report),hex(sha3(report,256)) FROM hydra_eval_reports
        JOIN hydra_eval_attempts USING(invocation,number)
        WHERE invocation={second} AND number=0 AND ordinal=0 AND outcome IS NULL"
      let result ← IO.Process.run {cmd := sqlite, args := #["-readonly", "-cmd", ".timeout 5000", journal.toString, sql]}
      return result.trimAscii.toString
    for _ in [:200] do
      unless (← retained).isEmpty do break
      IO.sleep 50
    let original ← retained
    let [count, _] := original.splitOn "|" | throw (IO.userError "missing open range report")
    let some size := count.toNat? | throw (IO.userError "invalid report size")
    check (size > Hydra.Evaluator.Grpc.maxPageBytes && size ≤ Hydra.Evaluator.Grpc.maxReportBytes)
      "expected a report between the page and default reconstruction limits"
    let budget := fun (n : Nat) => IO.FS.writeFile file
      (client.setObjVal! "reportReconstructionBytes" (toJson n)).compress
    budget (size - 1)
    for args in [#[file, "ready"], #["--visit-roster", file]] do
      let refused ← invoke args
      check (refused.exitCode != 0 && refused.stderr.contains "complete bounded byte range")
        s!"unexpected range refusal: {refused.stdout} {refused.stderr}"
      check (decide ((← store.authority.held) = charged) &&
        (← PostgresRealizationRegistration.byAttemptUsing (read target d) attempt).isEmpty)
        "refused range lost the hold or registered a child"
    -- Finish the traversal without starting another evaluator.
    let some pendingLate ← c.traversal.runOnce (fun _ => pure false) | throw (IO.userError "lost late trigger")
    check (pendingLate.invocation == late && pendingLate.advanced) "failed roster visit skipped the next trigger"
    fail
    budget size
    let retried ← once
    check (retried.exitCode == 0 && retried.stdout == s!"invocation {second} advanced\ntransferred\n")
      s!"exact budget failed in roster: {retried.stderr} {retried.stdout}"
    let registered := target s!"SELECT request_id::text || ':' || encode(sha256(evidence),'hex')
      FROM hydra_realization_registration.bindings WHERE invocation='{second}' AND attempt='0' AND ordinal='0'" true
    let firstChild ← registered
    check (!firstChild.isEmpty) "no selected child after roster retry"
    let confirmed ← invoke #[file, "ready"]
    check (confirmed.exitCode == 0 && confirmed.stdout == "transferred\n")
      s!"exact budget failed in direct visit: {confirmed.stderr} {confirmed.stdout}"
    check ((← retained) == original && (← registered) == firstChild && decide ((← store.authority.held) = charged))
      "changed open report, selected child or original hold after retry"
    IO.println s!"Both scheduled readers refused {size - 1} bytes and transferred at {size}"
  finally
    IO.FS.writeFile (directory / "release.nix.report") "ready"
    IO.FS.writeFile release "ready"
    if (← child.tryWait).isNone then child.kill
    discard child.wait
  let calls ← IO.mkRef #[]
  let visit := fun token => do
    calls.modify (·.push token)
    if token == "unavailable".toUTF8 then throw (IO.userError "unavailable")
    return token == "ready".toUTF8
  let one := fun (n : UInt64) (status : Option Bool) => do
    let some result ← c.traversal.runOnce visit | throw (IO.userError "expected registration")
    check (result.advanced && result.invocation == n && result.outcome.toOption == status)
      s!"wrong result at {n}"
  -- The successful retry already consumed second on this traversal.
  one late (some false)
  let some prior ← c.traversal.next | throw (IO.userError "missing completed cut")
  let some lost ← c.traversal.runOnce (fun token => do
    one first none
    visit token) | throw (IO.userError "missing overlapping attempt")
  check (!lost.advanced && lost.invocation == first && lost.outcome.toOption.isNone) "stale comparison won"
  one second (some true)
  one late (some false)
  let some current ← c.traversal.next | throw (IO.userError "missing recurring cut")
  check (prior.saved.after == current.saved.after &&
    !(← prior.saved.advance (c.traversal.marker (first, late)))) "stale comparison won after marker recurrence"
  let row := (current.trigger.token, current.trigger.run)
  for rows in [#[], #[row, row]] do
    reject (IO.ofExcept (Roster.select 0 late rows))
  reject (IO.ofExcept (Roster.select first late #[row]))
  reject (Scheduled.lookup link.evaluator {current.trigger with token := "ready".toUTF8})
  check (!(← old.saved.advance (c.traversal.marker (first, second)))) "stale initial cursor won"
  check ((← calls.get) == #["late", "unavailable",
    "unavailable", "ready", "late"].map String.toUTF8) "trigger skipped or duplicated"
  IO.println "Scheduled visits wrapped, retried a refusal, lost a stale comparison and found a late trigger"
  -- Give the caller the same error on either side of one comparison.
  -- Both visitors fail. Only the second comparison changes the revision.
  calls.set #[]
  let interrupted := fun (commit : Bool) => do
    let hidden : Sql.Postgres.Transaction := fun sql ro => do
      if !ro && sql.contains "moved AS (" then
        if commit then
          check ((← tx sql ro) == "advanced") "comparison did not commit"
        throw (IO.userError "unavailable cursor reply")
      tx sql ro
    let .error cause ← (({c with link.evaluator.writer := hidden} : Roster.Config).traversal.runOnce visit).toBaseIO
      | throw (IO.userError "unexpected caller acknowledgement")
    check (cause.toString == "unavailable cursor reply") s!"unexpected roster failure {cause}"
  interrupted false
  let some unchanged ← c.traversal.next | throw (IO.userError "missing retry after interruption")
  check (unchanged.saved.after == current.saved.after && unchanged.trigger.run.attempt.invocation == first)
    "an unsent comparison advanced the cursor"
  interrupted true
  check (!(← unchanged.saved.advance (c.traversal.marker (first, late)))) "lost reply allowed a stale revision"
  let appended ← add "appended"
  let some resumed ← c.traversal.next | throw (IO.userError "missing unfinished traversal")
  check (resumed.saved.after == some (c.traversal.marker (first, late)) && resumed.through == late &&
    resumed.trigger.run.attempt.invocation == second) "lost comparison reply changed the traversal cut"
  let .error middle ← (({c with link.evaluator.source := skipFirst} : Roster.Config).traversal.runOnce visit).toBaseIO
    | throw (IO.userError "omitted middle row advanced the cursor")
  check (middle.toString.contains "skipped scheduled registration") "middle omission failed for another reason"
  one second (some true)
  one late (some false)
  let some wrapped ← c.traversal.next | throw (IO.userError "missing next traversal")
  check (wrapped.through == appended && wrapped.trigger.run.attempt.invocation == first)
    "append did not enter the next traversal"
  check ((← calls.get) == #["unavailable", "unavailable", "ready", "late"].map String.toUTF8)
    "wrong visits after interrupted cursor comparisons"
