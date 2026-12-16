import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.Evidence
import HydraCompletionPostgres.ResourceReserved
import HydraQueue.DurableQueue.RequestRange
import HydraQueuePostgres.HeldRound.Cursor
import HydraQueuePostgres.NamedRealizationConsumer.Round
import HydraQueuePostgres.RegistrationAdmission.Identity
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraSql.Batch
import HydraSqlPostgres.Service
import HydraWorker.LaunchDescriptor.Core
import HydraWorkerRecoveryPostgres.Evidence
import HydraWorkerRpc.WorkerDispatch.Grpc

/-! The operator provisions independent registration, reservation and
worker histories with one retained placement. A separate login runs only
the installed ordinary issuer. -/

open Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open PostgresAdmission.Identity
open Lean (Json toJson)

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 3⟩]

private def item (inner : String) : RealizationHandoff.SelectedIntent :=
  let evidence := Json.mkObj [("placements", toJson #[Json.mkObj [
    ("id", toJson "build"), ("worker", toJson "builder"),
    ("claimant", toJson (19 : UInt64)), ("operation", toJson (73 : UInt64)),
    ("descriptor", toJson inner),
    ("demand", toJson #[Json.mkObj [("name", toJson "cpu"), ("units", toJson 2)]])]])]
  ⟨⟨⟨1, 0⟩, ["build"], "out"⟩, 0, evidence.compress.toUTF8⟩

open NamedRealizationConsumer.Postgres (Target Round installOrigin installWorker)

private def install (source ledger : Postgres.Transaction) (c : Config)
    (dir : System.FilePath) (psql worker disabled system : String) : IO Unit := do
  let some host ← IO.getEnv "PGHOST" | throw (IO.userError "expected socket")
  let some user ← IO.getEnv "PGUSER" | throw (IO.userError "expected worker administrator")
  let port := (← IO.getEnv "PGPORT").getD "5432"
  let service := dir / "slot.conf"
  IO.FS.writeFile service s!"[child]\nhost={host}\nport={port}\ndbname=issuer_worker\nuser={user}\ntarget_session_attrs=read-write\n"
  let pool ← Hydra.Agent.RecoveryPostgres.openEvidenceService ⟨psql, service, "child"⟩ "child" 1
  let some pin := pool.pool.store.lineage | throw (IO.userError "missing worker history")
  let token := Hydra.Sql.encodeBlob (← IO.getRandomBytes 32)
  let t : Target := ⟨pin.identity, token, "builder", 19⟩
  installOrigin source ledger c t
  installWorker source ledger c t pool
  HeldRound.Postgres.Cursor.provision ledger c.pin c.pool c.limits #[Round.role t]
  IO.FS.writeFile (dir / "worker-scope") s!"{pin.identity}:{token}"
  let boundary := dir / "boundary"
  discard <| IO.Process.run {cmd := worker, args := #["--init-managed-nix", boundary.toString]}
  let account := Json.mkObj [("backend", toJson "postgres"), ("executable", toJson psql),
    ("postgres", toJson (Hydra.Sql.Postgres.ServiceTarget.mk "child" service)),
    ("durableLaunches", toJson true), ("evidencedResults", toJson true),
    ("pool", toJson "child"), ("slots", toJson 1)]
  let managed := Json.mkObj [("directory", toJson boundary), ("systemdRun", toJson disabled)]
  let policy := Json.mkObj [("key", toJson "ci"), ("originStore", toJson "local"),
    ("targetStore", toJson "local"), ("storeDir", toJson "/nix/store"), ("systems", toJson #[system])]
  IO.FS.writeFile (dir / "worker.json") (Json.mkObj [("ledger", account), ("managedNix", managed),
    ("nix", toJson disabled), ("nixStore", toJson disabled), ("launchScopes", toJson #[policy])]).compress

open Std.Async Std.Net in
private def listener (worker : String) (dir : System.FilePath)
    (visit : WorkerDispatch.ScopedTransport → IO Unit) : IO Unit := do
  let host := IPv4Addr.ofParts 127 0 0 1
  let socket ← TCP.Socket.Server.mk
  let port ← try
    socket.bind (.v4 ⟨host, 0⟩)
    pure (← socket.getSockName).port
  finally socket.close
  let child ← IO.Process.spawn {cmd := worker, args := #[(dir / "worker.json").toString, s!"127.0.0.1:{port}"]}
  try
    let deadline := (← IO.monoMsNow) + 10000
    repeat
      let peer ← TCP.Socket.Client.mk
      let connected ← try ((peer.connect (.v4 ⟨host, port⟩)).block).toBaseIO finally peer.close
      if connected.isOk then break
      if (← child.tryWait).isSome || (← IO.monoMsNow) ≥ deadline then
        throw (IO.userError "worker startup failed")
      IO.sleep 20
    visit (WorkerDispatch.ScopedTransport.viaGrpc
      (WorkerDispatch.ScopedTransport.endpointCall ⟨"127.0.0.1", port, 5000⟩))
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

private def dispatchRecovery (source ledger : Postgres.Transaction) (c : Config)
    (dir : System.FilePath) (psql worker inner : String) (seed : Bool)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) : IO Unit := do
  let [history, token] := (← IO.FS.readFile (dir / "worker-scope")).splitOn ":"
    | throw (IO.userError "missing worker pins")
  let service : Hydra.Sql.Postgres.Service := ⟨psql, dir / "slot.conf", "child"⟩
  let authority := Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixed service.client
  let pool ← Postgres.Evidence.reopenManagedPool authority "child" 1 history
  let t : Target := ⟨history, token, "builder", 19⟩
  let slot := pool.pool.store
  check ((← pool.readActivation) == token && (← slot.held).isEmpty &&
    (← slot.dispatch call.key).isNone) "admission dispatched work"
  if seed then return
  let origin ← ResourceReservedPostgres.reopen ledger c.pool c.limits c.pin.identity
  let expected : Hydra.Agent.Control.DispatchHandle := ⟨call.key, ⟨call.operation, 0, 0, inner⟩⟩
  let verify := do
    check ((← origin.authority.held) == #[(call.key, 0)] && (← origin.capacity).map (·.held) == #[2] &&
      decide ((← origin.authority.dispatch call.key) = some ⟨73, 19, 0, call.request.descriptor⟩) &&
      (← slot.held) == #[(call.key, 0)] && decide ((← slot.dispatch call.key) = some expected.dispatch))
      "changed original dispatch, worker slot or named charge"
    let .unrecorded ← pool.journal.read call.key expected.dispatch
      | throw (IO.userError "launch permission consumed")
  -- Only the scan discovers the key. The first pass stops after slot acquisition.
  let prepared ← IO.mkRef (none : Option Hydra.Agent.Control.DispatchHandle)
  let sent ← IO.mkRef false
  let round : Round := ⟨source, ledger, c, t, pool,
    ⟨fun h => do
      prepared.set (some h)
      throw (IO.userError "stop before first send"), fun _ _ => false⟩,
    ⟨fun _ _ _ => do
      sent.set true
      return .error .launchRejected⟩⟩
  check (!(← (round.runOnce 1).toBaseIO).isOk && decide ((← prepared.get) = some expected) &&
    !(← sent.get)) "missed interruption before Bind"
  verify
  let wrong := Hydra.Sql.encodeBlob (← IO.getRandomBytes 32)
  check (wrong != token) "expected distinct activation"
  for pass in [:2] do
    listener worker dir fun rpc => do
      let trace ← IO.mkRef (#[] : Array String)
      let client : WorkerDispatch.ScopedTransport := ⟨fun scope h cmd => do
        unless scope == token && decide (h = expected) do
          trace.modify (·.push "changed")
          return .error .scopeRejected
        -- Forward Start only under a foreign activation. No Nix execution.
        let answer ← rpc.send (if cmd == .start then wrong else scope) h cmd
        match cmd, answer with
        | .bind, .ok (.binding .bound) =>
          trace.modify (·.push "bound")
          if pass == 0 then return .error (.unobserved (IO.userError "lost Bind reply"))
        | .observe, .ok (.observation (some snap)) =>
          if snap.phase == .pending && snap.localReply.isNone then trace.modify (·.push "pending")
          else trace.modify (·.push "unexpected snapshot")
        | .start, .error .scopeRejected => trace.modify (·.push "rejected")
        | _, _ => trace.modify (·.push "unexpected")
        return answer⟩
      let retry := {round with
        policy.prepare := fun h => check (decide (h = expected)) "changed preparation"
        transport := client}
      let wanted := if pass == 0 then #["bound"] else #["bound", "pending", "rejected"]
      let result ← (retry.runOnce 1).toBaseIO
      check (!result.isOk && (← trace.get) == wanted) s!"unexpected worker trace {← trace.get}"
      verify

private def setup (source ledger : Postgres.Transaction) (dir : System.FilePath)
    (psql worker disabled system inner : String) : IO Unit := do
  let store ← ResourceReservedPostgres.openWith ledger "ordinary" limits
  let some pin := store.authority.lineage | throw (IO.userError "missing history")
  let origin ← freshOrigin
  let config : Config := ⟨pin, origin, "ordinary", limits, #[]⟩
  discard <| PostgresJobsetRunRegistry.openWith source
  let registry ← PostgresRealizationRegistration.openWith source firstRealization lastRealization
  provisionSource source config
  provisionLedger source ledger config
  provisionCaller source ledger config
  provisionEnrollment source ledger config
  install source ledger config dir psql worker disabled system
  let .registered _ ← registry.ensure (item inner) | throw (IO.userError "missing realization")
  discard <| ledger "CREATE ROLE named_issuer LOGIN;
    GRANT USAGE ON SCHEMA hydra_resource_reserved, hydra_grant_proposals TO named_issuer;
    GRANT SELECT, INSERT, UPDATE ON ALL TABLES IN SCHEMA hydra_resource_reserved, hydra_grant_proposals
      TO named_issuer;
    REVOKE INSERT, UPDATE ON hydra_resource_reserved.proposal_enrollment FROM named_issuer" false
  discard <| source "GRANT USAGE ON SCHEMA hydra_jobset_run_registry, hydra_realization_registration
      TO named_issuer;
    GRANT SELECT ON ALL TABLES IN SCHEMA hydra_jobset_run_registry, hydra_realization_registration
      TO named_issuer;
    GRANT SELECT ON SEQUENCE hydra_jobset_run_registry.invocations TO named_issuer" false
  let some host ← IO.getEnv "PGHOST" | throw (IO.userError "expected socket")
  let port := (← IO.getEnv "PGPORT").getD "5432"
  let service := fun name db => s!"[{name}]\nhost={host}\nport={port}\ndbname={db}\nuser=named_issuer\n"
  IO.FS.writeFile (dir / "issuer.conf") (
    service "issuer_source" "issuer_source" ++ "target_session_attrs=read-write\n" ++
    service "issuer_ledger" "issuer_ledger" ++ "target_session_attrs=read-write\n" ++
    service "readonly" "issuer_source" ++ "options=-cdefault_transaction_read_only=on\n")
  IO.FS.writeFile (dir / "issuer.pins") s!"{pin.identity}:{origin.evaluation}:{origin.realization}"

private def snapshot (ledger : Postgres.Transaction) :=
  ledger "SELECT json_build_array(
    (SELECT json_agg(t) FROM hydra_resource_reserved.registration_cursor t),
    (SELECT json_agg(t) FROM hydra_grant_proposals.calls t),
    (SELECT json_agg(t) FROM hydra_resource_reserved.recoverable_requests t),
    (SELECT json_agg(t) FROM hydra_resource_reserved.recoverable_grants t),
    (SELECT json_agg(t) FROM hydra_resource_reserved.slot_grants t))" true

private def event (out : IO.Process.Output) (stage status : String) : IO Json := do
  for line in out.stdout.splitOn "\n" do
    if line.isEmpty then continue
    let row ← IO.ofExcept (Json.parse line)
    if row.getObjValAs? String "stage" == .ok stage && row.getObjValAs? String "status" == .ok status then
      check (row.getObjValAs? String "request" == .ok (toString firstRealization) &&
        row.getObjValAs? String "generation" == .ok "0" && row.getObjValAs? String "operation" == .ok "73")
        "changed proposal identity"
      return row
  throw (IO.userError s!"missing {stage} {status}: {out.stderr} {out.stdout}")

def main (args : List String) : IO Unit := do
  let [phase, runner, psql, lost, directory, worker, disabled, system] := args | throw (IO.userError "expected issuer fixture arguments")
  let seed := phase == "seed"
  check (seed || phase == "recover") "unexpected phase"
  let dir := System.FilePath.mk directory / "issuer-recovery"
  let inner ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"ci", "/nix/store/demo.drv", "out", some "/nix/store/demo", some "/nix/store", some "local", some "local"⟩)
  let source := Postgres.transactionOn {cmd := psql, args := #["-d", "issuer_source"]}
  let ledger := Postgres.transactionOn {cmd := psql, args := #["-d", "issuer_ledger"]}
  if seed then
    IO.FS.createDirAll dir
    setup source ledger dir psql worker disabled system inner
  let [history, evaluation, realization] := (← IO.FS.readFile (dir / "issuer.pins")).splitOn ":"
    | throw (IO.userError "missing issuer pins")
  let service := fun name => toJson (Hydra.Sql.Postgres.ServiceTarget.mk name (dir / "issuer.conf"))
  let config := Json.mkObj [
    ("registry", service "issuer_source"), ("ledger", service "issuer_ledger"),
    ("evaluationOrigin", toJson evaluation), ("realizationOrigin", toJson realization),
    ("evaluationScopes", toJson (#[] : Array String)), ("ledgerHistory", toJson history),
    ("pool", toJson "ordinary"), ("resourceLimits", toJson limits), ("admissionBatch", toJson 1)]
  let file := dir / "issuer.json"
  let run := fun (cfg : Json) client => do
    IO.FS.writeFile file cfg.compress
    IO.Process.output {cmd := runner, args := #[client, "unused", "unused", "reconcile", file.toString, "--once"]}
  let before ← snapshot ledger
  let readOnly ← run (config.setObjVal! "registry" (service "readonly")) psql
  check (readOnly.exitCode != 0 && readOnly.stderr.contains "expected a writable primary" &&
    (← snapshot ledger) == before) "read-only source alias was not rejected before effects"
  let stale ← freshOrigin
  for (field, bad) in [("evaluationOrigin", toJson stale.evaluation), ("ledgerHistory", toJson (evaluation.take 32).toString),
      ("evaluationScopes", toJson #["extra"]), ("registry", service "issuer_ledger"),
      ("ledger", service "issuer_source"), ("worker", toJson "builder"), ("admissionBatch", toJson 0)] do
    check ((← run (config.setObjVal! field bad) psql).exitCode != 0) s!"accepted changed {field}"
    check ((← snapshot ledger) == before) "invalid configuration moved the cursor, journal or authority"
  let store ← ResourceReservedPostgres.reopen ledger "ordinary" limits history
  let some pin := store.authority.lineage | throw (IO.userError "missing reopened history")
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨inner, #[⟨"cpu", 2⟩]⟩)
  let call : Hydra.GrantProposal.Call UInt64 UInt64 String :=
    ⟨⟨firstRealization, 0⟩, 73, ⟨19, none, descriptor⟩⟩
  let pending := ledger "SELECT count(*) FROM hydra_grant_proposals.calls WHERE receipt IS NULL" true
  if seed then
    let skipped ← run config psql
    check (skipped.exitCode == 0) skipped.stderr
    let row ← event skipped "authorization" "deferred"
    check (row.getObjValAs? String "reason" == .ok "policy" &&
      (← store.authority.held).isEmpty && (← pending) == "0") "unenrolled call was prepared or granted"
    retain source ledger ⟨pin, ⟨evaluation, realization⟩, "ordinary", limits, #[]⟩ call
      ⟨.realization (item inner), "build", "builder"⟩
    let dropped ← run config lost
    check (dropped.exitCode != 0 && (← pending) == "1") "lost reply was treated as settled"
    discard <| event dropped "submission" "submissionUncertain"
  else
    check ((← pending) == "1") "pending call lost across restart"
    let recovered ← run config psql
    check (recovered.exitCode == 0) recovered.stderr
    let row ← event recovered "recovery" "grantReceipt"
    check (row.getObjValAs? String "assignment" == .ok "0" &&
      row.getObjValAs? String "journalSettlement" == .ok "settled") "missing recovered grant"
    let again ← run config psql
    check (again.exitCode == 0 && (← ledger "SELECT receipt FROM hydra_grant_proposals.calls" true) == "0")
      "journal lost the receipt on replay"
  let some dispatch ← store.authority.dispatch call.key | throw (IO.userError "missing dispatch")
  check (dispatch.operation == 73 && dispatch.claimant == 19 && dispatch.assignment == 0 &&
    dispatch.descriptor == descriptor && (← store.authority.held) == #[(call.key, 0)] &&
    (← store.capacity).map (·.held) == #[2]) "changed assignment, dispatch or charges"
  check ((← ledger "SELECT to_regclass('hydra_resource_reserved.launches') IS NULL" true) == "t")
    "ordinary admission installed a launch ledger"
  dispatchRecovery source ledger ⟨pin, ⟨evaluation, realization⟩, "ordinary", limits, #[]⟩
    dir psql worker inner seed call
