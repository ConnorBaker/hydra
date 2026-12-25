import HydraCompletionApi.ResourceReservation.Json
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed
import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
import HydraSqlPostgres.Service
import HydraWorkerRpc.Grpc.RouteCheck

/-!
Real PostgreSQL integration test for `H14` cross-version pre-join recovery replay:
reproduces the `04b6476b6` -> current `cutover.py` scenario where `prejoin_recoveries`
contains recovered operations `301` and `302` *without* a corresponding row in
`prejoin_incidents`.

1. **Idle case** (claimant `22`):
   - Seed `prejoin_recoveries` rows for ops `301` and `302` (`mode = "host-termination"`,
     `evidence = proof22`) with no `prejoin_incidents` table/row present.
   - Register reachable replacement `worker-22-boot-2`.
   - Conflicting `mode` on `(22, proof22)` refuses with `conflicting prejoin recovery evidence`
     without creating a `prejoin_incidents` row.
   - First replay of `(22, "host-termination", proof22)` migrates the legacy rows into
     `prejoin_incidents` (`observed_worker IS NULL`, `closed_idle_gate = false`,
     `never_admitted = false`) and returns `replayed = true`, `retired = []`,
     `reconciled = [301, 302]`, `closedIdleGate = false`.
   - `inspectGroup` still shows `admitted = "worker-22-boot-2"` and `live = "worker-22-boot-2"`.
   - Conflicting `neverAdmitted = true` after migration refuses with
     `conflicting prejoin recovery evidence`.
   - Second replay with matching flags succeeds idempotently.
2. **Busy case** (claimant `23`, fresh legacy `prejoin_recoveries`-only state with zero
   `prejoin_incidents` rows for `23`):
   - Seed `prejoin_recoveries` rows for ops `301` and `302` (`mode = "host-termination"`,
     `evidence = proof23`).
   - Register reachable replacement `worker-23-boot-2`.
   - Grant operation `303` (`true:no-launch`).
   - Conflicting `mode` on `(23, proof23)` refuses without closing the gate or touching `303`.
   - First replay of `(23, "host-termination", proof23)` migrates the legacy rows and returns
     `replayed = true`, `retired = []`, `reconciled = [301, 302]`, `closedIdleGate = false`,
     leaving `worker-23-boot-2` admitted/live and `303` at `true:no-launch`.
   - A genuinely new incident with distinct evidence on `23` retires `303` cleanly.
-/

open Lean (Json)
open Hydra Hydra.Agent Hydra.Completion Hydra.Controller
open Hydra.Controller.WarmPool.Postgres
open Hydra.Controller.SchedulerPostgresHost.Group
open Std.Async Std.Net

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def rejectContaining (op : IO α) (needle reason : String) : IO Unit := do
  match ← op.toBaseIO with
  | .ok _ => throw (IO.userError s!"{reason}: unexpectedly succeeded")
  | .error e =>
    check (e.toString.contains needle) s!"{reason}: expected '{needle}' in '{e}'"

private def serve (callback : IO H2.StreamHandler) (run : UInt16 → IO Unit) : IO Unit := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    socket.listen 8
    let .v4 address ← socket.getSockName | throw (IO.userError "expected a loopback socket")
    let first ← socket.accept.asTask
    let task ← IO.asTask (prio := .dedicated) (do
      let mut pending := first
      repeat
        let connection ← Async.ofAsyncTask pending
        pending ← socket.accept.asTask
        background (prio := .dedicated) do
          try
            H2.serveTransportAsync (H2.tcpTransportAsync connection) (← callback)
          finally
            connection.close : Async Unit).block
    try run address.port finally IO.cancel task
  finally
    socket.close

private def mkRouteServer (fleet : WarmPool.Postgres.Config) (claimant : UInt64) (actor : WorkerInstance) :
    IO H2.StreamHandler := do
  let authority : Agent.Grpc.RouteAuthority := ⟨pure (fleet.wireHistory, some fleet.scope), claimant⟩
  let server := Agent.Grpc.RouteCheck.registerInstance Grpc.Server.empty (some fleet.wireHistory) authority actor
  return server.handlerFor

private def checkReconciledOps (reconciled : Array Json) (expected : List String) (label : String) : IO Unit := do
  let ops := reconciled.toList.map fun j => (j.getObjValAs? String "operation").toOption.getD ""
  check (ops == expected) s!"{label}: expected reconciled operations {expected}, got {ops}"

private def seedLegacyRecovery (tx : Sql.Postgres.Transaction) (pool : Managed.Pool)
    (claimant : UInt64) (reqA reqB : UInt64) (mode evidence : String) : IO Unit := do
  let descA ← IO.ofExcept (ResourceReservation.Binding.encode ⟨s!"d{claimant}a", #[⟨"cpu", 1⟩]⟩)
  let descB ← IO.ofExcept (ResourceReservation.Binding.encode ⟨s!"d{claimant}b", #[⟨"cpu", 1⟩]⟩)
  pool.store.reserve ⟨reqA, 0⟩
  pool.store.reserve ⟨reqB, 0⟩
  let .grant (.recorded (.granted 0)) ← pool.store.grant ⟨reqA, 0⟩ 301 ⟨claimant, none, descA⟩
    | throw (IO.userError s!"failed to grant 301 on claimant {claimant}")
  let .grant (.recorded (.granted 0)) ← pool.store.grant ⟨reqB, 0⟩ 302 ⟨claimant, none, descB⟩
    | throw (IO.userError s!"failed to grant 302 on claimant {claimant}")
  let table := Hydra.Completion.ResourceReservedPostgres.table
  let modeSql := Sql.Postgres.sqlUtf8Text mode
  let evSql := Sql.Postgres.sqlUtf8Bytes evidence
  discard <| tx s!"
    CREATE TABLE IF NOT EXISTS {table}.prejoin_recoveries (
      request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
      operation numeric(20,0) NOT NULL, claimant numeric(20,0) NOT NULL,
      mode text NOT NULL, evidence bytea NOT NULL,
      PRIMARY KEY (request_id, generation, operation));
    {Sql.Postgres.immutableTableTriggerSql table "retain_prejoin_recoveries" "retain_prejoin_recoveries" "prejoin_recoveries" "immutable prejoin recovery record" (ifMissing := true)}
    INSERT INTO {table}.launches (request_id, generation, assignment, state)
      VALUES ({reqA}, 0, 0, 'retired-unused'), ({reqB}, 0, 0, 'retired-unused');
    INSERT INTO {table}.prejoin_recoveries (request_id, generation, operation, claimant, mode, evidence)
      VALUES
        ({reqA}, 0, 301, {claimant}, {modeSql}, {evSql}),
        ({reqB}, 0, 302, {claimant}, {modeSql}, {evSql});
    UPDATE {table}.slot_grants SET held = false
      WHERE (request_id, generation, operation) IN (({reqA}, 0, 301), ({reqB}, 0, 302));
    SELECT 'seeded'" false

private def findMember (insp : Json) (claimant : UInt64) : IO Json := do
  let members ← IO.ofExcept (insp.getObjValAs? (Array Json) "members")
  match members.find? (fun j => (j.getObjValAs? UInt64 "claimant").toOption == some claimant) with
  | some m => pure m
  | none => throw (IO.userError s!"missing claimant {claimant} in inspectGroup")

private def firstRealization : UInt64 := 9223372036854775808

def main (args : List String) : IO Unit := do
  let [psql, services, _dir] := args
    | throw (IO.userError "expected psql services directory")
  let target : Sql.Postgres.ServiceTarget := ⟨"hg_managed", services⟩
  let tx := (target.connection psql).transaction
  let table := Hydra.Completion.ResourceReservedPostgres.table
  let wireHistory := Sql.encodeBlob (← IO.getRandomBytes 32)
  let scope := Sql.encodeBlob (← IO.getRandomBytes 32)
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 8⟩]
  let claimants : Array UInt64 := #[22, 23]
  let fleet ← Managed.Election.provision tx ⟨"", wireHistory, "warm", limits, scope, claimants⟩
  let dirId : ExecutorDirectory.Identity := ⟨table, fleet.wireHistory, fleet.scope⟩
  ExecutorDirectory.Postgres.provision tx dirId
  let pool22 ← Managed.reopen tx fleet 22
  let pool23 ← Managed.reopen tx fleet 23
  let proof22 := "host-terminated:ec2:i-0022:claimant-22:legacy-proof"
  let proof23 := "host-terminated:ec2:i-0023:claimant-23:legacy-proof"
  -- Seed exact 04b6476b6 state: prejoin_recoveries rows exist, prejoin_incidents does NOT exist yet.
  seedLegacyRecovery tx pool22 22 (firstRealization + 1) (firstRealization + 2) "host-termination" proof22
  seedLegacyRecovery tx pool23 23 (firstRealization + 3) (firstRealization + 4) "host-termination" proof23
  let hasIncidentsBefore ← tx s!"SELECT to_regclass('{table}.prejoin_incidents') IS NOT NULL" true
  check (hasIncidentsBefore == "f") "expected prejoin_incidents absent in seeded legacy state"
  let actor22 ← IO.ofExcept (WorkerInstance.parse "worker-22-boot-2")
  let actor23 ← IO.ofExcept (WorkerInstance.parse "worker-23-boot-2")
  try
    serve (mkRouteServer fleet 22 actor22) fun port22 =>
    serve (mkRouteServer fleet 23 actor23) fun port23 => do
      let cfg : GroupHostConfig := {
        postgres := target
        history := fleet.history
        wireHistory := fleet.wireHistory
        scope := fleet.scope
        pool := fleet.pool
        resourceLimits := limits
        claimants
        members := #[
          { claimant := 22, host := "127.0.0.1", port := port22.toNat, drainRequested := false },
          { claimant := 23, host := "127.0.0.1", port := port23.toNat, drainRequested := false }
        ]
        quietMs := 200
        allowDrain := true
        allowReopen := true }
      -- Register reachable replacements for both claimants.
      let r22 ← registerGroupMember psql cfg 22 actor22 true
      check ((r22.getObjValAs? String "outcomeClass").toOption == some "registered")
        s!"expected registered for worker-22-boot-2: {r22.compress}"
      let r23 ← registerGroupMember psql cfg 23 actor23 true
      check ((r23.getObjValAs? String "outcomeClass").toOption == some "registered")
        s!"expected registered for worker-23-boot-2: {r23.compress}"
      -- Idle case (claimant 22): conflicting mode on legacy row must refuse before migrating.
      rejectContaining
        (recoverPrejoinHost psql cfg 22 "never-admitted" proof22 true none)
        "conflicting prejoin recovery evidence"
        "conflicting mode on legacy (22, proof22) must refuse"
      let hasInc22AfterConflict ← tx s!"SELECT to_regclass('{table}.prejoin_incidents') IS NOT NULL" true
      if hasInc22AfterConflict == "t" then
        let incCount22Before ← tx s!"SELECT count(*) FROM {table}.prejoin_incidents WHERE claimant = 22" true
        check (incCount22Before == "0") s!"expected zero migrated rows on refused mode conflict, got {incCount22Before}"
      -- First matching replay migrates legacy rows and preserves idle replacement gate.
      let rep22 ← recoverPrejoinHost psql cfg 22 "host-termination" proof22 false none
      check ((rep22.getObjValAs? Bool "replayed").toOption == some true &&
             (rep22.getObjValAs? (Array Json) "retired").toOption == some #[] &&
             (rep22.getObjValAs? Bool "closedIdleGate").toOption == some false)
        s!"unexpected idle legacy replay reply: {rep22.compress}"
      checkReconciledOps (← IO.ofExcept (rep22.getObjValAs? (Array Json) "reconciled")) ["301", "302"] "idle"
      let m22 ← findMember (← inspectGroup psql cfg) 22
      check ((m22.getObjValAs? String "admitted").toOption == some "worker-22-boot-2" &&
             (m22.getObjValAs? String "live").toOption == some "worker-22-boot-2")
        s!"idle legacy replay disturbed replacement gate: {m22.compress}"
      let migratedRow22 ← tx s!"SELECT (observed_worker IS NULL)::text || ':' || closed_idle_gate::text || ':' || never_admitted::text
        FROM {table}.prejoin_incidents WHERE claimant = 22" true
      check (migratedRow22 == "true:false:false")
        s!"unexpected migrated prejoin_incidents row for 22: {migratedRow22}"
      -- Conflicting neverAdmitted after migration must refuse cleanly.
      rejectContaining
        (recoverPrejoinHost psql cfg 22 "host-termination" proof22 true none)
        "conflicting prejoin recovery evidence"
        "conflicting neverAdmitted after migration must refuse"
      -- Idempotent second replay after migration hits prejoin_incidents.
      let rep22Again ← recoverPrejoinHost psql cfg 22 "host-termination" proof22 false none
      check ((rep22Again.getObjValAs? Bool "replayed").toOption == some true &&
             (rep22Again.getObjValAs? (Array Json) "retired").toOption == some #[] &&
             (rep22Again.getObjValAs? Bool "closedIdleGate").toOption == some false)
        s!"unexpected second idle replay reply: {rep22Again.compress}"
      checkReconciledOps (← IO.ofExcept (rep22Again.getObjValAs? (Array Json) "reconciled")) ["301", "302"] "idle-second"
      -- Busy case (claimant 23): grant op 303 (true:no-launch) BEFORE first replay on 23.
      let req303 := firstRealization + 5
      let desc303 ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"d23c", #[⟨"cpu", 1⟩]⟩)
      pool23.store.reserve ⟨req303, 0⟩
      let .grant (.recorded (.granted 0)) ← pool23.store.grant ⟨req303, 0⟩ 303 ⟨23, none, desc303⟩
        | throw (IO.userError "failed to grant 303 on claimant 23")
      let state303 := tx s!"SELECT s.held::text || ':' || coalesce(l.state,'no-launch')
        FROM {table}.slot_grants s
        JOIN {table}.recoverable_grants g USING (request_id, generation, operation)
        LEFT JOIN {table}.launches l USING (request_id, generation, assignment)
        WHERE g.claimant=23 AND s.request_id={req303} AND s.operation=303" true
      check ((← state303) == "true:no-launch") s!"unexpected state for 303 before replay: {← state303}"
      let incCount23Before ← tx s!"SELECT count(*) FROM {table}.prejoin_incidents WHERE claimant = 23" true
      check (incCount23Before == "0") s!"expected legacy-only state for 23 before replay, got {incCount23Before}"
      -- Conflicting mode on (23, proof23) refuses without touching gate or 303.
      rejectContaining
        (recoverPrejoinHost psql cfg 23 "never-admitted" proof23 true none)
        "conflicting prejoin recovery evidence"
        "conflicting mode on legacy (23, proof23) must refuse"
      check ((← state303) == "true:no-launch") s!"conflicting mode replay modified 303: {← state303}"
      -- First matching replay from legacy-only state preserves replacement gate AND op 303.
      let rep23 ← recoverPrejoinHost psql cfg 23 "host-termination" proof23 false none
      check ((rep23.getObjValAs? Bool "replayed").toOption == some true &&
             (rep23.getObjValAs? (Array Json) "retired").toOption == some #[] &&
             (rep23.getObjValAs? Bool "closedIdleGate").toOption == some false)
        s!"unexpected busy legacy replay reply: {rep23.compress}"
      checkReconciledOps (← IO.ofExcept (rep23.getObjValAs? (Array Json) "reconciled")) ["301", "302"] "busy"
      let m23 ← findMember (← inspectGroup psql cfg) 23
      check ((m23.getObjValAs? String "admitted").toOption == some "worker-23-boot-2" &&
             (m23.getObjValAs? String "live").toOption == some "worker-23-boot-2")
        s!"busy legacy replay disturbed replacement gate: {m23.compress}"
      check ((← state303) == "true:no-launch")
        s!"busy legacy replay modified operation 303: {← state303}"
      -- Conflicting neverAdmitted after migration on 23 refuses cleanly.
      rejectContaining
        (recoverPrejoinHost psql cfg 23 "host-termination" proof23 true none)
        "conflicting prejoin recovery evidence"
        "conflicting neverAdmitted after migration on 23 must refuse"
      -- A genuinely new incident with distinct evidence on 23 retires 303 cleanly.
      let newInc23 ← recoverPrejoinHost psql cfg 23 "host-termination"
        "host-terminated:ec2:i-0023:claimant-23:incident-2" false none
      let ret23 ← IO.ofExcept (newInc23.getObjValAs? (Array Json) "retired")
      check ((newInc23.getObjValAs? Bool "replayed").toOption == some false &&
             ret23.size == 1 &&
             (ret23[0]!.getObjValAs? String "operation").toOption == some "303")
        s!"expected new incident on 23 to retire op 303: {newInc23.compress}"
    IO.println "PrejoinCrossVersionReplay: H14 legacy prejoin_recoveries replay guard (idle, busy, mode conflict, neverAdmitted conflict, and distinct new incident) verified"
  finally
    Hydra.Sql.Postgres.closePool
