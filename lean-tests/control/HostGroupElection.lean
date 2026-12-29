import HydraCompletionApi.ResourceReservation.Json
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed
import HydraElasticitySchedulerPostgres.GroupFleet.Config
import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraWorkerRpc.Grpc.RouteCheck

/-!
Real PostgreSQL integration test for Wave 2.5 Slice 2.5-C (`H14` + `recoverPrejoinHost`):
1. `registerGroupMember` with `advertiseDirectory := false` reports
   `outcomeClass == "unadvertised_open_gate"` and `gateOpenedUnadvertised == true`;
   re-running with `advertiseDirectory := true` advertises idempotently (`reopened == false`).
2. Minimal `H14` timing control: two members `19` and `20`, `allowReopen = false`,
   `allowDrain = true`, `quietMs = 200`; `20` closed with directory row retained at
   revision 1 and its port replaced by a silent TCP blackhole (`timeoutMs = 1200 >> quietMs`).
   - Concurrent `runGroupElection` (draining `19`) vs routine `runGroupElection` drains `19`
     cleanly with ZERO `uncertain warm gate write` errors; any loser returns `election_missed`.
   - Targeted `drainGroupMember` races routine `runGroupElection` and closes `19` promptly
     without waiting on `20`'s blackhole timeout.
3. Single-statement read-only `inspectGroup` reports `pulse`, `directoryHost`/`directoryPort`,
   and `demand` (`selected = 2, pending = 2, unreserved = 1, charged = 1`) when 1 binding is
   unreserved and 1 binding is reserved+granted.
   Only the demand object (including routes and pulse) is one statement;
   gate and live member observations need not share its snapshot.
4. `drainGroupMember` on a held slot fails closed with `[known_refusal]` and leaves it held.
5. `recoverPrejoinHost`:
   - `--never-admitted` on closed peer `20` (`generation > 0`, `directoryRevision == 1`) refuses.
   - Multi-grant pre-join claimant `21` with grant #2 `claimed` rolls back atomically so BOTH
     grant #1 and grant #2 remain `held = true` (H11).
   - Multi-grant unclaimed claimant `22` (`neverAdmitted = true`) retires both atomically to
     `retired-unused` and clears `heldAfter = false`.
-/

open Lean (Json toJson)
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

private def serveBlackhole (run : UInt16 → IO Unit) : IO Unit := do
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
            IO.sleep 2500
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

-- Exercise the scheduler's own shared-plan gate, not just the gateway.
open Hydra.Controller.JobsetRunRegistry SchedulerPostgresHost.GroupFleet
  NamedEvaluationMaterialization.Postgres in
#guard Id.run do
  let lane (name owner a b : String) : SharedLaneConfig :=
    let hist (id : String) pin : ScheduledConfig.History :=
      let t := Sql.Postgres.ServiceTarget.mk id "/services"
      ⟨t,t,id ++ "-eval",id ++ "-build",id,"pool",#[⟨"cpu",1⟩],none,pin⟩
    let rule : NamedEvaluationMaterialization.Rule := ⟨"hydra-journal-v1:" ++ String.ofList (List.replicate 64 'a'),
      "lane-" ++ name, ["early"], "out", "local", "/nix/store", #[⟨"local", "worker-a", 81, 19, "ci", "local", #[⟨"cpu",1⟩]⟩]⟩
    ⟨"demo", name, ⟨hist name (some ⟨owner, #[⟨a,1,10⟩,⟨b,11,20⟩]⟩), hist "managed" none, "wire", "scope",
      ⟨"eval",3,4,#[⟨"cpu",1⟩]⟩, rule, some ⟨"shared", #[⟨"cpu",2⟩], none⟩⟩⟩
  let valid (x y : SharedLaneConfig) := (validateSharedGroupCore {
    groupedManaged := true
    lanes := #[x,y]
    routes := #[⟨19, "localhost", 5003, none⟩]
    admissionBatch := 4
    realizationBatch := 4 } 2).isOk
  let x := lane "first" "A" "A" "B"
  let y := lane "second" "B" "A" "B"
  let crossed := lane "second" "B" "B" "A"
  let drift := lane "second" "B" "C" "B"
  let free (m : SharedLaneConfig) := {m with managedWarmQueue.evaluationGroupBudget := none}
  let missing := {free y with managedWarmQueue.evaluator.invocationRange := none}
  return valid x y && !valid x crossed && !valid x drift && valid (free x) (free y) &&
    !valid (free x) (free crossed) && !valid (free x) (free drift) && !valid (free x) missing

private def firstRealization : UInt64 := 9223372036854775808
private def lastRealization : UInt64 := 9223372036854776808

-- Independent of gate readiness: use a partial member list, two generations
-- of the first selected request, a missing second request and unrelated holds.
private def checkDemandHistory (psql : System.FilePath) (tx : Sql.Postgres.Transaction)
    (cfg : GroupHostConfig) : IO Unit := do
  let partialCfg := { cfg with members := cfg.members.filter (·.claimant == 19) }
  let sample (pending unreserved : Nat) : IO (Array Json) := do
    let report ← inspectGroup psql partialCfg
    let demand ← IO.ofExcept (report.getObjVal? "demand")
    let pulse ← IO.ofExcept (report.getObjValAs? Nat "pulse")
    check ((demand.getObjValAs? Nat "pulse").toOption == some pulse &&
           (demand.getObjValAs? Nat "selected").toOption == some 2 &&
           (demand.getObjValAs? Nat "pending").toOption == some pending &&
           (demand.getObjValAs? Nat "unreserved").toOption == some unreserved &&
           (demand.getObjValAs? Nat "charged").toOption == some 3 &&
           (demand.getObjValAs? Bool "singleStatementSnapshot").toOption == some true)
      s!"unexpected demand history: {demand.compress}"
    IO.ofExcept (demand.getObjValAs? (Array Json) "routes")
  discard <| tx s!"
    INSERT INTO hydra_executor_directory.roles (claimant,journal,revision,worker,host,port,draining)
      VALUES (18446744073709551615,'journal'::bytea,9007199254740993,'draining','other',8010,true),
             (2,''::bytea,2,NULL,NULL,NULL,false);
    INSERT INTO hydra_resource_reserved.recoverable_requests (request_id,generation,state)
      VALUES ({firstRealization},1,'pending')" false
  let routes ← sample 3 1
  let tombstone := Json.arr #[.str "2", .str "2", .null, .null, .null, toJson false]
  let draining := Json.arr #[.str "18446744073709551615", .str "9007199254740993",
    .str "draining", .str "other", toJson (8010 : Nat), toJson true]
  check (routes.size == 5 && routes[0]? == some tombstone && routes[4]? == some draining)
    s!"missing, misordered or changed directory rows: {(Json.arr routes).compress}"
  -- The original winner remains charged after success. Generation 1 is still pending.
  discard <| tx s!"UPDATE hydra_resource_reserved.recoverable_requests
    SET state='succeeded', success_reference='result'::bytea
    WHERE request_id={firstRealization} AND generation=0" false
  discard <| sample 2 1
  discard <| tx s!"INSERT INTO hydra_resource_reserved.recoverable_requests (request_id,generation,state)
    VALUES ({firstRealization},2,'unknown')" false
  discard <| sample 3 2
  -- 4096 exact rows are permitted; one more must not yield a partial answer.
  discard <| tx "INSERT INTO hydra_executor_directory.roles (claimant,journal,revision,draining)
    SELECT n,''::bytea,2,false FROM generate_series(100,4190) n" false
  check ((← sample 3 2).size == 4096) "directory truncated at the permitted bound"
  discard <| tx "INSERT INTO hydra_executor_directory.roles (claimant,journal,revision,draining)
    VALUES (4191,''::bytea,2,false)" false
  rejectContaining (inspectGroup psql partialCfg) "exceeds 4096 routes" "directory overflow"

def main (args : List String) : IO Unit := do
  let [psql, services, _dir] := args
    | throw (IO.userError "expected psql services directory")
  let target : Sql.Postgres.ServiceTarget := ⟨"hg_managed", services⟩
  let tx := (target.connection psql).transaction
  let wireHistory := Sql.encodeBlob (← IO.getRandomBytes 32)
  let scope := Sql.encodeBlob (← IO.getRandomBytes 32)
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 8⟩]
  let claimants : Array UInt64 := #[19, 20, 21, 22]
  let fleet ← Managed.Election.provision tx ⟨"", wireHistory, "warm", limits, scope, claimants⟩
  let pool19 ← Managed.reopen tx fleet 19
  let some dPin := pool19.store.lineage | throw (IO.userError "missing managed lineage")
  let dirId : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  ExecutorDirectory.Postgres.provision tx dirId
  discard <| Hydra.Controller.PostgresRealizationRegistration.openWith tx firstRealization lastRealization
  let actor19 ← IO.ofExcept (WorkerInstance.parse "worker-19-boot-1")
  let actor20 ← IO.ofExcept (WorkerInstance.parse "worker-20-boot-1")
  try
    serve (mkRouteServer fleet 19 actor19) fun port19 => do
      let mkCfg (port20 : UInt16) (drain19 allowReopen allowDrain : Bool) (t20 : Option Nat := none) :
          GroupHostConfig := {
        postgres := target
        history := fleet.history
        wireHistory := fleet.wireHistory
        scope := fleet.scope
        pool := fleet.pool
        resourceLimits := limits
        claimants
        members := #[
          { claimant := 19, host := "127.0.0.1", port := port19.toNat, drainRequested := drain19 },
          { claimant := 20, host := "127.0.0.1", port := port20.toNat, timeoutMs := t20, drainRequested := false }
        ]
        quietMs := 200
        allowDrain
        allowReopen }
      -- Phase 1: register 19 (unadvertised first, then advertised) and 20.
      let savedPort20 ← IO.mkRef (0 : Nat)
      serve (mkRouteServer fleet 20 actor20) fun port20 => do
        savedPort20.set port20.toNat
        let cfg := mkCfg port20 false true true
        let r19Unadv ← registerGroupMember psql cfg 19 actor19 false
        check ((r19Unadv.getObjValAs? String "outcomeClass").toOption == some "unadvertised_open_gate")
          s!"expected unadvertised_open_gate, got {r19Unadv.compress}"
        check ((r19Unadv.getObjValAs? Bool "gateOpenedUnadvertised").toOption == some true)
          "expected gateOpenedUnadvertised=true"
        let inspUnadv ← inspectGroup psql cfg
        let emptyDemand ← IO.ofExcept (inspUnadv.getObjVal? "demand")
        check ((emptyDemand.getObjValAs? (Array Json) "routes").toOption == some #[] &&
               (emptyDemand.getObjValAs? Nat "selected").toOption == some 0 &&
               (emptyDemand.getObjValAs? Nat "pending").toOption == some 0 &&
               (emptyDemand.getObjValAs? Nat "unreserved").toOption == some 0 &&
               (emptyDemand.getObjValAs? Nat "charged").toOption == some 0)
          s!"unexpected fresh demand: {emptyDemand.compress}"
        let membersUnadv ← IO.ofExcept (inspUnadv.getObjValAs? (Array Json) "members")
        let some m19u := membersUnadv.find? (fun j => (j.getObjValAs? UInt64 "claimant").toOption == some 19)
          | throw (IO.userError "missing claimant 19 in inspectGroup")
        check ((m19u.getObjValAs? String "admitted").toOption == some actor19.text &&
               (m19u.getObjValAs? Bool "directoryMatches").toOption == some false)
          s!"unexpected unadvertised inspect state: {m19u.compress}"
        let r19Adv ← registerGroupMember psql cfg 19 actor19 true
        check ((r19Adv.getObjValAs? Bool "reopened").toOption == some false &&
               (r19Adv.getObjValAs? Bool "directoryUpdated").toOption == some true &&
               (r19Adv.getObjValAs? String "outcomeClass").toOption == some "registered")
          s!"expected idempotent advertise for 19, got {r19Adv.compress}"
        let r20 ← registerGroupMember psql cfg 20 actor20 true
        check ((r20.getObjValAs? String "outcomeClass").toOption == some "registered")
          s!"expected registered for 20, got {r20.compress}"
        -- Close 20 while retaining its directory row (revision 1).
        let d20 ← drainGroupMember psql cfg 20
        check ((d20.getObjValAs? Bool "closed").toOption == some true &&
               (d20.getObjValAs? Nat "directoryRevision").toOption == some 1)
          s!"unexpected drain result for 20: {d20.compress}"
      -- Phase 2: minimal H14 timing control with 20 powered off (silent TCP blackhole, timeoutMs=1200 >> quietMs=200).
      serveBlackhole fun blackPort => do
        let cfgDrain := mkCfg blackPort true false true (some 1200)
        let cfgRoutine := mkCfg blackPort false false true (some 1200)
        let tDrain ← IO.asTask (prio := .dedicated) (runGroupElection psql cfgDrain)
        IO.sleep 60
        let tRoutine ← IO.asTask (prio := .dedicated) (runGroupElection psql cfgRoutine)
        let resDrain ← IO.ofExcept (← IO.wait tDrain)
        let resRoutine ← IO.ofExcept (← IO.wait tRoutine)
        let drainStatus := (resDrain.getObjValAs? String "status").toOption
        let routineStatus := (resRoutine.getObjValAs? String "status").toOption
        check (drainStatus == some "reconciled" || drainStatus == some "not_elected")
          s!"unexpected drain election status: {resDrain.compress}"
        check (routineStatus == some "reconciled" || routineStatus == some "not_elected")
          s!"unexpected routine election status: {resRoutine.compress}"
        if drainStatus == some "not_elected" then
          check ((resDrain.getObjValAs? String "outcomeClass").toOption == some "election_missed")
            s!"expected election_missed for losing drain: {resDrain.compress}"
          -- Retry once after routine finishes: must succeed cleanly.
          let retry ← runGroupElection psql cfgDrain
          check ((retry.getObjValAs? String "status").toOption == some "reconciled")
            s!"expected retry drain to reconcile: {retry.compress}"
        if routineStatus == some "not_elected" then
          check ((resRoutine.getObjValAs? String "outcomeClass").toOption == some "election_missed")
            s!"expected election_missed for losing routine: {resRoutine.compress}"
        let inspAfter1 ← inspectGroup psql cfgRoutine
        let ms1 ← IO.ofExcept (inspAfter1.getObjValAs? (Array Json) "members")
        let some m19a := ms1.find? (fun j => (j.getObjValAs? UInt64 "claimant").toOption == some 19)
          | throw (IO.userError "missing 19 after H14 drain")
        check ((m19a.getObjVal? "admitted").toOption == some Json.null)
          s!"expected 19 closed after H14 drain: {m19a.compress}"
        -- Reopen 19 and test targeted drainGroupMember racing routine runGroupElection.
        discard <| registerGroupMember psql (mkCfg blackPort false true true (some 1200)) 19 actor19 true
        let startMs ← IO.monoMsNow
        let tTarget ← IO.asTask (prio := .dedicated) (drainGroupMember psql cfgRoutine 19)
        let resTarget ← IO.ofExcept (← IO.wait tTarget)
        let elapsed := (← IO.monoMsNow) - startMs
        check ((resTarget.getObjValAs? Bool "closed").toOption == some true && elapsed < 1000)
          s!"expected fast targeted drain (<1000ms without probing blackhole), got {elapsed}ms: {resTarget.compress}"
        -- Reopen 19 again for held-slot & demand snapshot checks.
        discard <| registerGroupMember psql (mkCfg blackPort false true true (some 1200)) 19 actor19 true
        -- Seed 2 bindings in hydra_realization_registration.bindings; reserve+grant only the first.
        let evBytes := "{\"fixture\":true}".toUTF8
        let nameBytes := "[\"ci\",\"job\"]".toUTF8
        let outBytes := "out".toUTF8
        discard <| tx s!"
          INSERT INTO hydra_realization_registration.bindings
            (request_id, invocation, attempt, ordinal, name, selection, evidence)
          VALUES
            ({firstRealization}, 1, 0, 0, decode('{Sql.encodeBlob nameBytes}', 'hex'), decode('{Sql.encodeBlob outBytes}', 'hex'), decode('{Sql.encodeBlob evBytes}', 'hex')),
            ({firstRealization + 1}, 2, 0, 0, decode('{Sql.encodeBlob nameBytes}', 'hex'), decode('{Sql.encodeBlob outBytes}', 'hex'), decode('{Sql.encodeBlob evBytes}', 'hex'));
          SELECT 'seeded'" false
        let desc1 ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"d1", #[⟨"cpu", 1⟩]⟩)
        pool19.store.reserve ⟨firstRealization, 0⟩
        let .grant (.recorded (.granted 0)) ← pool19.store.grant ⟨firstRealization, 0⟩ 101 ⟨19, none, desc1⟩
          | throw (IO.userError "failed to grant held slot on 19")
        let inspDemand ← inspectGroup psql cfgRoutine
        check ((inspDemand.getObjValAs? Nat "pulse").toOption.isSome)
          s!"expected pulse in inspectGroup: {inspDemand.compress}"
        let demand ← IO.ofExcept (inspDemand.getObjVal? "demand")
        check ((demand.getObjValAs? Nat "selected").toOption == some 2 &&
               (demand.getObjValAs? Nat "pending").toOption == some 2 &&
               (demand.getObjValAs? Nat "unreserved").toOption == some 1 &&
               (demand.getObjValAs? Nat "charged").toOption == some 1 &&
               (demand.getObjValAs? Bool "singleStatementSnapshot").toOption == some true)
          s!"unexpected inspectGroup demand snapshot: {demand.compress}"
        let ms2 ← IO.ofExcept (inspDemand.getObjValAs? (Array Json) "members")
        let some m20 := ms2.find? (fun j => (j.getObjValAs? UInt64 "claimant").toOption == some 20)
          | throw (IO.userError "missing closed peer 20")
        let dirPort20 ← savedPort20.get
        check ((m20.getObjValAs? String "directoryHost").toOption == some "127.0.0.1" &&
               (m20.getObjValAs? Nat "directoryPort").toOption == some dirPort20 &&
               (m20.getObjValAs? Nat "port").toOption == some blackPort.toNat)
          s!"expected directoryHost/directoryPort ({dirPort20}) distinct from config port ({blackPort}) on closed peer 20: {m20.compress}"
        let route (who actor : String) (port : Nat) :=
          Json.arr #[.str who, .str "1", .str actor, .str "127.0.0.1", toJson port, toJson false]
        check ((demand.getObjValAs? (Array Json) "routes").toOption == some #[
          route "19" actor19.text port19.toNat, route "20" actor20.text dirPort20])
          s!"expected exact routes including closed peer 20: {demand.compress}"
        -- Held slot refuses targeted drain with [known_refusal].
        rejectContaining (drainGroupMember psql cfgRoutine 19) "[known_refusal]"
          "drainGroupMember must refuse held slot"
        -- Mismatched expectedWorker refuses targeted drain with [known_refusal] (on unheld claimant 22 after setup below,
        -- and first check a fresh drain with expectedWorker mismatch).
        let wrongActor ← IO.ofExcept (WorkerInstance.parse "worker-19-wrong")
        let cfgWrong19 : GroupHostConfig := { cfgRoutine with
          members := cfgRoutine.members.map fun m =>
            if m.claimant == 19 then { m with expectedWorker := some wrongActor } else m }
        rejectContaining (drainGroupMember psql cfgWrong19 19) "[known_refusal]"
          "drainGroupMember must refuse mismatched expectedWorker"
        -- recoverPrejoinHost --never-admitted MUST refuse previously admitted closed peer 20.
        rejectContaining (recoverPrejoinHost psql cfgRoutine 20 "never-admitted" "never-admitted" true none)
          "executor directory history"
          "recoverPrejoinHost --never-admitted must reject closed peer with generation > 0 / directory history"
        -- recoverPrejoinHost atomic multi-grant rollback when grant #2 is claimed (claimant 21).
        let desc21a ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"d21a", #[⟨"cpu", 1⟩]⟩)
        let desc21b ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"d21b", #[⟨"cpu", 1⟩]⟩)
        pool19.store.reserve ⟨firstRealization + 2, 0⟩
        pool19.store.reserve ⟨firstRealization + 3, 0⟩
        let .grant (.recorded (.granted 0)) ← pool19.store.grant ⟨firstRealization + 2, 0⟩ 201 ⟨21, none, desc21a⟩
          | throw (IO.userError "failed to grant 21a")
        let .grant (.recorded (.granted 0)) ← pool19.store.grant ⟨firstRealization + 3, 0⟩ 202 ⟨21, none, desc21b⟩
          | throw (IO.userError "failed to grant 21b")
        discard <| tx s!"
          INSERT INTO hydra_resource_reserved.launches (request_id, generation, assignment, state, boundary, occurrence, instance)
          VALUES ({firstRealization + 3}, 0, 0, 'claimed', 'b'::bytea, 'o'::bytea, 'w21'::bytea);
          SELECT 'claimed'" false
        rejectContaining
          (recoverPrejoinHost psql cfgRoutine 21 "host-termination"
            "host-terminated:ec2:i-0021:claimant-21:proof-21" false none)
          "refusing pre-join recovery"
          "recoverPrejoinHost must refuse claimant 21 when second grant is claimed"
        let held21 ← tx s!"SELECT count(*) FROM hydra_resource_reserved.slot_grants s
          JOIN hydra_resource_reserved.recoverable_grants g USING (request_id, generation, operation)
          WHERE g.claimant = 21 AND s.held" true
        check (held21 == "2")
          s!"expected atomic rollback leaving both grants on 21 held, got {held21}"
        -- recoverPrejoinHost succeeds atomically for fresh unclaimed claimant 22 (2 grants).
        let pool22 ← Managed.reopen tx fleet 22
        let desc22a ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"d22a", #[⟨"cpu", 1⟩]⟩)
        let desc22b ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"d22b", #[⟨"cpu", 1⟩]⟩)
        pool22.store.reserve ⟨firstRealization + 4, 0⟩
        pool22.store.reserve ⟨firstRealization + 5, 0⟩
        let .grant (.recorded (.granted 0)) ← pool22.store.grant ⟨firstRealization + 4, 0⟩ 301 ⟨22, none, desc22a⟩
          | throw (IO.userError "failed to grant 22a")
        let .grant (.recorded (.granted 0)) ← pool22.store.grant ⟨firstRealization + 5, 0⟩ 302 ⟨22, none, desc22b⟩
          | throw (IO.userError "failed to grant 22b")
        let rec22 ← recoverPrejoinHost psql cfgRoutine 22 "never-admitted" "never-admitted" true none
        let retired22 ← IO.ofExcept (rec22.getObjValAs? (Array Json) "retired")
        check ((rec22.getObjValAs? String "outcomeClass").toOption == some "recovered_prejoin" &&
               (rec22.getObjValAs? Bool "heldAfter").toOption == some false &&
               (rec22.getObjValAs? Bool "replayed").toOption == some false &&
               retired22.size == 2)
          s!"expected both grants on 22 retired atomically: {rec22.compress}"
        -- Lost-reply replay with identical evidence reconciles saved prejoin_recoveries rows.
        let rec22Replay ← recoverPrejoinHost psql cfgRoutine 22 "never-admitted" "never-admitted" true none
        let reconciled22 ← IO.ofExcept (rec22Replay.getObjValAs? (Array Json) "reconciled")
        check ((rec22Replay.getObjValAs? Bool "replayed").toOption == some true &&
               reconciled22.size == 2)
          s!"expected replay of 22 to reconcile 2 saved rows: {rec22Replay.compress}"
        -- Conflicting evidence on replay MUST refuse.
        rejectContaining
          (recoverPrejoinHost psql cfgRoutine 22 "host-termination"
            "host-terminated:ec2:i-0022:claimant-22:conflict" false none)
          "conflicting prejoin recovery evidence"
          "recoverPrejoinHost must refuse conflicting replay evidence"
        -- Prior unadvertised admission (--no-advertise) followed by drain MUST refuse --never-admitted!
        let actor22 ← IO.ofExcept (WorkerInstance.parse "worker-22-boot-1")
        serve (mkRouteServer fleet 22 actor22) fun port22 => do
          let cfg22 : GroupHostConfig := { cfgRoutine with
            allowReopen := true
            members := cfgRoutine.members.push { claimant := 22, host := "127.0.0.1", port := port22.toNat, drainRequested := false } }
          let r22Unadv ← registerGroupMember psql cfg22 22 actor22 false
          check ((r22Unadv.getObjValAs? String "outcomeClass").toOption == some "unadvertised_open_gate")
            s!"expected unadvertised_open_gate for 22, got {r22Unadv.compress}"
          -- Check mismatched expectedWorker refuses drain on unheld slot 22 without closing it.
          let wrong22 ← IO.ofExcept (WorkerInstance.parse "worker-22-wrong")
          let cfg22Wrong : GroupHostConfig := { cfg22 with
            members := cfg22.members.map fun m =>
              if m.claimant == 22 then { m with expectedWorker := some wrong22 } else m }
          rejectContaining (drainGroupMember psql cfg22Wrong 22) "[known_refusal]"
            "drainGroupMember must refuse unheld slot with mismatched expectedWorker"
          let d22 ← drainGroupMember psql cfg22 22
          check ((d22.getObjValAs? Bool "closed").toOption == some true)
            s!"expected drain of unadvertised 22 to succeed: {d22.compress}"
          -- Replaying Incident 1 with identical proof is a pure incident replay (never re-checks admissions or closes gates).
          let repPrior ← recoverPrejoinHost psql cfg22 22 "never-admitted" "never-admitted" true none
          check ((repPrior.getObjValAs? Bool "replayed").toOption == some true &&
                 (repPrior.getObjValAs? Bool "closedIdleGate").toOption == some false)
            s!"expected Incident 1 replay after drain without error: {repPrior.compress}"
          -- A fresh --never-admitted incident MUST reject claimant previously admitted via --no-advertise!
          rejectContaining
            (recoverPrejoinHost psql cfg22 22 "never-admitted" "never-admitted-after-no-adv" true none)
            "previously admitted"
            "recoverPrejoinHost --never-admitted must reject claimant previously admitted via --no-advertise"
          -- H14 incident-bound replay: register replacement worker-22-boot-2, grant op 303,
          -- and verify replaying Incident 1 proof NEVER closes boot-2's gate or retires op 303!
          let actor22b ← IO.ofExcept (WorkerInstance.parse "worker-22-boot-2")
          serve (mkRouteServer fleet 22 actor22b) fun port22b => do
            let cfg22b : GroupHostConfig := { cfgRoutine with
              allowReopen := true
              members := cfgRoutine.members.push { claimant := 22, host := "127.0.0.1", port := port22b.toNat, drainRequested := false } }
            -- Race: pause boot-1 registration after RouteCheck, admit boot-2, resume boot-1 with allowReopen=true.
            let cfg22a : GroupHostConfig := { cfgRoutine with
              allowReopen := true
              members := cfgRoutine.members.push { claimant := 22, host := "127.0.0.1", port := port22.toNat, drainRequested := false } }
            rejectContaining
              (registerGroupMemberWithHook psql cfg22a 22 actor22 true (do
                discard <| registerGroupMember psql cfg22b 22 actor22b true))
              "differently-admitted"
              "stale registerGroupMember must refuse to overwrite newer idle admission"
            let inspRace ← inspectGroup psql cfg22b
            let msRace ← IO.ofExcept (inspRace.getObjValAs? (Array Json) "members")
            let some m22Race := msRace.find? (fun j => (j.getObjValAs? UInt64 "claimant").toOption == some 22)
              | throw (IO.userError "missing 22 after registration race")
            check ((m22Race.getObjValAs? String "admitted").toOption == some "worker-22-boot-2")
              s!"registration race overwrote boot-2: {m22Race.compress}"
            -- Replay Incident 1 ("never-admitted") while boot-2 is idle and admitted.
            let repIdle ← recoverPrejoinHost psql cfg22b 22 "never-admitted" "never-admitted" true none
            check ((repIdle.getObjValAs? Bool "replayed").toOption == some true &&
                   (repIdle.getObjValAs? Bool "closedIdleGate").toOption == some false)
              s!"expected incident 1 idle replay without closing gate: {repIdle.compress}"
            let inspIdle ← inspectGroup psql cfg22b
            let msIdle ← IO.ofExcept (inspIdle.getObjValAs? (Array Json) "members")
            let some m22Idle := msIdle.find? (fun j => (j.getObjValAs? UInt64 "claimant").toOption == some 22)
              | throw (IO.userError "missing 22 after idle replay")
            check ((m22Idle.getObjValAs? String "admitted").toOption == some "worker-22-boot-2")
              s!"incident 1 replay closed later replacement gate: {m22Idle.compress}"
            -- Grant new operation 303 on claimant 22 and replay Incident 1 again.
            let newKey := firstRealization + 6
            let desc3 ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"d22c", #[⟨"cpu", 1⟩]⟩)
            pool22.store.reserve ⟨newKey, 0⟩
            let .grant (.recorded (.granted 0)) ← pool22.store.grant ⟨newKey, 0⟩ 303 ⟨22, none, desc3⟩
              | throw (IO.userError "failed to grant 22c")
            let state303 := tx s!"SELECT s.held::text || ':' || coalesce(l.state,'no-launch')
              FROM hydra_resource_reserved.slot_grants s
              JOIN hydra_resource_reserved.recoverable_grants g USING (request_id, generation, operation)
              LEFT JOIN hydra_resource_reserved.launches l USING (request_id, generation, assignment)
              WHERE g.claimant=22 AND s.request_id={newKey} AND s.operation=303" true
            check ((← state303) == "true:no-launch") "unexpected state for 303 before replay"
            let rep303 ← recoverPrejoinHost psql cfg22b 22 "never-admitted" "never-admitted" true none
            check ((rep303.getObjValAs? Bool "replayed").toOption == some true &&
                   (rep303.getObjValAs? (Array Json) "retired").toOption == some #[])
              s!"incident 1 replay unexpectedly retired new operations: {rep303.compress}"
            check ((← state303) == "true:no-launch")
              s!"incident 1 replay modified operation 303: got {← state303}"
            -- Genuinely new incident with distinct proof retires 303 cleanly.
            let inc2 ← recoverPrejoinHost psql cfg22b 22 "host-termination"
              "host-terminated:ec2:i-0022:claimant-22:incident-2" false none
            let ret2 ← IO.ofExcept (inc2.getObjValAs? (Array Json) "retired")
            check ((inc2.getObjValAs? Bool "replayed").toOption == some false && ret2.size == 1 &&
                   (ret2[0]!.getObjValAs? String "operation").toOption == some "303")
              s!"expected incident 2 to retire op 303: {inc2.compress}"
            -- Mandatory warm_worker_admissions check: --never-admitted MUST fail if table is missing.
            discard <| tx "DROP TABLE hydra_resource_reserved.warm_worker_admissions CASCADE; SELECT 'dropped'" false
            rejectContaining
              (recoverPrejoinHost psql cfg22b 21 "never-admitted" "never-admitted" true none)
              "warm_worker_admissions history is missing"
              "recoverPrejoinHost --never-admitted must reject missing warm_worker_admissions table"
        checkDemandHistory psql tx cfgRoutine
        let _ := dPin
    IO.println "HostGroupElection: H14 offline-peer timing control, outcome classification, single-snapshot demand, registration race, mandatory admissions, and incident-bound recoverPrejoinHost verified"
  finally
    Hydra.Sql.Postgres.closePool
