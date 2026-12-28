import HydraCompletionApi.ResourceReservation.Json
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed
import HydraElasticitySchedulerPostgres.GroupFleet.Runtime
import HydraElasticitySchedulerPostgres.WarmPool.HostGroupActivation
import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
import HydraQueue.NamedEvaluationMaterialization.Codec
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import HydraWorkerRpc.Grpc.RouteCheck

/-!
Real PostgreSQL integration test for H16 (`HostGroupFencedActivation`):
1. Non-barrier group refuses `activateGroupMember`; mismatched config vs DB
   `workerActivationBarrier` refuses in both directions.
2. Barrier group with cold peer 20 (retaining affirmative `directoryHost`,
   `directoryPort`, and `directoryRevision` after drain) and live peer 19:
   register 19 (`outcomeClass == "pending_activation"`), simulate lost reply,
   inspect before activation (`readyForLaunch == false`, `activationPending` in
   `blockingReasons`, cold peer 20 shows stored route, `activationBinding`
   retained off-host).
3. Immediate queued demand: `queryGroupRouteStatuses` (`.disabled`),
   `pool.store.grant` (`.reservationRefused`), and `pool.claimAt` (`.refused`)
   all refuse before activation!
4. Close (`drainGroupMember`) + reopen (`registerGroupMember`) 19 with zero
   grants (same actor, `generation == 0`, `directoryRevision == 1`): old
   retained `activationBinding`/`activationToken` is refused with zero writes!
5. Inspect fresh `activationBinding`, activate 19 (`replayed == false`), verify
   grant + `Start` claim now succeed (`generation` advances `0 -> 1`), then
   retry `activateGroupMember` with the same retained binding (`generation = 0`)
   and verify authoritative lost-reply readback (`replayed == true`,
   `currentGeneration == 1`) while the held charge remains preserved, and
   grant-receipt replay still succeeds even after draining/unactivating.
-/

open Lean (Json fromJson? toJson)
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

private def mkRouteServerRef (fleet : WarmPool.Postgres.Config) (claimant : UInt64) (actorRef : IO.Ref WorkerInstance) :
    IO H2.StreamHandler := do
  let actor ← actorRef.get
  let authority : Agent.Grpc.RouteAuthority := ⟨pure (fleet.wireHistory, some fleet.scope), claimant⟩
  let server := Agent.Grpc.RouteCheck.registerInstance Grpc.Server.empty (some fleet.wireHistory) authority actor
  return server.handlerFor

private def mkRouteServer (fleet : WarmPool.Postgres.Config) (claimant : UInt64) (actor : WorkerInstance) :
    IO H2.StreamHandler := do
  mkRouteServerRef fleet claimant (← IO.mkRef actor)

private def findMember (insp : Json) (claimant : UInt64) : IO Json := do
  let members ← IO.ofExcept (insp.getObjValAs? (Array Json) "members")
  let some m := members.find? (fun j => (j.getObjValAs? UInt64 "claimant").toOption == some claimant)
    | throw (IO.userError s!"missing claimant {claimant} in inspectGroup: {insp.compress}")
  return m

private def hasBlockingKind (member : Json) (kind : String) : Bool :=
  match member.getObjValAs? (Array Json) "blockingReasons" with
  | .error _ => false
  | .ok arr => arr.any fun r => (r.getObjValAs? String "kind").toOption == some kind

private def firstRealization : UInt64 := 9223372036854775808

private def snapshotReplanTables (tx : Sql.Postgres.Transaction) : IO String :=
  tx "SELECT json_build_object(
    'launches', COALESCE((SELECT json_agg(row_to_json(l) ORDER BY request_id, generation, assignment) FROM hydra_resource_reserved.launches l), '[]'::json),
    'grants', COALESCE((SELECT json_agg(row_to_json(g) ORDER BY request_id, generation, operation) FROM hydra_resource_reserved.slot_grants g), '[]'::json),
    'recoverable', COALESCE((SELECT json_agg(row_to_json(r) ORDER BY request_id, generation, operation) FROM hydra_resource_reserved.recoverable_grants r), '[]'::json))::text" true

private def testH16Case1Replan (psql : String) (tx : Sql.Postgres.Transaction)
    (fleet : WarmPool.Postgres.Config) (limits : Array ResourceReservation.Limit)
    (c : DurableQueue.PostgresAdmission.Identity.Config)
    (registry : RealizationHandoff.Registry Hydra.Evaluator.Journal.Attempt (List String) String ByteArray)
    (cfg : GroupHostConfig) (actor20 : WorkerInstance) (actor20Ref : IO.Ref WorkerInstance) : IO Unit := do
  let pool19 ← Managed.reopen tx fleet 19
  let rule : NamedEvaluationMaterialization.Rule := {
    authority := "journal", profile := "consumer", name := ["ci", "h16-replan"], output := "out"
    originStore := "local", placements := #[
      ⟨"left", "builder-a", 81, 19, "ci", "local", #[⟨"cpu", 1⟩]⟩,
      ⟨"right", "builder-b", 82, 20, "ci", "local", #[⟨"cpu", 1⟩]⟩] }
  -- Seed item on claimant 19 (already activated).
  let report : ReportMaterialization.AcceptedReport RemoteEvaluationWork.GrantCall ByteArray String :=
    ⟨⟨500, 0⟩, ⟨⟨⟨500, 0⟩, 3, ⟨4, none, "producer"⟩⟩, "h16-input".toUTF8, rule.authority⟩,
      2, rule.name, ⟨"/nix/store/h16.drv", #[(rule.output, some "/nix/store/h16-out")]⟩⟩
  let bytes ← IO.ofExcept (NamedEvaluationMaterialization.renderEvidence
    (NamedPlacement.encodeOffer limits) #[rule] 3 0 report rule.output)
  let item := report.intent (fun _ _ => bytes) rule.output
  let .registered key ← registry.ensure item | throw (IO.userError "h16 case 1: missing child key")
  discard <| DurableQueue.PostgresAdmission.Enrollment.retainRegistered tx c rule item key
  let obs ← NamedRealizationConsumer.Postgres.ManagedObservation.observe
    (tx · true) c fleet.wireHistory fleet.scope rule item key (some fleet.claimants)
  let input0 := (obs.inputs ⟨0, by decide⟩).call
  let input1 := (obs.inputs ⟨1, by decide⟩).call
  pool19.store.reserve key
  let g19 ← pool19.store.grant key input0.operation input0.request
  check (g19 == .grant (.recorded (.granted 0))) s!"h16 case 1: expected grant on 19, got {repr g19}"
  -- Register and activate fallback claimant 20.
  let r20 ← registerGroupMember psql cfg 20 actor20 true
  check ((r20.getObjValAs? String "outcomeClass").toOption == some "pending_activation")
    s!"h16 case 1: expected pending_activation for 20: {r20.compress}"
  let m20Before ← findMember (← inspectGroup psql cfg) 20
  let bind20Before : ActivationBinding ← IO.ofExcept (fromJson? (← IO.ofExcept (m20Before.getObjVal? "activationBinding")))
  let act20Before ← activateGroupMember psql cfg bind20Before
  check ((act20Before.getObjValAs? Bool "replayed").toOption == some false)
    s!"h16 case 1: expected fresh activation of 20: {act20Before.compress}"
  let openPool (who : UInt64) := do
    let p ← Managed.reopen tx fleet who
    return (p.journal, p.store)
  let beforeSnap ← snapshotReplanTables tx
  -- Simulate race: fallback 20 is closed & reopened between eligibility check and writer transaction!
  let raceRes ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireAndReplanConditional
    tx c fleet.wireHistory fleet.scope rule item key 19 (some 20)
    (fun next => do
      check (next == 20) s!"h16 case 1: expected fallback 20, got {next}"
      discard <| drainGroupMember psql cfg 20
      let reopened ← registerGroupMember psql cfg 20 actor20 true
      check ((reopened.getObjValAs? String "outcomeClass").toOption == some "pending_activation")
        s!"h16 case 1: expected pending_activation on race reopen: {reopened.compress}"
      return true)
    openPool (requireReplacement := true) (some fleet.claimants)
  check (raceRes == .fallbackUnavailable)
    s!"h16 case 1: expected .fallbackUnavailable when fallback closed & reopened before writer tx, got {repr raceRes}"
  let afterSnap ← snapshotReplanTables tx
  check (beforeSnap == afterSnap)
    s!"h16 case 1: expected zero DB writes on .fallbackUnavailable"
  -- Sub-case (b): drain, reopen fallback 20 as a DIFFERENT actor/opening on the same host:port,
  -- and activate that new opening -> replan succeeds (.replanned 20 82 1), and the new actor claims assignment 1!
  let actor20Next ← IO.ofExcept (WorkerInstance.parse "worker-20-boot-2")
  actor20Ref.set actor20Next
  do
    let cfgNext := cfg
    let drainedNext ← drainGroupMember psql cfgNext 20
    check ((drainedNext.getObjValAs? Bool "closed").toOption == some true)
      s!"h16 case 1b: expected closed peer 20: {drainedNext.compress}"
    let reopenedNext ← registerGroupMember psql cfgNext 20 actor20Next true
    check ((reopenedNext.getObjValAs? String "outcomeClass").toOption == some "pending_activation")
      s!"h16 case 1b: expected pending_activation for new actor: {reopenedNext.compress}"
    let m20Next ← findMember (← inspectGroup psql cfgNext) 20
    let bind20Next : ActivationBinding ← IO.ofExcept (fromJson? (← IO.ofExcept (m20Next.getObjVal? "activationBinding")))
    check (bind20Next.actor == actor20Next && bind20Next.activationToken != bind20Before.activationToken)
      "h16 case 1b: expected fresh activation binding for new actor"
    let act20Next ← activateGroupMember psql cfgNext bind20Next
    check ((act20Next.getObjValAs? Bool "replayed").toOption == some false)
      s!"h16 case 1b: expected fresh activation of new actor: {act20Next.compress}"
    let okRes ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireAndReplanConditional
      tx c fleet.wireHistory fleet.scope rule item key 19 (some 20)
      (fun _ => pure true) openPool (requireReplacement := true) (some fleet.claimants)
    check (okRes == .replanned 20 82 1)
      s!"h16 case 1b: expected .replanned 20 82 1 after activating new fallback opening, got {repr okRes}"
    let pool20 ← Managed.reopen tx fleet 20
    let claimed ← pool20.claimAt (fleet.route 20) actor20Next
      ⟨key, input1.operation, 20, 1, input1.request.descriptor⟩ ⟨"h16-b2", "h16-o2"⟩
    check (claimed == .acquired)
      s!"h16 case 1b: expected newly activated actor to claim assignment 1, got {repr claimed}"

def main (args : List String) : IO Unit := do
  let [psql, services, _dir] := args
    | throw (IO.userError "expected psql services directory")
  let plainTarget : Sql.Postgres.ServiceTarget := ⟨"h16_plain", services⟩
  let barrierTarget : Sql.Postgres.ServiceTarget := ⟨"h16_barrier", services⟩
  let plainTx := (plainTarget.connection psql).transaction
  let tx := (barrierTarget.connection psql).transaction
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 8⟩]
  let claimants : Array UInt64 := #[19, 20]
  let actor19 ← IO.ofExcept (WorkerInstance.parse "worker-19-boot-1")
  let actor20 ← IO.ofExcept (WorkerInstance.parse "worker-20-boot-1")
  try
    -- Case 1: Non-barrier group refuses activateGroupMember; mismatched config vs DB refuses in both directions.
    let plainWire := Sql.encodeBlob (← IO.getRandomBytes 32)
    let plainScope := Sql.encodeBlob (← IO.getRandomBytes 32)
    let plainFleet ← Managed.Election.provisionWith plainTx ⟨"", plainWire, "warm", limits, plainScope, claimants⟩ false
    check (!(← Managed.hasActivationBarrier plainTx)) "expected plain fleet without activation barrier"
    ExecutorDirectory.Postgres.provision plainTx ⟨"hydra_resource_reserved", plainFleet.wireHistory, plainFleet.scope⟩
    let plainCfg : GroupHostConfig := {
      postgres := plainTarget
      history := plainFleet.history
      wireHistory := plainFleet.wireHistory
      scope := plainFleet.scope
      pool := plainFleet.pool
      resourceLimits := limits
      claimants
      members := #[
        { claimant := 19, host := "127.0.0.1", port := 50119 },
        { claimant := 20, host := "127.0.0.1", port := 50120 }
      ]
      quietMs := 200 }
    let dummyBinding : ActivationBinding := {
      pool := plainFleet.pool, history := plainFleet.history
      wireHistory := plainFleet.wireHistory, scope := plainFleet.scope
      claimant := 19, actor := actor19, host := "127.0.0.1", port := 50119
      generation := 0, directoryRevision := 1, activationToken := "act-19-1-dummy" }
    rejectContaining (activateGroupMember psql plainCfg dummyBinding)
      "lacks workerActivationBarrier"
      "non-barrier group must refuse activateGroupMember"
    rejectContaining (inspectGroup psql { plainCfg with workerActivationBarrier := some true })
      "workerActivationBarrier mismatch"
      "non-barrier DB must refuse workerActivationBarrier=true config"

    -- Provision barrier group.
    let wireHistory := Sql.encodeBlob (← IO.getRandomBytes 32)
    let scope := Sql.encodeBlob (← IO.getRandomBytes 32)
    let fleet ← Managed.Election.provisionWith tx ⟨"", wireHistory, "warm", limits, scope, claimants⟩ true
    check (← Managed.hasActivationBarrier tx) "expected barrier fleet with warm_worker_activations"
    ExecutorDirectory.Postgres.provision tx ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
    let pool19 ← Managed.reopen tx fleet 19
    let some pin19 := pool19.store.lineage | throw (IO.userError "missing lineage on barrier fleet")
    let replanCfg : DurableQueue.PostgresAdmission.Identity.Config :=
      ⟨pin19, ← DurableQueue.PostgresAdmission.Identity.freshOrigin, fleet.pool, limits, #[], none, none⟩
    discard <| PostgresJobsetRunRegistry.openWith tx
    let replanRegistry ← PostgresRealizationRegistration.openWith tx
      DurableQueue.firstRealization
      DurableQueue.lastRealization
    DurableQueue.PostgresAdmission.Identity.provisionSource tx replanCfg
    DurableQueue.PostgresAdmission.Identity.provisionLedger tx tx replanCfg .managedWarm
    DurableQueue.PostgresAdmission.Identity.provisionCaller tx tx replanCfg .managedWarm
    DurableQueue.PostgresAdmission.Identity.provisionEnrollment tx tx replanCfg .managedWarm
    let pool20 ← Managed.reopen tx fleet 20
    let route19 := fleet.route 19

    serve (mkRouteServer fleet 19 actor19) fun port19 => do
      let actor20Ref ← IO.mkRef actor20
      serve (mkRouteServerRef fleet 20 actor20Ref) fun port20 => do
        let mkCfg (port20 : Nat) (barrierOpt : Option Bool := some true) : GroupHostConfig := {
          postgres := barrierTarget
          history := fleet.history
          wireHistory := fleet.wireHistory
          scope := fleet.scope
          pool := fleet.pool
          resourceLimits := limits
          claimants
          members := #[
            { claimant := 19, host := "127.0.0.1", port := port19.toNat },
            { claimant := 20, host := "127.0.0.1", port := port20 }
          ]
          quietMs := 200
          workerActivationBarrier := barrierOpt }

        let port20 := port20.toNat
        let cfg20 := mkCfg port20
        rejectContaining (inspectGroup psql { cfg20 with workerActivationBarrier := some false })
          "workerActivationBarrier mismatch"
          "barrier DB must refuse workerActivationBarrier=false config"
        let r20 ← registerGroupMember psql cfg20 20 actor20 true
        check ((r20.getObjValAs? String "outcomeClass").toOption == some "pending_activation")
          s!"expected pending_activation for 20, got {r20.compress}"
        let d20 ← drainGroupMember psql cfg20 20
        check ((d20.getObjValAs? Bool "closed").toOption == some true &&
               (d20.getObjValAs? Nat "directoryRevision").toOption == some 1)
          s!"expected closed peer 20 at revision 1: {d20.compress}"

          let cfg := mkCfg port20

        -- Case 2: Register 19 (pending_activation), simulate lost reply, inspect before activation.
        let r19First ← registerGroupMember psql cfg 19 actor19 true
        check ((r19First.getObjValAs? String "outcomeClass").toOption == some "pending_activation")
          s!"expected pending_activation for 19, got {r19First.compress}"
        let insp1 ← inspectGroup psql cfg
        check ((insp1.getObjValAs? Bool "workerActivationBarrier").toOption == some true)
          s!"expected workerActivationBarrier=true in inspectGroup: {insp1.compress}"
        let m19First ← findMember insp1 19
        check ((m19First.getObjValAs? Bool "readyForLaunch").toOption == some false &&
               hasBlockingKind m19First "activationPending" &&
               (m19First.getObjValAs? Bool "activationRequired").toOption == some true &&
               (m19First.getObjValAs? Bool "activated").toOption == some false)
          s!"expected activationPending and readyForLaunch=false for 19: {m19First.compress}"
        let m20Cold ← findMember insp1 20
        check ((m20Cold.getObjValAs? String "directoryHost").toOption == some "127.0.0.1" &&
               (m20Cold.getObjValAs? Nat "directoryPort").toOption == some port20 &&
               (m20Cold.getObjValAs? Nat "directoryRevision").toOption == some 1 &&
               (m20Cold.getObjValAs? String "directoryWorker").toOption == some actor20.text &&
               (m20Cold.getObjVal? "activationBinding").toOption == some Json.null)
          s!"expected affirmative stored route on cold peer 20: {m20Cold.compress}"
        let binding1Json ← IO.ofExcept (m19First.getObjVal? "activationBinding")
        let binding1 : ActivationBinding ← IO.ofExcept (fromJson? binding1Json)
        let seq1Str ← tx "SELECT opening_seq::text FROM hydra_resource_reserved.warm_worker_activations WHERE claimant = 19" true
        let some seq1 := seq1Str.toNat? | throw (IO.userError s!"invalid opening_seq: {seq1Str}")
        check (binding1.activationToken == mintActivationToken 19 seq1 actor19)
          s!"mintActivationToken mismatch on opening 1: lean={mintActivationToken 19 seq1 actor19} pg={binding1.activationToken}"
        check (binding1.claimant == 19 && binding1.actor == actor19 &&
               binding1.generation == 0 && binding1.directoryRevision == 1 &&
               binding1.host == "127.0.0.1" && binding1.port == port19.toNat)
          s!"unexpected first activationBinding: {binding1Json.compress}"

        -- Case 3: Immediate queued demand is fenced across route status, grant, and claimAt before activation.
        let routes : Array Hydra.Controller.NamedRealizationConsumer.Route := #[
          { claimant := 19, host := "127.0.0.1", port := port19.toNat },
          { claimant := 20, host := "127.0.0.1", port := port20 }
        ]
        let statuses ← SchedulerPostgresHost.GroupFleet.queryGroupRouteStatuses tx fleet routes
        check ((statuses[(19 : UInt64)]?).map (·.1) == some .disabled && (statuses[(20 : UInt64)]?).map (·.1) == some .disabled)
          s!"expected both unactivated members .disabled in queryGroupRouteStatuses"
        let desc1 ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"d1", #[⟨"cpu", 1⟩]⟩)
        pool19.store.reserve ⟨firstRealization + 10, 0⟩
        let gRefused ← pool19.store.grant ⟨firstRealization + 10, 0⟩ 101 ⟨19, none, desc1⟩
        check (gRefused == .reservationRefused)
          s!"expected .reservationRefused before activation, got {repr gRefused}"
        -- Direct SQL grant bypass (e.g., replan / successor path) must also be blocked by trigger.
        rejectContaining
          (tx s!"SELECT hydra_resource_reserved.record_grant_request({firstRealization + 10}, 0, 102, 19, NULL, decode('{Sql.encodeBlob desc1.toUTF8}', 'hex'))" false)
          "hydra_activation_barrier_refused"
          "direct record_grant_request bypass on unactivated worker must be refused by trigger"
        -- Direct Start/claim fence check runs after Case 5 so claimant 19 remains at generation=0 for Case 4.
        let _ := pool20

        -- Case 4: Close + reopen 19 with ZERO grants (same actor, generation=0, directoryRevision=1):
        -- old retained activationBinding/token MUST be refused with zero writes!
        let d19 ← drainGroupMember psql cfg 19
        check ((d19.getObjValAs? Bool "closed").toOption == some true &&
               (d19.getObjValAs? Nat "generation").toOption == some 0 &&
               (d19.getObjValAs? Nat "directoryRevision").toOption == some 1)
          s!"expected clean zero-grant drain of 19: {d19.compress}"
        let r19Second ← registerGroupMember psql cfg 19 actor19 true
        check ((r19Second.getObjValAs? String "outcomeClass").toOption == some "pending_activation" &&
               (r19Second.getObjValAs? Nat "generation").toOption == some 0 &&
               (r19Second.getObjValAs? Nat "directoryRevision").toOption == some 1)
          s!"expected zero-grant reopen of 19 at rev 1: {r19Second.compress}"
        rejectContaining (activateGroupMember psql cfg binding1)
          "stale or invalidated activation token"
          "old activation token must be invalidated after close+reopen with zero grants and same actor"
        let actFlagAfterReject ← tx "SELECT activated::text FROM hydra_resource_reserved.warm_worker_activations WHERE claimant = 19" true
        check (actFlagAfterReject == "false")
          s!"expected rejected activation to perform zero writes, got activated={actFlagAfterReject}"

        -- Case 5: Inspect fresh binding, activate (replayed=false), verify grant + claim succeed (gen 0 -> 1),
        -- then replay same retained binding (gen=0) and verify replayed=true with currentGeneration=1!
        let insp2 ← inspectGroup psql cfg
        let m19Second ← findMember insp2 19
        let binding2Json ← IO.ofExcept (m19Second.getObjVal? "activationBinding")
        let binding2 : ActivationBinding ← IO.ofExcept (fromJson? binding2Json)
        let seq2Str ← tx "SELECT opening_seq::text FROM hydra_resource_reserved.warm_worker_activations WHERE claimant = 19" true
        let some seq2 := seq2Str.toNat? | throw (IO.userError s!"invalid opening_seq: {seq2Str}")
        check (binding2.activationToken == mintActivationToken 19 seq2 actor19)
          s!"mintActivationToken mismatch on opening 2: lean={mintActivationToken 19 seq2 actor19} pg={binding2.activationToken}"
        check (binding2.activationToken != binding1.activationToken &&
               binding2.generation == 0 && binding2.directoryRevision == 1)
          s!"expected fresh distinct activation token on second opening"
        let actFresh ← activateGroupMember psql cfg binding2
        check ((actFresh.getObjValAs? String "status").toOption == some "activated" &&
               (actFresh.getObjValAs? String "outcomeClass").toOption == some "activated" &&
               (actFresh.getObjValAs? Bool "replayed").toOption == some false &&
               (actFresh.getObjValAs? Nat "activatedGeneration").toOption == some 0 &&
               (actFresh.getObjValAs? Nat "currentGeneration").toOption == some 0)
          s!"unexpected fresh activation reply: {actFresh.compress}"
        let statusesAfter ← SchedulerPostgresHost.GroupFleet.queryGroupRouteStatuses tx fleet routes
        check ((statusesAfter[(19 : UInt64)]?).map (·.1) == some .serving &&
               (statusesAfter[(20 : UInt64)]?).map (·.1) == some .disabled)
          s!"expected 19 .serving and cold 20 .disabled after activating 19"
        let inspReady ← inspectGroup psql cfg
        let m19Ready ← findMember inspReady 19
        check ((m19Ready.getObjValAs? Bool "readyForLaunch").toOption == some true &&
               (m19Ready.getObjValAs? Bool "activated").toOption == some true)
          s!"expected 19 readyForLaunch=true after activation: {m19Ready.compress}"
        let gOk ← pool19.store.grant ⟨firstRealization + 10, 0⟩ 101 ⟨19, none, desc1⟩
        check (gOk == .grant (.recorded (.granted 0)))
          s!"expected grant to succeed after activation, got {repr gOk}"
        let cOk ← pool19.claimAt route19 actor19
          ⟨⟨firstRealization + 10, 0⟩, 101, 19, 0, desc1⟩ ⟨"b2", "o2"⟩
        check (cOk == .acquired)
          s!"expected Start claim to succeed after activation, got {repr cOk}"
        -- Authoritative lost-reply readback with binding2 (generation=0) after generation advanced to 1.
        let actReplay ← activateGroupMember psql cfg binding2
        check ((actReplay.getObjValAs? String "status").toOption == some "activated" &&
               (actReplay.getObjValAs? String "outcomeClass").toOption == some "activated" &&
               (actReplay.getObjValAs? Bool "replayed").toOption == some true &&
               (actReplay.getObjValAs? Nat "activatedGeneration").toOption == some 0 &&
               (actReplay.getObjValAs? Nat "currentGeneration").toOption == some 1)
          s!"unexpected lost-reply readback after generation advance: {actReplay.compress}"
        -- Seed a second granted-but-unclaimed slot while 19 is activated, then unactivate 19
        -- to verify both grant-receipt replay AND the Start/claim fence on a pre-existing grant.
        pool19.store.reserve ⟨firstRealization + 11, 0⟩
        let descFence ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"fence", #[⟨"cpu", 1⟩]⟩)
        let gFenceOk ← pool19.store.grant ⟨firstRealization + 11, 0⟩ 201 ⟨19, none, descFence⟩
        check (gFenceOk == .grant (.recorded (.granted 0)))
          s!"expected grant 201 to succeed while activated, got {repr gFenceOk}"
        -- Verify held charges are preserved and grant-receipt replay still works after unactivating.
        let heldBefore ← tx "SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held" true
        check (heldBefore == "2") s!"expected 2 held charges preserved, got {heldBefore}"
        discard <| tx "UPDATE hydra_resource_reserved.warm_worker_activations SET activated = false, activated_instance = NULL, activated_generation = NULL, activated_revision = NULL, activated_host = NULL, activated_port = NULL WHERE claimant = 19; SELECT 'reset'" false
        let gReplay ← pool19.store.grant ⟨firstRealization + 10, 0⟩ 101 ⟨19, none, desc1⟩
        check (gReplay == .grant (.recorded (.granted 0)))
          s!"expected existing grant-receipt replay to remain preserved even when unactivated, got {repr gReplay}"
        -- Direct Start/claim fence check on the unactivated worker with pre-existing unclaimed grant 201.
        let cRefused ← pool19.claimAt route19 actor19
          ⟨⟨firstRealization + 11, 0⟩, 201, 19, 0, descFence⟩ ⟨"b1", "o1"⟩
        check (cRefused == .refused)
          s!"expected pool.claimAt .refused before activation, got {repr cRefused}"
        -- H16 Case 1: replan-unused --require-replacement where fallback 20 is closed & reopened
        -- between eligibility check and writer transaction -> .fallbackUnavailable, zero writes;
        -- then activate fallback 20 -> .replanned 20 82 1.
        do
          let cfgLive := cfg
          let inspLive ← inspectGroup psql cfgLive
          let m19Live ← findMember inspLive 19
          let b19Live : ActivationBinding ← IO.ofExcept (fromJson? (← IO.ofExcept (m19Live.getObjVal? "activationBinding")))
          discard <| activateGroupMember psql cfgLive b19Live
          testH16Case1Replan psql tx fleet limits replanCfg replanRegistry cfgLive actor20 actor20Ref
        -- H16 Request #3a: Adding a new claimant row to warm_workers seeds warm_worker_activations
        -- unactivated (opening_seq = 0, activated = false) via seed_warm_worker_activation_barrier
        -- while preserving existing holds and fencing grants for the new claimant.
        pool19.store.reserve ⟨firstRealization + 19, 0⟩
        let heldPreSeed ← tx "SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held" true
        discard <| tx "INSERT INTO hydra_resource_reserved.warm_workers (claimant) VALUES (21) ON CONFLICT (claimant) DO NOTHING; SELECT 'seeded'" false
        let seedRow ← tx "SELECT opening_seq::text || ':' || activated::text FROM hydra_resource_reserved.warm_worker_activations WHERE claimant = 21" true
        check (seedRow == "0:false")
          s!"expected newly inserted claimant 21 seeded unactivated (0:false), got {seedRow}"
        let heldPostSeed ← tx "SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held" true
        check (heldPostSeed == heldPreSeed)
          s!"expected existing holds preserved on claimant seed: before={heldPreSeed} after={heldPostSeed}"
        rejectContaining
          (tx s!"SELECT hydra_resource_reserved.record_grant_request({firstRealization + 19}, 0, 909, 21, NULL, decode('{Sql.encodeBlob desc1.toUTF8}', 'hex'))" false)
          "hydra_activation_barrier_refused"
          "direct record_grant_request on unactivated added claimant 21 must be refused by trigger"
        discard <| tx "DELETE FROM hydra_resource_reserved.warm_worker_activations WHERE claimant = 21; DELETE FROM hydra_resource_reserved.warm_workers WHERE claimant = 21; SELECT 'cleaned'" false
        -- H16 Request #3b: Dropping guard_activation_barrier makes the barrier schema incomplete;
        -- hasActivationBarrierRo, inspectGroup, and activateGroupMember must refuse explicitly.
        discard <| tx "DROP TRIGGER guard_activation_barrier ON hydra_resource_reserved.recoverable_grants; SELECT 'dropped'" false
        rejectContaining
          (WarmPool.Postgres.Managed.hasActivationBarrierRo tx.toReadOnly)
          "incomplete workerActivationBarrier schema"
          "hasActivationBarrierRo must reject incomplete barrier schema"
        rejectContaining
          (inspectGroup psql cfg)
          "incomplete workerActivationBarrier schema"
          "inspectGroup must reject incomplete barrier schema"
        rejectContaining
          (activateGroupMember psql cfg binding2)
          "incomplete workerActivationBarrier schema"
          "activateGroupMember must reject incomplete barrier schema"
    IO.println "HostGroupFencedActivation: H16 barrier fences, mintActivationToken SHA-256 parity, close+reopen token invalidation, Case 1 replan race, expansion seeding, incomplete schema refusal, fresh activation, lost-reply readback, and grant-receipt replay verified"
  finally
    Hydra.Sql.Postgres.closePool