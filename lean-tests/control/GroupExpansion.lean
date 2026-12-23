import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraQueueNix.NamedPlacement.Offer
import HydraElasticityPostgres.Managed
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraQueuePostgres.HeldRound
import HydraSqlPostgres.Service

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open NamedEvaluationMaterialization RealizationHandoff
open NamedEvaluationMaterialization.Postgres
open WarmPool.Postgres

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def reject (op : IO α) (reason : String) : IO Unit := do
  let .error _ ← op.toBaseIO | throw (IO.userError reason)

private def mkPlacement (id worker : String) (op claimant : UInt64) : NamedPlacement :=
  ⟨id, worker, op, claimant, "ci", "local", #[⟨"cpu", 1⟩]⟩

private def mkRule (auth : String) (name : List String) (claimants : Array UInt64) : Rule := {
  authority := auth, profile := "source", name, output := "out"
  originStore := "local", storeDir := "/nix/store"
  placements := claimants.mapIdx fun i c => mkPlacement s!"w{c}" s!"b{c}" (80 + i.toUInt64) c }

private def mkPolicyBytes (e : ScheduledConfig.History) (d : ScheduledConfig.History)
    (project jobset wireHistory scope : String) (r : Rule) : ByteArray :=
  let eLimits := e.resourceLimits.qsort (fun a b => a.name < b.name)
  let dLimits := d.resourceLimits.qsort (fun a b => a.name < b.name)
  let eBind := (ResourceReservedPostgres.HeldPage.window
    ⟨"hydra_resource_reserved", e.ledgerHistory, pure ()⟩ e.pool eLimits 0 0 .ordinary).binding
  let dBind := (ResourceReservedPostgres.HeldPage.window
    ⟨"hydra_resource_reserved", d.ledgerHistory, pure ()⟩ d.pool dLimits 0 0 .managedWarm).binding
  let eId : PostgresRegistration.Cursor.Identity :=
    ⟨"registration-v2", e.ledgerHistory, Sql.encodeBlob eBind,
     #[(toJson (project, jobset)).compress], (firstRealization, lastRealization),
     e.evaluationOrigin, e.realizationOrigin, none, false, none⟩
  let dId : PostgresRegistration.Cursor.Identity :=
    ⟨"registration-v2", d.ledgerHistory, Sql.encodeBlob dBind,
     #[], (firstRealization, lastRealization),
     d.evaluationOrigin, d.realizationOrigin, none, false, none⟩
  (toJson ("managed-first-report-group-v2", eId, (dId, wireHistory, scope), r)).compress.toUTF8

/-- End-to-end test for H9: expanding a shared 2-lane managed warm group from
4 slots `[19, 20, 21, 22]` (`cpu=4`) to 8 slots `[19..26]` (`cpu=8`), including
idempotent retry, stale old-roster fencing, and historical realization
observation under the expanded fleet roster. -/
def main (args : List String) : IO Unit := do
  let [psql, services, dir] := args | throw (IO.userError "expected psql services directory")
  let _ := dir
  let target := fun name => (⟨name, services⟩ : Sql.Postgres.ServiceTarget)
  let tx := fun name => ((target name).connection psql).primaryTransaction
  let oldClaimants : Array UInt64 := #[19, 20, 21, 22]
  let newClaimants : Array UInt64 := #[19, 20, 21, 22, 23, 24, 25, 26]
  let oldLimits : Array ResourceReservation.Limit := #[⟨"cpu", 4⟩]
  let newLimits : Array ResourceReservation.Limit := #[⟨"cpu", 8⟩]
  let wireHistory := Sql.encodeBlob (← IO.getRandomBytes 32)
  let scope := Sql.encodeBlob (← IO.getRandomBytes 32)
  let mTx := tx "exp_managed"
  let fleet ← Managed.provision mTx ⟨"", wireHistory, "warm", oldLimits, scope, oldClaimants⟩
  let pool ← Managed.reopen mTx fleet 19
  let some dPin := pool.store.lineage | throw (IO.userError "missing managed lineage")
  let dCfg : PostgresAdmission.Identity.Config :=
    ⟨dPin, ← PostgresAdmission.Identity.freshOrigin, fleet.pool, oldLimits, #[], none, none⟩
  discard <| PostgresJobsetRunRegistry.openWith mTx
  let dReg ← PostgresRealizationRegistration.openWith mTx firstRealization lastRealization
  PostgresAdmission.Identity.provisionSource mTx dCfg
  PostgresAdmission.Identity.provisionLedger mTx mTx dCfg .managedWarm
  PostgresAdmission.Identity.provisionCaller mTx mTx dCfg .managedWarm
  PostgresAdmission.Identity.provisionEnrollment mTx mTx dCfg .managedWarm
  HeldRound.Postgres.Cursor.provision mTx dPin fleet.pool oldLimits
    #[.realization firstRealization lastRealization oldClaimants] .managedWarm
  discard <| HeldRound.Postgres.Cursor.openSource mTx
    ⟨.realization firstRealization lastRealization oldClaimants, dPin, fleet.pool, oldLimits, .managedWarm⟩ 1
  let dHist : ScheduledConfig.History := {
    registry := target "exp_managed", ledger := target "exp_managed"
    evaluationOrigin := dCfg.origin.evaluation, realizationOrigin := dCfg.origin.realization
    ledgerHistory := dPin.identity, pool := fleet.pool, resourceLimits := oldLimits }
  let evalPlacement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, #[⟨"cpu", 1⟩]⟩
  let setupLane (name jobset : String) (auth : String) (jobName : List String) :
      IO (Json × Rule × Rule × ScheduledConfig.History) := do
    let eTx := tx name
    let evalStore ← ResourceReservedPostgres.openWith eTx "evaluation" #[⟨"cpu", 2⟩]
    let some ePin := evalStore.authority.lineage | throw (IO.userError s!"missing eval pin for {name}")
    let scopeStr := (toJson ("demo", jobset)).compress
    let eCfg : PostgresAdmission.Identity.Config :=
      ⟨ePin, ← PostgresAdmission.Identity.freshOrigin, "evaluation", #[⟨"cpu", 2⟩], #[scopeStr], none, none⟩
    discard <| PostgresJobsetRunRegistry.openWith eTx
    discard <| PostgresRealizationRegistration.openWith eTx firstRealization lastRealization
    PostgresAdmission.Identity.provisionSource eTx eCfg
    PostgresAdmission.Identity.provisionLedger eTx eTx eCfg .ordinary
    PostgresAdmission.Identity.provisionCaller eTx eTx eCfg .ordinary
    PostgresAdmission.Identity.provisionEnrollment eTx eTx eCfg .ordinary
    let eHist : ScheduledConfig.History := {
      registry := target name, ledger := target name
      evaluationOrigin := eCfg.origin.evaluation, realizationOrigin := eCfg.origin.realization
      ledgerHistory := ePin.identity, pool := "evaluation", resourceLimits := #[⟨"cpu", 2⟩] }
    let oldRule := mkRule auth jobName oldClaimants
    let newRule := mkRule auth jobName newClaimants
    let link : ManagedWarm.GroupLink :=
      ⟨⟨eTx, eTx, eCfg⟩, ⟨mTx, mTx, dCfg⟩, ⟨wireHistory, scope⟩, oldRule⟩
    ManagedWarm.installGroup link
    ScheduledObservation.verifyGroup link
    let q : ScheduledConfig.Config := {
      evaluator := eHist, destination := dHist, wireHistory, scope
      evaluationPlacement := evalPlacement, rule := oldRule }
    let receipt := Json.mkObj [
      ("project", toJson "demo"), ("jobset", toJson jobset),
      ("groupedManaged", true), ("managedWarmQueue", toJson q)]
    return (receipt, oldRule, newRule, eHist)
  let (recA, oldRuleA, newRuleA, eHistA) ← setupLane "exp_eval_a" "a" (← Hydra.Evaluator.JournalAuthority.fresh).val ["ci", "a"]
  let (recB, oldRuleB, newRuleB, eHistB) ← setupLane "exp_eval_b" "b" (← Hydra.Evaluator.JournalAuthority.fresh).val ["ci", "b"]
  -- Install scheduled-trigger-group-v2 cursors (idle rev=0 on lane A, advanced rev=1 on lane B)
  -- BEFORE group expansion to verify recursive policy rewriting preserves installed cursors.
  let eCfgA0 ← eHistA.open psql #[(toJson ("demo", "a")).compress] .ordinary
  let eCfgB0 ← eHistB.open psql #[(toJson ("demo", "b")).compress] .ordinary
  let eTxA := tx "exp_eval_a"
  let eTxB := tx "exp_eval_b"
  let oldLinkA0 : ManagedWarm.GroupLink :=
    ⟨⟨fun s _ => eCfgA0.source s, eTxA, eCfgA0.config⟩,
      ⟨mTx, mTx, dCfg⟩, ⟨wireHistory, scope⟩, oldRuleA⟩
  let oldLinkB0 : ManagedWarm.GroupLink :=
    ⟨⟨fun s _ => eCfgB0.source s, eTxB, eCfgB0.config⟩,
      ⟨mTx, mTx, dCfg⟩, ⟨wireHistory, scope⟩, oldRuleB⟩
  let targetA ← Hydra.Evaluator.JournalAuthority.fresh
  let targetB ← Hydra.Evaluator.JournalAuthority.fresh
  let pollA0 : Successor.GroupPoll.Config :=
    ⟨⟨oldLinkA0, (toJson ("demo", "a")).compress, evalPlacement, false⟩, targetA, false, false⟩
  let pollB0 : Successor.GroupPoll.Config :=
    ⟨⟨oldLinkB0, (toJson ("demo", "b")).compress, evalPlacement, false⟩, targetB, false, false⟩
  -- Create only the successor table stubs needed by GroupPoll.verify on both separate lane DBs.
  for eTx in [eTxA, eTxB] do
    PostgresSql.checkReply eTx s!"
      CREATE TABLE IF NOT EXISTS hydra_resource_reserved.report_successors (
        request_id numeric, generation numeric, evidence bytea);
      CREATE TABLE IF NOT EXISTS hydra_resource_reserved.successor_selection (
        request_id numeric, generation numeric, ticket bytea);
      CREATE TABLE IF NOT EXISTS hydra_resource_reserved.successor_delivery (
        request_id numeric, generation numeric, child bytea);
      SELECT 'ok'" "ok" "failed to stub lane successor tables"
  Successor.GroupPoll.install pollA0
  Successor.GroupPoll.install pollB0
  let scopeBHex ← eTxB "SELECT encode(scope, 'hex') FROM hydra_resource_reserved.trigger_cursor LIMIT 1" true
  let scopeBText ← IO.ofExcept (PostgresSql.decodeHexUtf8 "decode lane B trigger_cursor scope" scopeBHex)
  let markerB := (toJson (scopeBText, ((1 : UInt64), (1 : UInt64)))).compress
  PostgresSql.checkReply eTxB s!"
    UPDATE hydra_resource_reserved.trigger_cursor
      SET revision = 1, marker = {PostgresSql.sqlUtf8Bytes markerB};
    SELECT 'ok'" "ok" "failed to advance lane B trigger_cursor"
  -- Register and enroll a pre-expansion realization on lane A.
  let oldPolA := mkPolicyBytes eHistA dHist "demo" "a" wireHistory scope oldRuleA
  let evalOp ← IO.getRandomBytes 32
  let evalDesc ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create
    ⟨1, 0⟩ oldRuleA.authority oldRuleA.profile "in".toUTF8 evalOp true)
  let evalBound ← IO.ofExcept (ResourceReservation.Binding.encode ⟨evalDesc.encode, #[⟨"cpu", 1⟩]⟩)
  let report : ReportMaterialization.AcceptedReport RemoteEvaluationWork.GrantCall ByteArray String :=
    ⟨⟨1, 0⟩, ⟨⟨⟨1, 0⟩, 3, ⟨4, none, evalBound⟩⟩, evalDesc.source, oldRuleA.authority⟩,
      0, oldRuleA.name, ⟨"/nix/store/pre.drv", #[(oldRuleA.output, some "/nix/store/out")]⟩⟩
  let baseEv ← IO.ofExcept (renderEvidence (NamedPlacement.encodeOffer oldLimits) #[oldRuleA] 3 0 report oldRuleA.output)
  let evJson ← IO.ofExcept (Json.parse (← IO.ofExcept (PostgresSql.decodeUtf8 "utf8" baseEv)))
  let firstEvalJson := toJson ((4 : UInt64), evalBound, "{}")
  let parentJson := toJson (Sql.encodeBlob oldPolA, (1 : UInt64), (0 : UInt64))
  let preItem := report.intent (fun _ _ =>
    ((evJson.setObjVal! "firstEvaluation" firstEvalJson).setObjVal! "managedEvaluation" parentJson).compress.toUTF8) oldRuleA.output
  let .registered preKey ← dReg.ensure preItem | throw (IO.userError "failed to register pre-expansion child")
  discard <| PostgresAdmission.Enrollment.retainRegistered mTx dCfg oldRuleA preItem preKey
  -- Execute fenced end-to-end group expansion (4 -> 8 slots).
  let expandCfg : GroupExpansion.Config := {
    realizationResourceLimits := newLimits
    lanes := #[⟨recA, newRuleA⟩, ⟨recB, newRuleB⟩] }
  let validate := fun lim r => NamedPlacement.validate lim r.storeDir r.originStore r.output r.placements
  let updated1 ← GroupExpansion.expandGroup psql expandCfg validate
  let epoch1 ← mTx "SELECT epoch FROM hydra_resource_reserved.warm_fleet LIMIT 1" true
  check (epoch1 == "1") s!"expected epoch 1 after first expansion, got {epoch1}"
  -- Idempotent retry must succeed, produce identical updated receipts, and NOT advance epoch.
  let updated2 ← GroupExpansion.expandGroup psql expandCfg validate
  check (updated1.compress == updated2.compress) "group expansion retry was not idempotent"
  let epoch1Retry ← mTx "SELECT epoch FROM hydra_resource_reserved.warm_fleet LIMIT 1" true
  check (epoch1Retry == "1") s!"expected epoch 1 after idempotent retry, got {epoch1Retry}"
  -- Old 4-slot link MUST now fail verification (fenced!).
  let eCfgA ← eHistA.open psql #[(toJson ("demo", "a")).compress] .ordinary
  let oldLinkA : ManagedWarm.GroupLink :=
    ⟨⟨fun s _ => eCfgA.source s, fun s _ => eCfgA.ledger s, eCfgA.config⟩,
      ⟨mTx, mTx, dCfg⟩, ⟨wireHistory, scope⟩, oldRuleA⟩
  reject (ScheduledObservation.verifyGroup oldLinkA) "stale 4-slot link unexpectedly passed verifyGroup"
  -- Expanded 8-slot destination & lane links MUST pass verification.
  let dCfgNew : PostgresAdmission.Identity.Config := { dCfg with limits := newLimits }
  let newLinkA : ManagedWarm.GroupLink :=
    ⟨⟨fun s _ => eCfgA.source s, fun s _ => eCfgA.ledger s, eCfgA.config⟩,
      ⟨mTx, mTx, dCfgNew⟩, ⟨wireHistory, scope⟩, newRuleA⟩
  ScheduledObservation.verifyGroup newLinkA
  let eCfgB ← eHistB.open psql #[(toJson ("demo", "b")).compress] .ordinary
  let newLinkB : ManagedWarm.GroupLink :=
    ⟨⟨fun s _ => eCfgB.source s, fun s _ => eCfgB.ledger s, eCfgB.config⟩,
      ⟨mTx, mTx, dCfgNew⟩, ⟨wireHistory, scope⟩, newRuleB⟩
  ScheduledObservation.verifyGroup newLinkB
  -- Installed scheduled-trigger-group-v2 cursors (idle rev=0 and active rev=1) MUST reopen
  -- cleanly against the expanded 8-slot policy!
  let pollA1 : Successor.GroupPoll.Config :=
    ⟨⟨newLinkA, (toJson ("demo", "a")).compress, evalPlacement, false⟩, targetA, false, false⟩
  let pollB1 : Successor.GroupPoll.Config :=
    ⟨⟨newLinkB, (toJson ("demo", "b")).compress, evalPlacement, false⟩, targetB, false, false⟩
  Successor.GroupPoll.reopen pollA1
  Successor.GroupPoll.reopen pollB1
  -- Guard against any accidental report_policy_history read on the trigger registry (source) DB.
  let guardedSource := fun (sql : String) => do
    if sql.contains "report_policy_history" then
      throw (IO.userError "unexpected report_policy_history query on trigger source DB")
    eCfgA.source sql
  -- Historical pre-expansion child resolves through report_policy_history + group_migrations
  -- and observes cleanly against the expanded 8-slot fleet roster!
  let curPolA := Sql.encodeBlob (ScheduledObservation.groupPolicyBytes newLinkA)
  let (effRule, effLimits, effPol) ← GroupExpansion.resolveRuleForItem
    eCfgA.ledger (mTx · true) curPolA newRuleA newLimits preItem
  check (effPol == Sql.encodeBlob oldPolA && effLimits == oldLimits &&
      effRule.placements.map (·.claimant) == oldClaimants)
    "resolved historical policy did not match pre-expansion enrollment"
  -- Verify resolveLane never queries report_policy_history on source DB.
  let guardedLinkA : ManagedWarm.GroupLink :=
    ⟨⟨fun s _ => guardedSource s, fun s _ => eCfgA.ledger s, eCfgA.config⟩,
      ⟨mTx, mTx, dCfgNew⟩, ⟨wireHistory, scope⟩, newRuleA⟩
  let testGroup : PostgresAdmission.ManagedWarm.Group := {
    writer := mTx, config := dCfgNew, history := wireHistory, scope
    claimants := newClaimants, owners := #[]
    lanes := #[{
      rule := newRuleA, policyBytes := some (ScheduledObservation.groupPolicyBytes guardedLinkA)
      verifyPolicy := ScheduledObservation.verifyGroup guardedLinkA
      authenticate := fun _ _ => pure () }]
    attach := fun _ => throw (IO.userError "unused attach in resolveLane test") }
  let (_, laneEffRule) ← testGroup.resolveLane (some #[(ScheduledObservation.groupPolicyBytes guardedLinkA, eCfgA.ledger)]) preItem
  check (laneEffRule.placements.map (·.claimant) == oldClaimants)
    "resolveLane did not match pre-expansion rule via ledger DB"
  let some histPol ← GroupExpansion.lookupHistorical? (mTx · true) (Sql.encodeBlob oldPolA)
    | throw (IO.userError "lookupHistorical? missed recorded pre-expansion policy")
  check (histPol.oldPolicy == Sql.encodeBlob oldPolA && histPol.newPolicy == curPolA)
    "lookupHistorical? returned mismatched policy entry"
  let obs ← NamedRealizationConsumer.Postgres.ManagedObservation.observe
    (mTx · true) dCfgNew wireHistory scope effRule preItem preKey (some newClaimants)
  check (obs.winner.isNone) "unexpected winner on unscheduled pre-expansion child"
  -- Newly added claimant 23 is present in warm_workers and unheld.
  let workerCount ← mTx "SELECT count(*) FROM hydra_resource_reserved.warm_workers" true
  check (workerCount == "8") s!"expected 8 warm_workers after expansion, got {workerCount}"
  let migCompleted ← mTx "SELECT completed FROM hydra_resource_reserved.group_migrations LIMIT 1" true
  check (migCompleted == "t") "group_migrations row not marked completed"
  -- Second expansion with UNCHANGED binding (oldLimits == newLimits == #[cpu: 8], 8 -> 9 slots):
  -- replay MUST NOT increment epoch a second time (H9 roster-retry bug).
  let some lanesArr := (updated1.getObjValAs? (Array Json) "lanes").toOption
    | throw (IO.userError "missing lanes in updated1 receipt")
  let #[recA1, recB1] := lanesArr | throw (IO.userError "expected 2 updated lane receipts")
  let thirdClaimants : Array UInt64 := #[19, 20, 21, 22, 23, 24, 25, 26, 27]
  let thirdRuleA := mkRule newRuleA.authority ["ci", "a"] thirdClaimants
  let thirdRuleB := mkRule newRuleB.authority ["ci", "b"] thirdClaimants
  let expandSameBind : GroupExpansion.Config := {
    realizationResourceLimits := newLimits
    lanes := #[⟨recA1, thirdRuleA⟩, ⟨recB1, thirdRuleB⟩] }
  let updatedSame1 ← GroupExpansion.expandGroup psql expandSameBind validate
  let epoch2 ← mTx "SELECT epoch FROM hydra_resource_reserved.warm_fleet LIMIT 1" true
  check (epoch2 == "2") s!"expected epoch 2 after same-binding expansion, got {epoch2}"
  let updatedSame2 ← GroupExpansion.expandGroup psql expandSameBind validate
  check (updatedSame1.compress == updatedSame2.compress) "same-binding expansion retry receipts differed"
  let epoch2Retry ← mTx "SELECT epoch FROM hydra_resource_reserved.warm_fleet LIMIT 1" true
  check (epoch2Retry == "2") s!"expected epoch 2 after same-binding retry, got {epoch2Retry}"
  let thirdLinkA : ManagedWarm.GroupLink := { newLinkA with rule := thirdRuleA }
  let thirdLinkB : ManagedWarm.GroupLink := { newLinkB with rule := thirdRuleB }
  Successor.GroupPoll.reopen { pollA1 with group := { pollA1.group with link := thirdLinkA } }
  Successor.GroupPoll.reopen { pollB1 with group := { pollB1.group with link := thirdLinkB } }
  IO.println "H9 shared 2-lane group expanded 4->8 and same-binding 8->9 idempotently, reopened v2 trigger cursors, fenced old config, and resolved pre-expansion child via ledger DB"
