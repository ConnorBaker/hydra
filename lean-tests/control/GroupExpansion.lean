import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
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
    ⟨"registration-v1", e.ledgerHistory, Sql.encodeBlob eBind,
     #[(toJson (project, jobset)).compress], (firstRealization, lastRealization),
     e.evaluationOrigin, e.realizationOrigin, none, false, none⟩
  let dId : PostgresRegistration.Cursor.Identity :=
    ⟨"registration-v1", d.ledgerHistory, Sql.encodeBlob dBind,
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
  let (recB, _, newRuleB, eHistB) ← setupLane "exp_eval_b" "b" (← Hydra.Evaluator.JournalAuthority.fresh).val ["ci", "b"]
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
  -- Idempotent retry must succeed and produce identical updated receipts.
  let updated2 ← GroupExpansion.expandGroup psql expandCfg validate
  check (updated1.compress == updated2.compress) "group expansion retry was not idempotent"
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
  -- Historical pre-expansion child resolves through report_policy_history + group_migrations
  -- and observes cleanly against the expanded 8-slot fleet roster!
  let curPolA := Sql.encodeBlob (ScheduledObservation.groupPolicyBytes newLinkA)
  let (effRule, effLimits, effPol) ← GroupExpansion.resolveRuleForItem
    eCfgA.source (mTx · true) curPolA newRuleA newLimits preItem
  check (effPol == Sql.encodeBlob oldPolA && effLimits == oldLimits &&
      effRule.placements.map (·.claimant) == oldClaimants)
    "resolved historical policy did not match pre-expansion enrollment"
  let some histPol ← GroupExpansion.lookupHistorical? (mTx · true) (Sql.encodeBlob oldPolA)
    | throw (IO.userError "lookupHistorical? missed recorded pre-expansion policy")
  check (histPol.oldPolicy == Sql.encodeBlob oldPolA && histPol.newPolicy == curPolA)
    "lookupHistorical? returned mismatched policy entry"
  let obs ← NamedRealizationConsumer.Postgres.ManagedObservation.observeWithRoster
    (mTx · true) dCfgNew wireHistory scope effRule preItem preKey newClaimants
  check (obs.winner.isNone) "unexpected winner on unscheduled pre-expansion child"
  -- Newly added claimant 23 is present in warm_workers and unheld.
  let workerCount ← mTx "SELECT count(*) FROM hydra_resource_reserved.warm_workers" true
  check (workerCount == "8") s!"expected 8 warm_workers after expansion, got {workerCount}"
  let migCompleted ← mTx "SELECT completed FROM hydra_resource_reserved.group_migrations LIMIT 1" true
  check (migCompleted == "t") "group_migrations row not marked completed"
  IO.println "H9 shared 2-lane group expanded 4->8 slots idempotently, fenced old 4-slot config, and resolved pre-expansion child under expanded roster"
