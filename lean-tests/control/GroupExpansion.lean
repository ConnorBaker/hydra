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
import HydraTestSupport.Assertions

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open NamedEvaluationMaterialization RealizationHandoff
open NamedEvaluationMaterialization.Postgres
open WarmPool.Postgres
open Hydra.TestSupport (check reject)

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
    Hydra.Sql.checkReply eTx s!"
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
  let scopeBText ← IO.ofExcept (Hydra.Sql.decodeHexUtf8 "decode lane B trigger_cursor scope" scopeBHex)
  let markerB := (toJson (scopeBText, ((1 : UInt64), (1 : UInt64)))).compress
  Hydra.Sql.checkReply eTxB s!"
    UPDATE hydra_resource_reserved.trigger_cursor
      SET revision = 1, marker = {Hydra.Sql.Postgres.sqlUtf8Bytes markerB};
    SELECT 'ok'" "ok" "failed to advance lane B trigger_cursor"
  -- Register and enroll a pre-expansion trigger, evaluator grant, checkpoint, and child on lane A.
  let oldPolA := mkPolicyBytes eHistA dHist "demo" "a" wireHistory scope oldRuleA
  let evalOp ← IO.getRandomBytes 32
  let evalDesc ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create
    ⟨1, 0⟩ oldRuleA.authority oldRuleA.profile "in".toUTF8 evalOp true)
  let evalBound ← IO.ofExcept (ResourceReservation.Binding.encode ⟨evalDesc.encode, #[⟨"cpu", 1⟩]⟩)
  let scopeA := (toJson ("demo", "a")).compress
  let evalRegA ← PostgresJobsetRunRegistry.openWith eTxA
  let evalTokA := "tok-pre-expand".toUTF8
  let evalReqA := "req-pre-expand".toUTF8
  let evalBindA := (Json.mkObj [
    ("producer", Json.mkObj [
      ("authority", toJson oldRuleA.authority),
      ("profile", toJson oldRuleA.profile),
      ("journalSource", toJson ("in".toUTF8.toList.map (·.toNat))),
      ("operation", toJson (evalOp.toList.map (·.toNat)))]),
    ("evaluationPlacement", toJson evalPlacement),
    ("selections", toJson #[Json.mkObj [("name", toJson oldRuleA.name), ("output", toJson oldRuleA.output)]])
  ]).compress.toUTF8
  let .accepted evalRunA ← evalRegA.ensure scopeA.toUTF8 evalTokA evalReqA evalBindA
    | throw (IO.userError "failed to register pre-expansion trigger")
  check (evalRunA.attempt == ⟨1, 0⟩) s!"expected trigger attempt 1/0, got {repr evalRunA.attempt}"
  let evalCallA : Hydra.GrantProposal.Call UInt64 UInt64 String :=
    ⟨⟨1, 0⟩, evalPlacement.operation, ⟨evalPlacement.claimant, none, evalBound⟩⟩
  let evalExpectedA : PostgresAdmission.Expected :=
    ⟨.evaluation scopeA.toUTF8 evalRunA.request evalRunA.binding evalRunA.attempt,
      evalPlacement.worker, evalPlacement.worker⟩
  PostgresAdmission.Identity.retain (fun s _ => eCfgA0.source s) eTxA eCfgA0.config evalCallA evalExpectedA
  let eStoreA ← ResourceReservedPostgres.reopen eTxA "evaluation" #[⟨"cpu", 2⟩] eHistA.ledgerHistory
  eStoreA.authority.reserve evalCallA.key
  let .grant (.recorded (.granted 0)) ← eStoreA.authority.grant evalCallA.key evalCallA.operation evalCallA.request
    | throw (IO.userError "failed to grant pre-expansion evaluation")
  let rawReportLine := (Json.mkObj [
    ("attrPath", toJson oldRuleA.name),
    ("drvPath", toJson "/nix/store/pre.drv"),
    ("outputs", Json.mkObj [(oldRuleA.output, toJson "/nix/store/out")])
  ]).compress
  let report : ReportMaterialization.AcceptedReport RemoteEvaluationWork.GrantCall ByteArray String :=
    ⟨⟨1, 0⟩, ⟨evalCallA, evalDesc.source, oldRuleA.authority⟩,
      0, oldRuleA.name, ⟨"/nix/store/pre.drv", #[(oldRuleA.output, some "/nix/store/out")]⟩⟩
  let rawReportBytes := rawReportLine.toUTF8
  let reportNameBytes := (toJson oldRuleA.name).compress.toUTF8
  Hydra.Sql.checkReply eTxA s!"
    INSERT INTO hydra_resource_reserved.report_cursor (request_id, generation, operation, frontier)
      VALUES (1, 0, {evalCallA.operation}, 1);
    INSERT INTO hydra_resource_reserved.report_rows (request_id, generation, operation, ordinal, report, name)
      VALUES (1, 0, {evalCallA.operation}, 0, {Hydra.Sql.Postgres.sqlBytes rawReportBytes}, {Hydra.Sql.Postgres.sqlBytes reportNameBytes});
    SELECT 'ok'" "ok" "failed to seed pre-expansion report checkpoint"
  let baseEv ← IO.ofExcept (renderEvidence (NamedPlacement.encodeOffer oldLimits) #[oldRuleA] evalCallA.operation 0 report oldRuleA.output)
  let evJson ← IO.ofExcept (Json.parse (← IO.ofExcept (Hydra.Sql.decodeUtf8 "utf8" baseEv)))
  let firstEvalJson := toJson (evalCallA.request.claimant, evalBound, rawReportLine)
  let parentJson := toJson (Sql.encodeBlob oldPolA, (1 : UInt64), (0 : UInt64))
  let preItem := report.intent (fun _ _ =>
    ((evJson.setObjVal! "firstEvaluation" firstEvalJson).setObjVal! "managedEvaluation" parentJson).compress.toUTF8) oldRuleA.output
  let .registered preKey ← dReg.ensure preItem | throw (IO.userError "failed to register pre-expansion child")
  discard <| PostgresAdmission.Enrollment.retainRegistered mTx dCfg oldRuleA preItem preKey
  -- Execute fenced end-to-end group expansion (4 -> 8 slots).
  let expandCfg : GroupExpansion.Config := {
    realizationResourceLimits := newLimits
    lanes := #[⟨recA, newRuleA⟩, ⟨recB, newRuleB⟩] }
  let validate := fun lim => (NamedPlacement.encodeOffer lim).validateRule
  let changedProfiles := newRuleB.placements.map fun p =>
    if oldClaimants.contains p.claimant then p else {p with profile := "other"}
  let conflict := {newRuleB with placements := changedProfiles}
  let bad := {expandCfg with lanes := #[⟨recA, newRuleA⟩, ⟨recB, conflict⟩]}
  let .error err ← (GroupExpansion.expandGroup psql bad validate).toBaseIO
    | throw (IO.userError "accepted conflicting worker profiles")
  check (err.toString.contains "claimants and profiles" &&
    (← mTx "SELECT count(*) FROM hydra_resource_reserved.group_migrations" true) == "0")
    "profile mismatch did not refuse before migration"
  reject (GroupExpansion.expandGroup psql {expandCfg with lanes := #[⟨recA,newRuleA⟩,⟨recA,newRuleA⟩]} validate)
    "accepted duplicate lane"
  let remote := {newRuleB with placements := newRuleB.placements.map (fun p => {p with targetStore := "daemon"})}
  let .error badStore ← (GroupExpansion.expandGroup psql
    {expandCfg with lanes := #[⟨recA, newRuleA⟩, ⟨recB, remote⟩]} validate).toBaseIO
    | throw (IO.userError "accepted incompatible store")
  check (badStore.toString.contains "local managed worker placements") "wrong store refusal"
  -- A lane can name the right evaluator and claimants but another selected job.
  let stale := recB.setObjVal! "jobset" (toJson "other")
  let .error badLane ← (GroupExpansion.expandGroup psql
    {expandCfg with lanes := #[⟨recA, newRuleA⟩, ⟨stale, newRuleB⟩]} validate).toBaseIO
    | throw (IO.userError "accepted changed lane")
  check (badLane.toString.contains "incompatible evaluator history" &&
    (← mTx "SELECT count(*) FROM hydra_resource_reserved.group_migrations" true) == "0")
    "lane mismatch mutated fleet"
  -- Force admission to own the cursor while waiting on the caller. Expansion
  -- must not wait for that cursor after locking the pool. These overlapping
  -- writers are a fault injection, not a supported live-resize protocol.
  let session := ((target "exp_managed").connection psql).session
  let expand := GroupExpansion.expandGroup psql expandCfg validate
  let blocked (table : String) : IO Unit := do
    let .error err ← expand.toBaseIO | throw (IO.userError s!"expanded over an active {table}")
    check (err.toString.contains "55P03" && err.toString.contains "could not obtain lock on row" &&
      err.toString.contains table) s!"expected NOWAIT on {table}, got {err}"
    IO.println s!"overlap: {err}"
  let unchanged : IO Unit := do
    check ((← mTx "SELECT epoch FROM hydra_resource_reserved.warm_fleet" true) == "0" &&
      (← mTx "SELECT count(*) FROM hydra_resource_reserved.group_migrations" true) == "0") "partial expansion"
  -- The test service bounds the migration itself by statement_timeout.
  -- A regression that waits instead of refusing must fail with 57014, not hang.
  let admission ← session.withWrite fun gate => do
    gate.execParams "SELECT id FROM hydra_grant_proposals.scopes FOR UPDATE"
    let a ← IO.asTask (prio := .dedicated) do
      discard <| PostgresAdmission.Enrollment.retainRegistered mTx dCfg oldRuleA preItem preKey
    gate.execSql "SET LOCAL statement_timeout = '10s'; DO $$ BEGIN LOOP
      EXIT WHEN EXISTS (SELECT FROM pg_locks WHERE NOT granted AND pg_backend_pid()=ANY(pg_blocking_pids(pid)));
      PERFORM pg_sleep(0.01); END LOOP; END $$;"
    blocked "registration_cursor"
    return a
  IO.ofExcept (← IO.wait admission)
  unchanged
  session.withWrite fun gate => do
    gate.execParams "SELECT id FROM hydra_resource_reserved.held_cursor FOR UPDATE"
    blocked "held_cursor"
  unchanged
  ((target "exp_eval_b").connection psql).session.withWrite fun gate => do
    gate.execParams "SELECT id FROM hydra_resource_reserved.trigger_cursor FOR UPDATE"
    blocked "trigger_cursor"
  check ((← mTx "SELECT completed FROM hydra_resource_reserved.group_migrations" true) == "f" &&
    (← eTxA "SELECT count(*) FROM hydra_resource_reserved.report_policy_history" true) == "1" &&
    (← eTxB "SELECT count(*) FROM hydra_resource_reserved.report_policy_history" true) == "0")
    "wrong partial commit after lane B interruption"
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
    ⟨⟨fun s _ => eCfgA.source s, eTxA, eCfgA.config⟩,
      ⟨mTx, mTx, dCfgNew⟩, ⟨wireHistory, scope⟩, newRuleA⟩
  ScheduledObservation.verifyGroup newLinkA
  let eCfgB ← eHistB.open psql #[(toJson ("demo", "b")).compress] .ordinary
  let newLinkB : ManagedWarm.GroupLink :=
    ⟨⟨fun s _ => eCfgB.source s, eTxB, eCfgB.config⟩,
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
  let hideCompletion (sql : String) := mTx (sql.replace "WHERE m.completed" "WHERE false") true
  let lookup := GroupExpansion.resolveRuleForItem eCfgA.ledger
  reject (lookup hideCompletion curPolA newRuleA newLimits preItem) "accepted incomplete migration"
  reject (GroupExpansion.resolveRuleForItem eCfgB.ledger (mTx · true) curPolA newRuleA newLimits preItem)
    "accepted another lane's policy history"
  let changed (sql : String) := mTx (sql.replace "SELECT json_agg(entry ORDER BY depth)"
    "SELECT json_agg(jsonb_set(entry,'{oldLimits}','[]'::jsonb) ORDER BY depth)") true
  reject (lookup changed curPolA newRuleA newLimits preItem) "accepted changed migration limits"
  -- Alter the rows supplied to the real SQL walk, not its boolean result.
  for extra in ["m.lane_policies", -- duplicate edge
      "jsonb_build_array(jsonb_set(m.lane_policies->0,'{newPolicy}',to_jsonb('ff'::text)))", -- fork
      "jsonb_build_array(jsonb_build_object('oldPolicy',m.lane_policies->0->>'newPolicy',
        'newPolicy',m.lane_policies->0->>'oldPolicy'))"] do -- cycle
    let withExtra (sql : String) := mTx (sql.replace "jsonb_array_elements(m.lane_policies)"
      s!"jsonb_array_elements(m.lane_policies || {extra})") true
    let .error err ← (lookup withExtra curPolA newRuleA newLimits preItem).toBaseIO
      | throw (IO.userError "accepted ambiguous history")
    check (err.toString.contains "ambiguous group migration") s!"unexpected history error: {err}"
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
  let #[histPol] ← GroupExpansion.historicalChain eCfgA.ledger (mTx · true) curPolA
    | throw (IO.userError "historicalChain missed recorded pre-expansion policy")
  check (histPol.oldPolicy == Sql.encodeBlob oldPolA && histPol.newPolicy == curPolA)
    "historicalChain returned mismatched policy entry"
  let obs ← NamedRealizationConsumer.Postgres.ManagedObservation.observe
    (mTx · true) dCfgNew wireHistory scope effRule preItem preKey (some newClaimants)
  check (obs.winner.isNone) "unexpected winner on unscheduled pre-expansion child"
  -- Post-expansion Reconcile.visitGroup with mkRender MUST return true for the
  -- pre-expansion delivered trigger without throwing "changed grouped selection",
  -- and without contacting the evaluator producer.
  let evalIdA ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse oldRuleA.authority)
  let noProducer : Hydra.Controller.RemoteEvaluationWork.Protected Unit evalIdA := {
    claimant := evalPlacement.claimant
    start := fun _ _ _ => throw (IO.userError "unexpected producer start during historical revisit")
    reader := Hydra.Evaluator.JournalAuthority.Reader.mk ⟨fun _ _ _ =>
      throw (IO.userError "unexpected producer read during historical revisit")⟩
    prelaunch := fun _ => throw (IO.userError "unexpected producer prelaunch during historical revisit") }
  -- Release the seeded evaluation hold and provision held_cursor so
  -- Reconcile.visitGroup's post-alreadyDelivered `held` pass completes cleanly
  -- without attempting producer RPCs on the already-delivered trigger.
  discard <| eStoreA.authority.release evalCallA.key 0
  HeldRound.Postgres.Cursor.provision eTxA eCfgA.config.pin eCfgA.config.pool eCfgA.config.limits
    #[NamedEvaluationConsumer.Postgres.role #[Hydra.Controller.RemoteEvaluationWork.Endpoint.bound noProducer]]
  let revisited ← Reconcile.visitGroup newLinkA (NamedPlacement.encodeOffer newLimits)
    scopeA evalTokA evalPlacement noProducer
    (fun _ _ _ => .error "unexpected execution decode during historical revisit")
    (fun _ => pure false)
    (some NamedPlacement.encodeOffer)
  check revisited "expected Reconcile.visitGroup to return true for pre-expansion delivered trigger"
  -- Negative control: a mismatched SelectedIntent MUST still fail with "changed grouped selection".
  let preGrant : NamedEvaluationMaterialization.Checkpoint.Grant := ⟨evalCallA, 0, evalIdA.val⟩
  let preParsedReport ← IO.ofExcept (Hydra.Evaluator.IetsJournal.decodeReport rawReportBytes)
  let prePage : NamedEvaluationMaterialization.Checkpoint.Page :=
    ⟨evalDesc.attempt, evalDesc.source, 0, #[⟨0, preParsedReport⟩], none⟩
  let badEv := ((evJson.setObjVal! "firstEvaluation" (toJson (evalCallA.request.claimant, evalBound, "{}"))).setObjVal! "managedEvaluation" parentJson).compress.toUTF8
  let badItem := {preItem with evidence := badEv}
  let badRes ← (GroupExpansion.verifyItemClassification eCfgA.ledger (mTx · true)
    (ScheduledObservation.groupPolicyBytes newLinkA) newRuleA newLimits NamedPlacement.encodeOffer
    preGrant prePage badItem (changedMsg := "changed grouped selection")).toBaseIO
  match badRes with
  | .error err =>
    check (err.toString.contains "changed grouped selection")
      s!"expected 'changed grouped selection' on mismatched item, got: {err}"
  | .ok _ =>
    throw (IO.userError "mismatched SelectedIntent unexpectedly passed verifyItemClassification")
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
  -- H9 / Section 3.5: adding a new resource dimension MUST fail with the exact
  -- refusal message by default (`allowNewResourceNames = false`).
  let dimLimits : Array ResourceReservation.Limit := #[⟨"alpha", 4⟩, ⟨"cpu", 8⟩]
  match GroupExpansion.validateLimitsExpansionWith newLimits dimLimits false with
  | .error msg =>
    check (msg == "expanded realizationResourceLimits must preserve the exact resource names in canonical order")
      s!"unexpected default refusal message: {msg}"
  | .ok _ =>
    throw (IO.userError "default validateLimitsExpansionWith unexpectedly allowed a new resource name")
  -- Opt-in `allowNewResourceNames = true` allows inserting `"alpha"` before `"cpu"`
  -- and reindexes pure charge vectors with `none` for the new dimension.
  let .ok (oldDim, newDim) := GroupExpansion.validateLimitsExpansionWith newLimits dimLimits true
    | throw (IO.userError "opt-in validateLimitsExpansionWith rejected valid new resource dimension")
  let reindexed := GroupExpansion.reindexChargeVector
    (oldDim.map (·.name)) (newDim.map (·.name)) #[some 3]
  check (reindexed == #[none, some 3])
    s!"unexpected reindexed charge vector: {repr reindexed}"
  -- Verify live slot_grants reindexing (both held and unheld rows) via expandGroup
  -- with allowNewResourceNames = true.
  let some thirdLanes := (updatedSame1.getObjValAs? (Array Json) "lanes").toOption
    | throw (IO.userError "missing lanes in updatedSame1 receipt")
  let #[recA2, recB2] := thirdLanes | throw (IO.userError "expected 2 updated lane receipts")
  let expandDimCfg : GroupExpansion.Config := {
    realizationResourceLimits := dimLimits
    lanes := #[⟨recA2, thirdRuleA⟩, ⟨recB2, thirdRuleB⟩]
    allowNewResourceNames := true }
  -- Seed one held and one unheld slot_grants row on managed before dimension expansion.
  let mPoolOld ← WarmPool.Postgres.Managed.reopen mTx
    { fleet with limits := newLimits, claimants := thirdClaimants } 19
  let dDesc1 ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"d1", #[⟨"cpu", 1⟩]⟩)
  let dDesc2 ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"d2", #[⟨"cpu", 2⟩]⟩)
  mPoolOld.store.reserve ⟨90001, 0⟩
  mPoolOld.store.reserve ⟨90002, 0⟩
  let .grant (.recorded (.granted 0)) ← mPoolOld.store.grant ⟨90001, 0⟩ 501 ⟨19, none, dDesc1⟩
    | throw (IO.userError "failed to seed held grant before dimension expansion")
  let .grant (.recorded (.granted 0)) ← mPoolOld.store.grant ⟨90002, 0⟩ 502 ⟨19, none, dDesc2⟩
    | throw (IO.userError "failed to seed unheld grant before dimension expansion")
  check ((← mPoolOld.journal.retire ⟨⟨90002, 0⟩, ⟨502, 19, 0, dDesc2⟩⟩) == .unused)
    "failed to retire unused grant before dimension expansion"
  check (← mPoolOld.store.release ⟨90002, 0⟩ 0)
    "failed to release retired unused grant before dimension expansion"
  discard <| GroupExpansion.expandGroup psql expandDimCfg validate
  let reindexedRows ← mTx "SELECT string_agg(concat(request_id::text, ':', CASE WHEN held THEN 'held' ELSE 'unheld' END, ':', array_length(charges, 1)::text, ':', coalesce(charges[1]::text, 'null'), ':', coalesce(charges[2]::text, 'null')), ',' ORDER BY request_id) FROM hydra_resource_reserved.slot_grants WHERE request_id IN (90001, 90002)" true
  check (reindexedRows == "90001:held:2:null:1,90002:unheld:2:null:2")
    s!"unexpected reindexed slot_grants rows: {reindexedRows}"
  -- Verify Managed.reopen capacity and winnerWhileHeld match post-H9 reindexed NULL dimensions.
  let mPoolNew ← WarmPool.Postgres.Managed.reopen mTx
    { fleet with limits := dimLimits, claimants := thirdClaimants } 19
  let capNew ← mPoolNew.capacity
  check (capNew.size == 2) s!"expected 2 capacity dimensions after expansion, got {capNew.size}"
  let heldWinner ← ResourceReservedPostgres.winnerWhileHeld mTx newDim ⟨⟨90001, 0⟩, ⟨501, 19, 0, dDesc1⟩⟩
  check heldWinner.isSome
    "winnerWhileHeld failed to match post-H9 held grant with NULL resource dimension"
  -- H2 regression: ManagedObservation.parseReply distinguishes empty replies,
  -- valid fresh unenrolled child diagnostics, and partial/corrupt enrollments.
  let obsW := ResourceReservedPostgres.HeldPage.window dPin fleet.pool dimLimits 1 1 .managedWarm
  let obsInputs : Fin thirdRuleA.placements.size → PlacementSet.Discovery.Input := fun _ =>
    ⟨preItem, "w19", "b19", { key := ⟨1, 0⟩, operation := 1, request := ⟨19, none, ""⟩ }⟩
  let emptyErr ← (NamedRealizationConsumer.Postgres.ManagedObservation.parseReply (r := thirdRuleA) obsW obsInputs "").toBaseIO
  match emptyErr with
  | .error e =>
    check (!e.toString.contains "unexpected end of input" && e.toString.contains "invariant failure")
      s!"unexpected empty reply error: {e}"
  | .ok _ => throw (IO.userError "parseReply accepted empty reply")
  let partialDiag := "{\"diagnostic\":true,\"poolMatched\":true,\"cursorBound\":true,\"originMatched\":true,\"allocatorMatched\":true,\"childCount\":1,\"parentCount\":1,\"enrollmentCount\":1,\"enrollmentMismatch\":true,\"grantCount\":0,\"slotGrantCount\":0,\"grantMismatch\":false}"
  let partialErr ← (NamedRealizationConsumer.Postgres.ManagedObservation.parseReply (r := thirdRuleA) obsW obsInputs partialDiag).toBaseIO
  match partialErr with
  | .error e =>
    check (e.toString.contains "invariant failure" && e.toString.contains "enrollmentMismatch=true")
      s!"unexpected partial diagnostic error: {e}"
  | .ok _ => throw (IO.userError "parseReply accepted partial enrollment diagnostic")
  IO.println "H9 shared 2-lane group expanded 4->8 and same-binding 8->9 idempotently, reopened v2 trigger cursors, fenced old config, and resolved pre-expansion child via ledger DB"
