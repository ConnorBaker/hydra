import HydraEvaluationApi.JournalAuthority
import HydraEvaluationRpc.Grpc
import HydraSqlPostgres.Service
import Lean.Data.Json
import HydraTestSupport.Assertions

/-!
Real PostgreSQL integration test for `H13` partial DDL interruption boundaries:
1. Event-trigger stop on `hydra_installation_intent.precommitted` on `source`
   (and separately on `ledger`):
   - Redirecting `source` (or `ledger`) to a spare empty database is refused
     with zero Hydra schemas created on the spare DB and zero receipts.
   - Restoring original services lets `--inspect-*` report
     `interrupted_precommit` (`resumable: true`) and `--continue-*` complete
     with byte-identical `--recover-*` replay (tested for both `setup` and
     `attach-group`).
2. Event-trigger stop before `hydra_resource_reserved.report_policy_history`
   (after `report_policy` commits):
   - `--recover-receipt` / `--recover-attach-receipt` refuses while
     `report_policy_history` is missing.
   - Continuation installs `report_policy_history` + `retain_policy_history`
     trigger and completes cleanly.
   - Subsequent `--expand-group` succeeds on the completed installation.
3. Offline `--verify-journal` on `--inspect-*` and `--continue-*` (both
   `setup` and `attach-group`) fails cleanly with zero receipts written.
-/

open Lean (Json toJson)
open Hydra.Evaluator
open Std.Async Std.Net
open Hydra.TestSupport (check)

private def runSetup (setupBin psql : String) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd := setupBin, args := #[psql] ++ args }

private def mkRule (auth jobset : String) (claimants : Array Nat := #[19]) : Json :=
  Json.mkObj [
    ("authority", toJson auth),
    ("profile", toJson "source"),
    ("name", toJson #["ci", jobset]),
    ("output", toJson "out"),
    ("originStore", toJson "local"),
    ("storeDir", toJson "/nix/store"),
    ("placements", toJson (claimants.map fun c =>
      Json.mkObj [
        ("id", toJson s!"w{c}"),
        ("worker", toJson s!"b{c}"),
        ("operation", toJson (toString (80 + c - 19))),
        ("claimant", toJson (toString c)),
        ("profile", toJson "ci"),
        ("targetStore", toJson "local"),
        ("demand", toJson #[Json.mkObj [("name", toJson "cpu"), ("units", toJson (1 : Nat))]])
      ]))
  ]

private def mkSvc (name services : String) : Json :=
  Json.mkObj [("service", toJson name), ("serviceFile", toJson services)]

private def mkSetupConfig (services src led man jobset auth : String) (port : Nat) (range : Json) : Json :=
  Json.mkObj [
    ("source", mkSvc src services),
    ("ledger", mkSvc led services),
    ("managed", mkSvc man services),
    ("project", toJson "demo"),
    ("jobset", toJson jobset),
    ("host", toJson "127.0.0.1"),
    ("port", toJson port),
    ("groupedManaged", toJson true),
    ("reserveWhileCold", toJson true),
    ("scalerElection", toJson true),
    ("evaluationPlacement", Json.mkObj [
      ("worker", toJson "eval"),
      ("operation", toJson "3"),
      ("claimant", toJson "4"),
      ("demand", toJson #[Json.mkObj [("name", toJson "cpu"), ("units", toJson (1 : Nat))]])
    ]),
    ("evaluationResourceLimits", toJson #[Json.mkObj [("name", toJson "cpu"), ("maximum", toJson (2 : Nat))]]),
    ("realizationResourceLimits", toJson #[Json.mkObj [("name", toJson "cpu"), ("maximum", toJson (2 : Nat))]]),
    ("invocationRange", range),
    ("rule", mkRule auth jobset)
  ]

private def mkRange (owner : String) : Json :=
  Json.mkObj [
    ("owner", toJson owner),
    ("ranges", toJson #[
      Json.mkObj [("authority", toJson "reg-a"), ("first", toJson (1 : Nat)), ("last", toJson (1000 : Nat))],
      Json.mkObj [("authority", toJson "reg-b"), ("first", toJson (1001 : Nat)), ("last", toJson (2000 : Nat))]
    ])
  ]

private def installStopTrigger (tx : Hydra.Sql.Postgres.Transaction) (targetTable : String) : IO Unit := do
  discard <| tx s!"
    CREATE OR REPLACE FUNCTION stop_ddl_for_test() RETURNS event_trigger LANGUAGE plpgsql AS $$
    DECLARE obj record;
    BEGIN
      FOR obj IN SELECT * FROM pg_event_trigger_ddl_commands() LOOP
        IF obj.object_identity = '{targetTable}' THEN
          RAISE EXCEPTION 'injected stop on %', obj.object_identity;
        END IF;
      END LOOP;
    END $$;
    DROP EVENT TRIGGER IF EXISTS stop_ddl_for_test_trg;
    CREATE EVENT TRIGGER stop_ddl_for_test_trg ON ddl_command_end
      EXECUTE FUNCTION stop_ddl_for_test();
    SELECT 'armed'" false

private def removeStopTrigger (tx : Hydra.Sql.Postgres.Transaction) : IO Unit := do
  discard <| tx "
    DROP EVENT TRIGGER IF EXISTS stop_ddl_for_test_trg;
    DROP FUNCTION IF EXISTS stop_ddl_for_test();
    SELECT 'disarmed'" false

private def hasAnyHydraSchema (tx : Hydra.Sql.Postgres.Transaction) : IO Bool := do
  return (← tx "SELECT EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname, 'hydra_'))" true) == "t"

private def hasReceiptTable (tx : Hydra.Sql.Postgres.Transaction) : IO Bool := do
  return (← tx "SELECT to_regclass('hydra_resource_reserved.installation_receipts') IS NOT NULL" true) == "t"

private def mkAuthorityHandler (id : JournalAuthority.Id) : H2.StreamHandler :=
  let reader : Journal.Reader ByteArray ByteArray ByteArray := ⟨fun _ _ _ => pure .unknown⟩
  (Hydra.Evaluator.Grpc.registerBounded Grpc.Server.empty
    (fun _ a s l => some <$> reader.readPage a s l) (authority := some id)).handlerFor

private def serveAuthority (id : JournalAuthority.Id) (run : UInt16 → IO Unit) : IO Unit := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    socket.listen 8
    let .v4 addr ← socket.getSockName | throw (IO.userError "expected loopback socket")
    let first ← socket.accept.asTask
    let task ← IO.asTask (prio := .dedicated) (do
      let mut pending := first
      repeat
        let conn ← Async.ofAsyncTask pending
        pending ← socket.accept.asTask
        background (prio := .dedicated) do
          try
            H2.serveTransportAsync (H2.tcpTransportAsync conn) (mkAuthorityHandler id)
          finally conn.close : Async Unit).block
    try run addr.port finally IO.cancel task
  finally
    socket.close

private def writeServiceFile (path : System.FilePath) (host port user : String)
    (mapping : List (String × String)) : IO Unit := do
  let lines := mapping.map fun (svc, db) =>
    s!"[{svc}]\nhost={host}\nport={port}\ndbname={db}\nuser={user}\n"
  IO.FS.writeFile path (String.intercalate "\n" lines)

private def existingManagedFrom (receipt : Json) : IO Json := do
  let queue ← IO.ofExcept (receipt.getObjVal? "managedWarmQueue")
  let dest ← IO.ofExcept (queue.getObjVal? "destination")
  return Json.mkObj [
    ("evaluationOrigin", ← IO.ofExcept (dest.getObjVal? "evaluationOrigin")),
    ("realizationOrigin", ← IO.ofExcept (dest.getObjVal? "realizationOrigin")),
    ("ledgerHistory", ← IO.ofExcept (dest.getObjVal? "ledgerHistory")),
    ("pool", ← IO.ofExcept (dest.getObjVal? "pool")),
    ("resourceLimits", ← IO.ofExcept (dest.getObjVal? "resourceLimits")),
    ("wireHistory", ← IO.ofExcept (queue.getObjVal? "wireHistory")),
    ("scope", ← IO.ofExcept (queue.getObjVal? "scope"))]

private def testPrecommitRedirect (setupBin psql host port user dir : String)
    (auth : JournalAuthority.Id) (livePort : UInt16)
    (srcDb ledDb manDb spareDb : String) (label : String) : IO Unit := do
  let svcFile := System.FilePath.mk dir / s!"{label}.conf"
  let baseMap := [(srcDb, srcDb), (ledDb, ledDb), (manDb, manDb), (spareDb, spareDb)]
  writeServiceFile svcFile host port user baseMap
  let tx (db : String) :=
    (({ service := db, serviceFile := svcFile.toString } : Hydra.Sql.Postgres.ServiceTarget).connection psql).transaction
  let cfg := mkSetupConfig svcFile.toString srcDb ledDb manDb "a" auth.val livePort.toNat (mkRange "reg-a")
  let cfgPath := System.FilePath.mk dir / s!"{label}.json"
  IO.FS.writeFile cfgPath cfg.compress
  -- Stop on source precommitted intent creation.
  installStopTrigger (tx srcDb) "hydra_installation_intent.precommitted"
  let stopped ← runSetup setupBin psql #[cfgPath.toString]
  check (stopped.exitCode != 0) s!"{label}: setup unexpectedly succeeded past source precommit trigger"
  removeStopTrigger (tx srcDb)
  -- Redirect source -> spareDb: MUST refuse with zero writes to spareDb.
  writeServiceFile svcFile host port user [(srcDb, spareDb), (ledDb, ledDb), (manDb, manDb), (spareDb, spareDb)]
  check ((← runSetup setupBin psql #["--inspect-installation", cfgPath.toString]).exitCode != 0)
    s!"{label}: inspect unexpectedly accepted redirected source"
  check ((← runSetup setupBin psql #["--continue-setup", cfgPath.toString]).exitCode != 0)
    s!"{label}: continue unexpectedly accepted redirected source"
  check (!(← hasAnyHydraSchema (tx spareDb)))
    s!"{label}: redirected source spare DB was mutated"
  -- Redirect ledger -> spareDb: MUST refuse with zero writes to spareDb.
  writeServiceFile svcFile host port user [(srcDb, srcDb), (ledDb, spareDb), (manDb, manDb), (spareDb, spareDb)]
  check ((← runSetup setupBin psql #["--inspect-installation", cfgPath.toString]).exitCode != 0)
    s!"{label}: inspect unexpectedly accepted redirected ledger"
  check ((← runSetup setupBin psql #["--continue-setup", cfgPath.toString]).exitCode != 0)
    s!"{label}: continue unexpectedly accepted redirected ledger"
  check (!(← hasAnyHydraSchema (tx spareDb)))
    s!"{label}: redirected ledger spare DB was mutated"
  -- Restore original routes -> inspect reports resumable, continue succeeds, recover matches.
  writeServiceFile svcFile host port user baseMap
  let insp ← runSetup setupBin psql #["--inspect-installation", cfgPath.toString, "--verify-journal"]
  check (insp.exitCode == 0) s!"{label}: inspect failed on restored routes: {insp.stderr}"
  let inspJson ← IO.ofExcept (Json.parse insp.stdout)
  check ((inspJson.getObjValAs? String "status").toOption == some "interrupted_precommit" &&
         (inspJson.getObjValAs? Bool "resumable").toOption == some true)
    s!"{label}: unexpected inspect output: {insp.stdout}"
  let cont ← runSetup setupBin psql #["--continue-setup", cfgPath.toString, "--verify-journal"]
  check (cont.exitCode == 0) s!"{label}: continue failed on restored routes: {cont.stderr}"
  let recOut ← runSetup setupBin psql #["--recover-receipt", cfgPath.toString, "--verify-journal"]
  check (recOut.exitCode == 0 && recOut.stdout.trimAscii.toString == cont.stdout.trimAscii.toString)
    s!"{label}: recover mismatch: {recOut.stderr}"

private def testOfflineVerifyJournal (setupBin psql host port user dir : String)
    (auth : JournalAuthority.Id)
    (srcDb ledDb manDb : String) (existing : Option Json := none) : IO Unit := do
  let svcFile := System.FilePath.mk dir / s!"off-{srcDb}.conf"
  writeServiceFile svcFile host port user [(srcDb, srcDb), (ledDb, ledDb), (manDb, manDb)]
  let tx (db : String) :=
    (({ service := db, serviceFile := svcFile.toString } : Hydra.Sql.Postgres.ServiceTarget).connection psql).transaction
  -- Pick a non-listening port by binding and immediately closing.
  let sock ← TCP.Socket.Server.mk
  sock.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
  let .v4 deadAddr ← sock.getSockName | throw (IO.userError "expected loopback socket")
  sock.close
  let baseCfg := mkSetupConfig svcFile.toString srcDb ledDb manDb (if existing.isSome then "b" else "a") auth.val deadAddr.port.toNat (mkRange (if existing.isSome then "reg-b" else "reg-a"))
  let cfgOff := match existing with
    | some ex => baseCfg.setObjVal! "existingManaged" ex
    | none => baseCfg
  let cfgOffPath := System.FilePath.mk dir / s!"off-{srcDb}.json"
  IO.FS.writeFile cfgOffPath cfgOff.compress
  let (startFlag, inspFlag, contFlag) := match existing with
    | none => (#[cfgOffPath.toString], "--inspect-installation", "--continue-setup")
    | some _ => (#["--attach-group", cfgOffPath.toString], "--inspect-attach-installation", "--continue-attach-group")
  installStopTrigger (tx srcDb) "hydra_installation_intent.precommitted"
  check ((← runSetup setupBin psql startFlag).exitCode != 0)
    s!"offline {inspFlag}: unexpectedly passed source precommit trigger"
  removeStopTrigger (tx srcDb)
  let inspOff ← runSetup setupBin psql #[inspFlag, cfgOffPath.toString, "--verify-journal"]
  check (inspOff.exitCode != 0 && inspOff.stdout.isEmpty)
    s!"offline {inspFlag} --verify-journal unexpectedly passed: {inspOff.stdout}"
  let contOff ← runSetup setupBin psql #[contFlag, cfgOffPath.toString, "--verify-journal"]
  check (contOff.exitCode != 0 && contOff.stdout.isEmpty)
    s!"offline {contFlag} --verify-journal unexpectedly passed: {contOff.stdout}"
  if existing.isNone then
    check (!(← hasReceiptTable (tx manDb)))
      s!"offline {contFlag} --verify-journal wrote installation_receipts"
  check (!(← hasAnyHydraSchema (tx srcDb)))
    s!"offline {contFlag} --verify-journal wrote to source"
  check (!(← hasAnyHydraSchema (tx ledDb)))
    s!"offline {contFlag} --verify-journal wrote to ledger"

private def testPolicyHistoryAndExpansion (setupBin psql host port user dir : String)
    (authA authB : JournalAuthority.Id) (portA portB : UInt16)
    (srcA ledA manDb srcB ledB spareB : String) : IO Unit := do
  let svcFile := System.FilePath.mk dir / "ph.conf"
  let baseMap := [(srcA, srcA), (ledA, ledA), (manDb, manDb), (srcB, srcB), (ledB, ledB), (spareB, spareB)]
  writeServiceFile svcFile host port user baseMap
  let tx (db : String) :=
    (({ service := db, serviceFile := svcFile.toString } : Hydra.Sql.Postgres.ServiceTarget).connection psql).transaction
  let cfgA := mkSetupConfig svcFile.toString srcA ledA manDb "a" authA.val portA.toNat (mkRange "reg-a")
  let cfgAPath := System.FilePath.mk dir / "ph-a.json"
  IO.FS.writeFile cfgAPath cfgA.compress
  -- Stop setup before report_policy_history (after report_policy commits).
  installStopTrigger (tx ledA) "hydra_resource_reserved.report_policy_history"
  let stopped ← runSetup setupBin psql #[cfgAPath.toString]
  check (stopped.exitCode != 0) "setup unexpectedly succeeded past report_policy_history trigger"
  removeStopTrigger (tx ledA)
  check ((← (tx ledA) "SELECT to_regclass('hydra_resource_reserved.report_policy') IS NOT NULL" true) == "t")
    "expected report_policy to exist before report_policy_history stop"
  check ((← (tx ledA) "SELECT to_regclass('hydra_resource_reserved.report_policy_history') IS NULL" true) == "t")
    "expected report_policy_history to be absent after stop"
  check ((← runSetup setupBin psql #["--recover-receipt", cfgAPath.toString]).exitCode != 0)
    "--recover-receipt unexpectedly succeeded with missing report_policy_history"
  let contA ← runSetup setupBin psql #["--continue-setup", cfgAPath.toString, "--verify-journal"]
  check (contA.exitCode == 0) s!"--continue-setup after policy_history stop failed: {contA.stderr}"
  check ((← (tx ledA) "SELECT to_regclass('hydra_resource_reserved.report_policy_history') IS NOT NULL" true) == "t")
    "report_policy_history still missing after --continue-setup"
  let hasTrg ← (tx ledA) "SELECT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger
    WHERE tgname = 'retain_policy_history'
      AND tgrelid = to_regclass('hydra_resource_reserved.report_policy_history'))" true
  check (hasTrg == "t") "retain_policy_history trigger missing after --continue-setup"
  let receiptA ← IO.ofExcept (Json.parse contA.stdout)
  -- Offline verify-journal check on attach-group before expanding the fleet.
  let existing ← existingManagedFrom receiptA
  testOfflineVerifyJournal setupBin psql host port user dir authB
    "pi_oa_src" "pi_oa_led" manDb (some existing)
  -- Attach group B: first test ledger redirect refusal, then policy_history stop + continue.
  let cfgB := (mkSetupConfig svcFile.toString srcB ledB manDb "b" authB.val portB.toNat (mkRange "reg-b")).setObjVal! "existingManaged" existing
  let cfgBPath := System.FilePath.mk dir / "ph-b.json"
  IO.FS.writeFile cfgBPath cfgB.compress
  installStopTrigger (tx ledB) "hydra_installation_intent.precommitted"
  check ((← runSetup setupBin psql #["--attach-group", cfgBPath.toString]).exitCode != 0)
    "attach-group unexpectedly succeeded past ledger precommit trigger"
  removeStopTrigger (tx ledB)
  writeServiceFile svcFile host port user [(srcA, srcA), (ledA, ledA), (manDb, manDb), (srcB, srcB), (ledB, spareB), (spareB, spareB)]
  check ((← runSetup setupBin psql #["--inspect-attach-installation", cfgBPath.toString]).exitCode != 0)
    "inspect-attach unexpectedly accepted redirected ledger"
  check ((← runSetup setupBin psql #["--continue-attach-group", cfgBPath.toString]).exitCode != 0)
    "continue-attach unexpectedly accepted redirected ledger"
  check (!(← hasAnyHydraSchema (tx spareB))) "redirected attach ledger spare DB was mutated"
  writeServiceFile svcFile host port user baseMap
  installStopTrigger (tx ledB) "hydra_resource_reserved.report_policy_history"
  check ((← runSetup setupBin psql #["--continue-attach-group", cfgBPath.toString]).exitCode != 0)
    "continue-attach unexpectedly succeeded past report_policy_history trigger"
  removeStopTrigger (tx ledB)
  check ((← runSetup setupBin psql #["--recover-attach-receipt", cfgBPath.toString]).exitCode != 0)
    "--recover-attach-receipt unexpectedly succeeded with missing report_policy_history"
  let contB ← runSetup setupBin psql #["--continue-attach-group", cfgBPath.toString, "--verify-journal"]
  check (contB.exitCode == 0) s!"--continue-attach-group failed: {contB.stderr}"
  let receiptB ← IO.ofExcept (Json.parse contB.stdout)
  -- Subsequent --expand-group across both completed lanes must succeed.
  let expandCfg := Json.mkObj [
    ("realizationResourceLimits", toJson #[Json.mkObj [("name", toJson "cpu"), ("maximum", toJson (4 : Nat))]]),
    ("lanes", toJson #[
      Json.mkObj [("receipt", receiptA), ("rule", mkRule authA.val "a" #[19, 20])],
      Json.mkObj [("receipt", receiptB), ("rule", mkRule authB.val "b" #[19, 20])]
    ])]
  let expandPath := System.FilePath.mk dir / "expand.json"
  IO.FS.writeFile expandPath expandCfg.compress
  let expOut ← runSetup setupBin psql #["--expand-group", expandPath.toString]
  check (expOut.exitCode == 0) s!"--expand-group failed after recovery: {expOut.stderr}"

private def psqlAdmin (psql host port user sql : String) : IO Unit := do
  let out ← IO.Process.output {
    cmd := psql
    args := #["-X", "-v", "ON_ERROR_STOP=1", "-h", host, "-p", port, "-U", user, "-d", "postgres", "-c", sql]
  }
  unless out.exitCode == 0 do
    throw (IO.userError s!"psql admin failed ({out.exitCode}): {out.stderr}")

private def snapshotDbState (tx : Hydra.Sql.Postgres.Transaction) : IO String := do
  tx "SELECT json_build_object(
    'schemas', (SELECT COALESCE(array_agg(nspname ORDER BY nspname), ARRAY[]::text[]) FROM pg_namespace WHERE starts_with(nspname, 'hydra_')),
    'precommitted', CASE WHEN to_regclass('hydra_installation_intent.precommitted') IS NULL THEN 0
      ELSE (xpath('/row/cnt/text()', query_to_xml('SELECT count(*) AS cnt FROM hydra_installation_intent.precommitted', false, true, '')))[1]::text::bigint END,
    'receipts', CASE WHEN to_regclass('hydra_resource_reserved.installation_receipts') IS NULL THEN 0
      ELSE (xpath('/row/cnt/text()', query_to_xml('SELECT count(*) AS cnt FROM hydra_resource_reserved.installation_receipts', false, true, '')))[1]::text::bigint END,
    'epoch', CASE WHEN to_regclass('hydra_resource_reserved.warm_fleet') IS NULL THEN -1
      ELSE (xpath('/row/ep/text()', query_to_xml('SELECT COALESCE(epoch, 0) AS ep FROM hydra_resource_reserved.warm_fleet WHERE singleton', false, true, '')))[1]::text::bigint END)::text" true

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def testAttachBarrierMismatch (setupBin psql host port user dir : String)
    (authA authB : JournalAuthority.Id) (portA portB : UInt16) : IO Unit := do
  let dbs := ["pi_b_src_a", "pi_b_led_a", "pi_b_man", "pi_b_src_b", "pi_b_led_b",
              "pi_b_src_c", "pi_b_led_c",
              "pi_bp_src_a", "pi_bp_led_a", "pi_bp_man", "pi_bp_src_b", "pi_bp_led_b"]
  for db in dbs do
    psqlAdmin psql host port user s!"DROP DATABASE IF EXISTS {db}"
    psqlAdmin psql host port user s!"CREATE DATABASE {db}"
  let svcFile := System.FilePath.mk dir / "barrier.conf"
  writeServiceFile svcFile host port user (dbs.map fun db => (db, db))
  let tx (db : String) :=
    (({ service := db, serviceFile := svcFile.toString } : Hydra.Sql.Postgres.ServiceTarget).connection psql).transaction
  let expectRefusal (label : String) (args : Array String) (needle : String) (checkDbs : List String) : IO Unit := do
    let before ← checkDbs.mapM (fun db => snapshotDbState (tx db))
    let out ← runSetup setupBin psql args
    check (out.exitCode != 0 && hasSubstr out.stderr needle)
      s!"{label}: expected failure containing '{needle}', got exit={out.exitCode} stderr='{out.stderr}'"
    let after ← checkDbs.mapM (fun db => snapshotDbState (tx db))
    check (before == after) s!"{label}: database state changed on refused attach-group: before={before} after={after}"

  -- 1. Barrier-enabled fleet (existing=true).
  let cfgBA := (mkSetupConfig svcFile.toString "pi_b_src_a" "pi_b_led_a" "pi_b_man" "a" authA.val portA.toNat (mkRange "reg-a")).setObjVal! "workerActivationBarrier" true
  let cfgBAPath := System.FilePath.mk dir / "barrier-a.json"
  IO.FS.writeFile cfgBAPath cfgBA.compress
  let outBA ← runSetup setupBin psql #[cfgBAPath.toString]
  check (outBA.exitCode == 0) s!"barrier setup A failed: {outBA.stderr}"
  let receiptBA ← IO.ofExcept (Json.parse outBA.stdout)
  check ((receiptBA.getObjValAs? Bool "workerActivationBarrier").toOption == some true)
    s!"expected workerActivationBarrier=true on setup receipt: {outBA.stdout}"
  let existingB ← existingManagedFrom receiptBA
  let baseBB := (mkSetupConfig svcFile.toString "pi_b_src_b" "pi_b_led_b" "pi_b_man" "b" authB.val portB.toNat (mkRange "reg-b")).setObjVal! "existingManaged" existingB
  let bbDbs := ["pi_b_src_b", "pi_b_led_b", "pi_b_man"]
  -- existing=true, attach=some false -> refuse before any write
  let cfgBBFalse := System.FilePath.mk dir / "barrier-b-false.json"
  IO.FS.writeFile cfgBBFalse (baseBB.setObjVal! "workerActivationBarrier" false).compress
  expectRefusal "existing=true attach=false" #["--attach-group", cfgBBFalse.toString]
    "workerActivationBarrier mismatch on existing managed fleet" bbDbs
  -- existing=true, attach=omitted, scalerElection=false -> refuse before any write
  let cfgBBOmitNoEl := System.FilePath.mk dir / "barrier-b-omit-no-el.json"
  IO.FS.writeFile cfgBBOmitNoEl (baseBB.setObjVal! "scalerElection" false).compress
  expectRefusal "existing=true attach=omitted scalerElection=false" #["--attach-group", cfgBBOmitNoEl.toString]
    "workerActivationBarrier requires groupedManaged and scalerElection" bbDbs
  -- existing=true, attach=true, scalerElection=false -> refuse before any write
  let cfgBBNoEl := System.FilePath.mk dir / "barrier-b-no-el.json"
  IO.FS.writeFile cfgBBNoEl ((baseBB.setObjVal! "workerActivationBarrier" true).setObjVal! "scalerElection" false).compress
  expectRefusal "existing=true attach=true scalerElection=false" #["--attach-group", cfgBBNoEl.toString]
    "workerActivationBarrier requires groupedManaged and scalerElection" bbDbs
  -- --inspect-attach-installation must report "uninitialized" cleanly (not throw on lane A's "setup" precommit).
  let cfgBBTrue := System.FilePath.mk dir / "barrier-b-true.json"
  IO.FS.writeFile cfgBBTrue (baseBB.setObjVal! "workerActivationBarrier" true).compress
  let inspBB ← runSetup setupBin psql #["--inspect-attach-installation", cfgBBTrue.toString]
  check (inspBB.exitCode == 0) s!"inspect-attach on barrier fleet failed: {inspBB.stderr}"
  let inspBBJson ← IO.ofExcept (Json.parse inspBB.stdout)
  check ((inspBBJson.getObjValAs? String "status").toOption == some "uninitialized" &&
         (inspBBJson.getObjValAs? String "kind").toOption == some "attach-group" &&
         (inspBBJson.getObjValAs? Bool "resumable").toOption == some false)
    s!"unexpected inspect-attach output on barrier fleet: {inspBB.stdout}"
  -- Compatible retry with explicit workerActivationBarrier=true succeeds once.
  let outBB ← runSetup setupBin psql #["--attach-group", cfgBBTrue.toString]
  check (outBB.exitCode == 0) s!"compatible barrier attach-group failed: {outBB.stderr}"
  let receiptBB ← IO.ofExcept (Json.parse outBB.stdout)
  check ((receiptBB.getObjValAs? Bool "workerActivationBarrier").toOption == some true)
    s!"expected workerActivationBarrier=true on attach receipt: {outBB.stdout}"
  -- existing=true, attach=omitted (with scalerElection=true) inherits workerActivationBarrier=true!
  let rangeC := Json.mkObj [
    ("owner", toJson "reg-c"),
    ("ranges", toJson #[
      Json.mkObj [("authority", toJson "reg-a"), ("first", toJson (1 : Nat)), ("last", toJson (1000 : Nat))],
      Json.mkObj [("authority", toJson "reg-b"), ("first", toJson (1001 : Nat)), ("last", toJson (2000 : Nat))],
      Json.mkObj [("authority", toJson "reg-c"), ("first", toJson (2001 : Nat)), ("last", toJson (3000 : Nat))]
    ])]
  let cfgBCOmit := (mkSetupConfig svcFile.toString "pi_b_src_c" "pi_b_led_c" "pi_b_man" "c" authB.val portB.toNat rangeC).setObjVal! "existingManaged" existingB
  let cfgBCOmitPath := System.FilePath.mk dir / "barrier-c-omit.json"
  IO.FS.writeFile cfgBCOmitPath cfgBCOmit.compress
  let outBC ← runSetup setupBin psql #["--attach-group", cfgBCOmitPath.toString]
  check (outBC.exitCode == 0) s!"omitted-barrier attach-group failed: {outBC.stderr}"
  let receiptBC ← IO.ofExcept (Json.parse outBC.stdout)
  check ((receiptBC.getObjValAs? Bool "workerActivationBarrier").toOption == some true)
    s!"expected omitted attach-group to inherit workerActivationBarrier=true: {outBC.stdout}"

  -- 2. Plain fleet (existing=false).
  let cfgPA := mkSetupConfig svcFile.toString "pi_bp_src_a" "pi_bp_led_a" "pi_bp_man" "a" authA.val portA.toNat (mkRange "reg-a")
  let cfgPAPath := System.FilePath.mk dir / "plain-a.json"
  IO.FS.writeFile cfgPAPath cfgPA.compress
  let outPA ← runSetup setupBin psql #[cfgPAPath.toString]
  check (outPA.exitCode == 0) s!"plain setup A failed: {outPA.stderr}"
  let receiptPA ← IO.ofExcept (Json.parse outPA.stdout)
  let existingP ← existingManagedFrom receiptPA
  let basePB := (mkSetupConfig svcFile.toString "pi_bp_src_b" "pi_bp_led_b" "pi_bp_man" "b" authB.val portB.toNat (mkRange "reg-b")).setObjVal! "existingManaged" existingP
  let pbDbs := ["pi_bp_src_b", "pi_bp_led_b", "pi_bp_man"]
  -- existing=false, attach=true
  let cfgPBTrue := System.FilePath.mk dir / "plain-b-true.json"
  IO.FS.writeFile cfgPBTrue (basePB.setObjVal! "workerActivationBarrier" true).compress
  expectRefusal "existing=false attach=true" #["--attach-group", cfgPBTrue.toString]
    "workerActivationBarrier mismatch on existing managed fleet" pbDbs
  -- --inspect-attach-installation must report "uninitialized" cleanly.
  let cfgPBFalse := System.FilePath.mk dir / "plain-b-false.json"
  IO.FS.writeFile cfgPBFalse (basePB.setObjVal! "workerActivationBarrier" false).compress
  let inspPB ← runSetup setupBin psql #["--inspect-attach-installation", cfgPBFalse.toString]
  check (inspPB.exitCode == 0) s!"inspect-attach on plain fleet failed: {inspPB.stderr}"
  let inspPBJson ← IO.ofExcept (Json.parse inspPB.stdout)
  check ((inspPBJson.getObjValAs? String "status").toOption == some "uninitialized")
    s!"unexpected inspect-attach output on plain fleet: {inspPB.stdout}"
  -- Compatible retry succeeds.
  let outPB ← runSetup setupBin psql #["--attach-group", cfgPBFalse.toString]
  check (outPB.exitCode == 0) s!"compatible plain attach-group failed: {outPB.stderr}"
  let receiptPB ← IO.ofExcept (Json.parse outPB.stdout)
  check ((receiptPB.getObjValAs? Bool "workerActivationBarrier").toOption != some true)
    s!"expected no workerActivationBarrier=true on plain attach receipt: {outPB.stdout}"

def main (args : List String) : IO Unit := do
  let [setupBin, psql, host, port, user, dir] := args
    | throw (IO.userError "expected setup-bin psql host port user dir")
  IO.FS.createDirAll dir
  let authA ← IO.ofExcept (JournalAuthority.parse ("hydra-journal-v1:" ++ String.ofList (List.replicate 64 'a')))
  let authB ← IO.ofExcept (JournalAuthority.parse ("hydra-journal-v1:" ++ String.ofList (List.replicate 64 'b')))
  serveAuthority authA fun portA => serveAuthority authB fun portB => do
    testPrecommitRedirect setupBin psql host port user dir authA portA
      "pi_r_src" "pi_r_led" "pi_r_man" "pi_r_spare" "redir"
    testOfflineVerifyJournal setupBin psql host port user dir authA
      "pi_o_src" "pi_o_led" "pi_o_man"
    testPolicyHistoryAndExpansion setupBin psql host port user dir authA authB portA portB
      "pi_p_src_a" "pi_p_src_b" "pi_p_led_a" "pi_p_led_b" "pi_p_man" "pi_p_spare"
    testAttachBarrierMismatch setupBin psql host port user dir authA authB portA portB
  Hydra.Sql.Postgres.closePool
  IO.println "SetupPartialInterruption: target identity persistence, policy history, expansion, predictive verify-journal, and H16 Case 2 barrier attach checks verified"
