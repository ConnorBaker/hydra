import HydraEvaluationApi.JournalAuthority
import HydraEvaluationRpc.Grpc
import HydraSqlPostgres.Service
import HydraWeb.Jobsets.Durable
import HydraRegistryPostgres.JobsetRunRegistry
import Lean.Data.Json
import HydraTestSupport.Assertions

/-!
Real PostgreSQL integration test for `H13` precommitted intent continuation &
live evaluator journal verification:
1. Unrecorded partial database refuses `--inspect-installation` and `--continue-setup`.
2. Interrupted fresh `setup` (precommitted intent written to `managed`, `source`,
   `ledger`, then crashed before `installation_receipts`) refuses plain `setup`
   and `--recover-receipt`, reports `interrupted_precommit` (`resumable: true`)
   from `--inspect-installation`, refuses altered config on `--continue-setup`,
   resumes cleanly via `--continue-setup`, and replays byte-identically via
   `--recover-receipt`.
3. Interrupted `--attach-group` (precommitted intent on `managed`, `source`,
   `ledger`) refuses `--recover-attach-receipt`, reports `interrupted_precommit`,
   resumes via `--continue-attach-group`, and replays byte-identically via
   `--recover-attach-receipt`.
4. `--recover-receipt --verify-journal` refuses a redirected/wrong-authority
   evaluator listener and passes against a live listener serving the exact
   configured journal authority.
5. Verifies durable trigger lookup semantics (`200` / `404` / `409` force
   conflict) directly against the recovered `sp_src_a` registry.
-/

open Lean (Json toJson)
open Hydra.Evaluator Hydra.Web.Jobsets
open Std.Async Std.Net
open Hydra.TestSupport (check)

private def runSetup (setupBin psql : String) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd := setupBin, args := #[psql] ++ args }

private def mkRule (auth jobset : String) : Json :=
  Json.mkObj [
    ("authority", toJson auth),
    ("profile", toJson "source"),
    ("name", toJson #["ci", jobset]),
    ("output", toJson "out"),
    ("originStore", toJson "local"),
    ("storeDir", toJson "/nix/store"),
    ("placements", toJson #[
      Json.mkObj [
        ("id", toJson "w19"),
        ("worker", toJson "b19"),
        ("operation", toJson "80"),
        ("claimant", toJson "19"),
        ("profile", toJson "ci"),
        ("targetStore", toJson "local"),
        ("demand", toJson #[Json.mkObj [("name", toJson "cpu"), ("units", toJson (1 : Nat))]])
      ]
    ])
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

private partial def canonicalizeJson : Json → Json
  | .obj fields =>
    let sorted := fields.toArray.qsort (fun a b => a.1 < b.1)
    Json.mkObj (sorted.toList.map fun (k, v) => (k, canonicalizeJson v))
  | .arr items => Json.arr (items.map canonicalizeJson)
  | other => other

private def writePrecommit (tx : Hydra.Sql.Postgres.Transaction) (kind : String)
    (raw planned : Json) : IO Unit := do
  let intentBytes := (Json.mkObj [("kind", toJson kind), ("intent", canonicalizeJson raw)]).compress.toUTF8
  let intentHex := Hydra.Sql.encodeBlob intentBytes
  let kindHex := Hydra.Sql.encodeBlob kind.toUTF8
  let plannedHex := Hydra.Sql.encodeBlob planned.compress.toUTF8
  discard <| tx s!"
    CREATE SCHEMA IF NOT EXISTS hydra_installation_intent;
    CREATE TABLE IF NOT EXISTS hydra_installation_intent.precommitted (
      intent_hash text PRIMARY KEY,
      kind text NOT NULL,
      intent_json bytea NOT NULL,
      planned_pins text NOT NULL);
    INSERT INTO hydra_installation_intent.precommitted (intent_hash, kind, intent_json, planned_pins)
    VALUES (encode(sha256(decode('{intentHex}', 'hex')), 'hex'),
      convert_from(decode('{kindHex}', 'hex'), 'UTF8'),
      decode('{intentHex}', 'hex'),
      convert_from(decode('{plannedHex}', 'hex'), 'UTF8'));
    SELECT 'ok'" false

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def psqlExec (psql services db sql : String) : IO String := do
  let out ← IO.Process.output {
    cmd := psql
    args := #["-X", "-v", "ON_ERROR_STOP=1", "-At", "-d", s!"service={db}", "-c", sql]
    env := #[("PGSERVICEFILE", some services)]
  }
  unless out.exitCode == 0 do
    throw (IO.userError s!"psql failed on {db} ({out.exitCode}): {out.stderr}")
  return out.stdout.trimAscii.toString

private def parseServiceConn (services targetSvc : String) : IO (String × String × String) := do
  let text ← IO.FS.readFile services
  let mut inTarget := false
  let mut host := ""
  let mut port := ""
  let mut user := ""
  for rawLine in text.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.startsWith "[" && line.endsWith "]" then
      inTarget := line == s!"[{targetSvc}]"
    else if inTarget then
      match line.splitOn "=" with
      | ["host", v] => host := v
      | ["port", v] => port := v
      | ["user", v] => user := v
      | _ => pure ()
  check (!host.isEmpty && !port.isEmpty && !user.isEmpty)
    s!"incomplete [{targetSvc}] stanza in {services}"
  return (host, port, user)

private def writeServiceFile (path : System.FilePath) (host port user : String)
    (mapping : List (String × String)) : IO Unit := do
  let lines := mapping.map fun (svc, db) =>
    s!"[{svc}]\nhost={host}\nport={port}\ndbname={db}\nuser={user}\n"
  IO.FS.writeFile path (String.intercalate "\n" lines)

private def installStopTrigger (psql services db targetTable : String) : IO Unit := do
  discard <| psqlExec psql services db s!"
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
      EXECUTE FUNCTION stop_ddl_for_test();"

private def removeStopTrigger (psql services db : String) : IO Unit := do
  discard <| psqlExec psql services db "
    DROP EVENT TRIGGER IF EXISTS stop_ddl_for_test_trg;
    DROP FUNCTION IF EXISTS stop_ddl_for_test();"

private def querySysIdOid (psql services db : String) : IO (String × Nat) := do
  let raw ← psqlExec psql services db
    "SELECT json_build_object('sysId', (SELECT system_identifier::text FROM pg_control_system()), 'oid', (SELECT oid::bigint FROM pg_database WHERE datname = current_database()))"
  let obj ← IO.ofExcept (Json.parse raw)
  return (← IO.ofExcept (obj.getObjValAs? String "sysId"), ← IO.ofExcept (obj.getObjValAs? Nat "oid"))

private def hasAnyHydraSchema (psql services db : String) : IO Bool := do
  return (← psqlExec psql services db
    "SELECT EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname, 'hydra_'))") == "t"

private def receiptCount (psql services db : String) : IO Nat := do
  let has ← psqlExec psql services db
    "SELECT to_regclass('hydra_resource_reserved.installation_receipts') IS NOT NULL"
  if has != "t" then return 0
  let raw ← psqlExec psql services db
    "SELECT count(*)::text FROM hydra_resource_reserved.installation_receipts"
  match raw.toNat? with
  | some n => return n
  | none => throw (IO.userError s!"invalid receipt count on {db}: {raw}")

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

private def testSameNameReplacement (setupBin psql adminServices dir host port user label : String)
    (auth : JournalAuthority.Id) (livePort : UInt16)
    (srcDb ledDb manDb : String) (replaceLedger : Bool)
    (existing : Option Json := none) : IO Json := do
  let targetDb := if replaceLedger then ledDb else srcDb
  let spareDb := s!"{targetDb}_orig"
  let createList := if existing.isNone then [srcDb, ledDb, manDb] else [srcDb, ledDb]
  for db in createList do
    discard <| psqlExec psql adminServices "sp_part_man" s!"CREATE DATABASE {db}"
  let svcFile := System.FilePath.mk dir / s!"{label}.conf"
  let entries := ("sp_part_man", "sp_part_man") ::
    [(srcDb, srcDb), (ledDb, ledDb), (manDb, manDb)]
  writeServiceFile svcFile host port user entries
  let svcPath := svcFile.toString
  let jobset := if existing.isSome then "b" else "a"
  let range := mkRange (if existing.isSome then "reg-b" else "reg-a")
  let baseCfg := mkSetupConfig svcPath srcDb ledDb manDb jobset auth.val livePort.toNat range
  let cfg := match existing with
    | some ex => baseCfg.setObjVal! "existingManaged" ex
    | none => baseCfg
  let cfgPath := System.FilePath.mk dir / s!"{label}.json"
  IO.FS.writeFile cfgPath cfg.compress
  let (startArgs, inspFlag, contFlag, recFlag) := match existing with
    | none => (#[cfgPath.toString], "--inspect-installation", "--continue-setup", "--recover-receipt")
    | some _ => (#["--attach-group", cfgPath.toString], "--inspect-attach-installation", "--continue-attach-group", "--recover-attach-receipt")
  -- Interrupt setup/attach at precommitted intent creation on the target DB.
  installStopTrigger psql svcPath targetDb "hydra_installation_intent.precommitted"
  let stopped ← runSetup setupBin psql startArgs
  check (stopped.exitCode != 0) s!"{label}: unexpectedly passed precommit stop trigger on {targetDb}"
  removeStopTrigger psql svcPath targetDb
  let beforeReceipts ← receiptCount psql svcPath manDb
  let (origSysId, origOid) ← querySysIdOid psql svcPath targetDb
  check (!(← hasAnyHydraSchema psql svcPath targetDb)) s!"{label}: expected {targetDb} empty after stop"
  -- Rename original DB aside and createdb an empty namesake on the same cluster.
  Hydra.Sql.Postgres.closePool
  discard <| psqlExec psql adminServices "sp_part_man" s!"ALTER DATABASE {targetDb} RENAME TO {spareDb}"
  discard <| psqlExec psql adminServices "sp_part_man" s!"CREATE DATABASE {targetDb}"
  let (newSysId, newOid) ← querySysIdOid psql svcPath targetDb
  check (newSysId == origSysId && newOid != origOid)
    s!"{label}: expected same sysId and distinct OID after recreate: ({origSysId}, {origOid}) vs ({newSysId}, {newOid})"
  -- Both --inspect-* and --continue-* must refuse with exit 1 and leave target empty & receipts unchanged.
  let inspRef ← runSetup setupBin psql #[inspFlag, cfgPath.toString]
  check (inspRef.exitCode == 1 && inspRef.stdout.isEmpty &&
         hasSubstr inspRef.stderr "database OID changed since precommit")
    s!"{label}: {inspFlag} did not refuse recreated {targetDb}: code={inspRef.exitCode} out={inspRef.stdout} err={inspRef.stderr}"
  let contRef ← runSetup setupBin psql #[contFlag, cfgPath.toString]
  check (contRef.exitCode == 1 && contRef.stdout.isEmpty &&
         hasSubstr contRef.stderr "database OID changed since precommit")
    s!"{label}: {contFlag} did not refuse recreated {targetDb}: code={contRef.exitCode} out={contRef.stdout} err={contRef.stderr}"
  check (!(← hasAnyHydraSchema psql svcPath targetDb))
    s!"{label}: recreated empty {targetDb} was mutated"
  check ((← receiptCount psql svcPath manDb) == beforeReceipts)
    s!"{label}: receipt count changed on {manDb} after OID mismatch refusal"
  -- Restore original DB name, confirm resumable inspection, continue once, and replay byte-identically.
  Hydra.Sql.Postgres.closePool
  discard <| psqlExec psql adminServices "sp_part_man" s!"DROP DATABASE {targetDb}"
  discard <| psqlExec psql adminServices "sp_part_man" s!"ALTER DATABASE {spareDb} RENAME TO {targetDb}"
  let inspOk ← runSetup setupBin psql #[inspFlag, cfgPath.toString, "--verify-journal"]
  check (inspOk.exitCode == 0) s!"{label}: {inspFlag} failed after restore: {inspOk.stderr}"
  let inspOkJson ← IO.ofExcept (Json.parse inspOk.stdout)
  check ((inspOkJson.getObjValAs? String "status").toOption == some "interrupted_precommit" &&
         (inspOkJson.getObjValAs? Bool "resumable").toOption == some true)
    s!"{label}: unexpected inspect output after restore: {inspOk.stdout}"
  let contOk ← runSetup setupBin psql #[contFlag, cfgPath.toString, "--verify-journal"]
  check (contOk.exitCode == 0) s!"{label}: {contFlag} failed after restore: {contOk.stderr}"
  let contText := contOk.stdout.trimAscii.toString
  let recOk ← runSetup setupBin psql #[recFlag, cfgPath.toString, "--verify-journal"]
  check (recOk.exitCode == 0 && recOk.stdout.trimAscii.toString == contText)
    s!"{label}: {recFlag} mismatch after restore: {recOk.stderr}"
  IO.ofExcept (Json.parse contText)

private def mkAuthorityHandler (id : JournalAuthority.Id) : H2.StreamHandler :=
  let reader : Journal.Reader ByteArray ByteArray ByteArray := ⟨fun _ _ _ => pure .unknown⟩
  (Hydra.Evaluator.Grpc.registerBounded Grpc.Server.empty
    (fun _ a s l => some <$> reader.readPage a s l) (authority := some id)).handlerFor

private def serveAuthorityRef (idRef : IO.Ref JournalAuthority.Id) (run : UInt16 → IO Unit) : IO Unit := do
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
            let handler := mkAuthorityHandler (← idRef.get)
            H2.serveTransportAsync (H2.tcpTransportAsync conn) handler
          finally conn.close : Async Unit).block
    try run addr.port finally IO.cancel task
  finally
    socket.close

private def serveAuthority (id : JournalAuthority.Id) (run : UInt16 → IO Unit) : IO Unit := do
  let ref ← IO.mkRef id
  serveAuthorityRef ref run

def main (args : List String) : IO Unit := do
  let [setupBin, psql, services, dir] := args
    | throw (IO.userError "expected setup-bin psql services dir")
  IO.FS.createDirAll dir
  let authA ← IO.ofExcept (JournalAuthority.parse ("hydra-journal-v1:" ++ String.ofList (List.replicate 64 'a')))
  let authB ← IO.ofExcept (JournalAuthority.parse ("hydra-journal-v1:" ++ String.ofList (List.replicate 64 'b')))
  let rangeA := mkRange "reg-a"
  let rangeB := mkRange "reg-b"
  let tx := fun (db : String) =>
    (({ service := db, serviceFile := services } : Hydra.Sql.Postgres.ServiceTarget).connection psql).transaction
  let authARef ← IO.mkRef authA
  serveAuthorityRef authARef fun portA => serveAuthority authB fun portB => do
    -- 1. Unrecorded partial DB refuses --inspect-installation and --continue-setup.
    discard <| (tx "sp_part_man") "CREATE SCHEMA hydra_resource_reserved; SELECT 'ok'" false
    let partCfg := System.FilePath.mk dir / "part.json"
    IO.FS.writeFile partCfg (mkSetupConfig services "sp_part_src" "sp_part_led" "sp_part_man" "a" authA.val portA.toNat rangeA).compress
    check ((← runSetup setupBin psql #["--inspect-installation", partCfg.toString]).exitCode != 0)
      "unrecorded partial DB unexpectedly passed --inspect-installation"
    check ((← runSetup setupBin psql #["--continue-setup", partCfg.toString]).exitCode != 0)
      "unrecorded partial DB unexpectedly passed --continue-setup"
    -- 2. Simulated interrupted setup (precommitted intent on managed only, before any app DDL).
    let cfgA := mkSetupConfig services "sp_src_a" "sp_led_a" "sp_man" "a" authA.val portA.toNat rangeA
    let cfgAPath := System.FilePath.mk dir / "setup-a.json"
    IO.FS.writeFile cfgAPath cfgA.compress
    let plannedA := Json.mkObj [
      ("evalOrigin", Json.mkObj [
        ("evaluation", toJson (String.ofList (List.replicate 64 '1'))),
        ("realization", toJson (String.ofList (List.replicate 64 '2')))]),
      ("destOrigin", Json.mkObj [
        ("evaluation", toJson (String.ofList (List.replicate 64 '3'))),
        ("realization", toJson (String.ofList (List.replicate 64 '4')))]),
      ("wireHistory", toJson (String.ofList (List.replicate 64 '5'))),
      ("scope", toJson (String.ofList (List.replicate 64 '6')))]
    writePrecommit (tx "sp_man") "setup" cfgA plannedA
    -- Legacy intent lacking OIDs MUST refuse uninitialized source/ledger before writes.
    let legInspA ← runSetup setupBin psql #["--inspect-installation", cfgAPath.toString]
    check (legInspA.exitCode != 0 && hasSubstr legInspA.stderr "legacy precommitted intent lacks")
      s!"legacy setup intent unexpectedly passed --inspect-installation: {legInspA.stderr}"
    let legContA ← runSetup setupBin psql #["--continue-setup", cfgAPath.toString]
    check (legContA.exitCode != 0 && hasSubstr legContA.stderr "legacy precommitted intent lacks")
      s!"legacy setup intent unexpectedly passed --continue-setup: {legContA.stderr}"
    check (!(← hasAnyHydraSchema psql services "sp_src_a") &&
           !(← hasAnyHydraSchema psql services "sp_led_a"))
      "legacy setup intent mutated uninitialized source or ledger"
    -- Once matching precommitted rows exist on all three legacy DBs, resume succeeds.
    writePrecommit (tx "sp_src_a") "setup" cfgA plannedA
    writePrecommit (tx "sp_led_a") "setup" cfgA plannedA
    -- Plain setup and --recover-receipt MUST refuse.
    check ((← runSetup setupBin psql #[cfgAPath.toString]).exitCode != 0)
      "plain setup unexpectedly adopted precommitted intent"
    check ((← runSetup setupBin psql #["--recover-receipt", cfgAPath.toString]).exitCode != 0)
      "--recover-receipt unexpectedly succeeded before receipt persistence"
    -- --inspect-installation MUST report interrupted_precommit (resumable: true).
    let inspA ← runSetup setupBin psql #["--inspect-installation", cfgAPath.toString]
    check (inspA.exitCode == 0) s!"--inspect-installation failed: {inspA.stderr}"
    let inspAJson ← IO.ofExcept (Json.parse inspA.stdout)
    check ((inspAJson.getObjValAs? String "status").toOption == some "interrupted_precommit" &&
           (inspAJson.getObjValAs? Bool "resumable").toOption == some true)
      s!"unexpected inspect status: {inspA.stdout}"
    -- Altered config MUST refuse --continue-setup.
    let badAPath := System.FilePath.mk dir / "setup-a-bad.json"
    IO.FS.writeFile badAPath (cfgA.setObjVal! "port" (toJson (portA.toNat + 1))).compress
    check ((← runSetup setupBin psql #["--continue-setup", badAPath.toString]).exitCode != 0)
      "altered config unexpectedly passed --continue-setup"
    -- --continue-setup completes installation & persists receipt.
    let contA ← runSetup setupBin psql #["--continue-setup", cfgAPath.toString, "--verify-journal"]
    check (contA.exitCode == 0) s!"--continue-setup failed: {contA.stderr}"
    let receiptAText := contA.stdout.trimAscii.toString
    let receiptA ← IO.ofExcept (Json.parse receiptAText)
    let queueA ← IO.ofExcept (receiptA.getObjVal? "managedWarmQueue")
    let destA ← IO.ofExcept (queueA.getObjVal? "destination")
    -- --recover-receipt replays byte-identically and verifies live journal.
    let recA ← runSetup setupBin psql #["--recover-receipt", cfgAPath.toString, "--verify-journal"]
    check (recA.exitCode == 0 && recA.stdout.trimAscii.toString == receiptAText)
      s!"--recover-receipt --verify-journal mismatch: {recA.stderr} {recA.stdout}"
    -- Live listener on portA serving the WRONG authority (authB) MUST fail --verify-journal!
    authARef.set authB
    let wrongAuth ← runSetup setupBin psql #["--recover-receipt", cfgAPath.toString, "--verify-journal"]
    authARef.set authA
    check (wrongAuth.exitCode != 0 && wrongAuth.stdout.isEmpty)
      s!"--verify-journal unexpectedly accepted wrong live authority: {wrongAuth.stdout}"
    -- 3. Simulated interrupted --attach-group.
    let existingManaged := Json.mkObj [
      ("evaluationOrigin", ← IO.ofExcept (destA.getObjVal? "evaluationOrigin")),
      ("realizationOrigin", ← IO.ofExcept (destA.getObjVal? "realizationOrigin")),
      ("ledgerHistory", ← IO.ofExcept (destA.getObjVal? "ledgerHistory")),
      ("pool", ← IO.ofExcept (destA.getObjVal? "pool")),
      ("resourceLimits", ← IO.ofExcept (destA.getObjVal? "resourceLimits")),
      ("wireHistory", ← IO.ofExcept (queueA.getObjVal? "wireHistory")),
      ("scope", ← IO.ofExcept (queueA.getObjVal? "scope"))]
    let cfgB := (mkSetupConfig services "sp_src_b" "sp_led_b" "sp_man" "b" authB.val portB.toNat rangeB).setObjVal! "existingManaged" existingManaged
    let cfgBPath := System.FilePath.mk dir / "attach-b.json"
    IO.FS.writeFile cfgBPath cfgB.compress
    let plannedB := Json.mkObj [
      ("evalOrigin", Json.mkObj [
        ("evaluation", toJson (String.ofList (List.replicate 64 '7'))),
        ("realization", toJson (String.ofList (List.replicate 64 '8')))])]
    writePrecommit (tx "sp_man") "attach-group" cfgB plannedB
    let legInspB ← runSetup setupBin psql #["--inspect-attach-installation", cfgBPath.toString]
    check (legInspB.exitCode != 0 && hasSubstr legInspB.stderr "legacy precommitted intent lacks")
      s!"legacy attach intent unexpectedly passed --inspect-attach-installation: {legInspB.stderr}"
    let legContB ← runSetup setupBin psql #["--continue-attach-group", cfgBPath.toString]
    check (legContB.exitCode != 0 && hasSubstr legContB.stderr "legacy precommitted intent lacks")
      s!"legacy attach intent unexpectedly passed --continue-attach-group: {legContB.stderr}"
    check (!(← hasAnyHydraSchema psql services "sp_src_b") &&
           !(← hasAnyHydraSchema psql services "sp_led_b"))
      "legacy attach intent mutated uninitialized source or ledger"
    writePrecommit (tx "sp_src_b") "attach-group" cfgB plannedB
    writePrecommit (tx "sp_led_b") "attach-group" cfgB plannedB
    check ((← runSetup setupBin psql #["--recover-attach-receipt", cfgBPath.toString]).exitCode != 0)
      "--recover-attach-receipt unexpectedly succeeded before receipt persistence"
    let inspB ← runSetup setupBin psql #["--inspect-attach-installation", cfgBPath.toString]
    check (inspB.exitCode == 0) s!"--inspect-attach-installation failed: {inspB.stderr}"
    let inspBJson ← IO.ofExcept (Json.parse inspB.stdout)
    check ((inspBJson.getObjValAs? String "status").toOption == some "interrupted_precommit")
      s!"unexpected attach inspect status: {inspB.stdout}"
    let contB ← runSetup setupBin psql #["--continue-attach-group", cfgBPath.toString, "--verify-journal"]
    check (contB.exitCode == 0) s!"--continue-attach-group failed: {contB.stderr}"
    let recB ← runSetup setupBin psql #["--recover-attach-receipt", cfgBPath.toString, "--verify-journal"]
    check (recB.exitCode == 0 && recB.stdout.trimAscii.toString == contB.stdout.trimAscii.toString)
      s!"--recover-attach-receipt --verify-journal mismatch: {recB.stderr}"
    -- 4. Durable trigger lookup against recovered sp_src_a registry (200 / 404 / 409).
    let regA ← Hydra.Controller.PostgresJobsetRunRegistry.recoverAssigned (tx "sp_src_a")
      ⟨← IO.ofExcept (Hydra.Controller.JobsetRunRegistry.Allocation.reserve "reg-a" #[⟨"reg-a", 1, 1000⟩, ⟨"reg-b", 1001, 2000⟩]), none⟩
    let job : Hydra.Web.Jobsets.Jobset := {
      project := "demo", name := "a", source := "/nix/store/src", selections := #[⟨["ci", "a"], "out"⟩] }
    let durable ← openDurable #[job] regA fun _ => pure {
      profile := "source", journalSource := "in".toUTF8, authority := some authA.val,
      operation := some (ByteArray.mk (Array.replicate 32 1)), historyEpoch := some "20261224001" }
    let .none ← durable.lookupTrigger "demo" "a" "missing-tok" (some false)
      | throw (IO.userError "expected missing trigger lookup to return none")
    let .accepted receipt false ← durable.register ("demo", "a") "tok-a" true
      | throw (IO.userError "failed to register tok-a on recovered sp_src_a")
    let .some (.registered runId true (.some epoch)) ← durable.lookupTrigger "demo" "a" "tok-a" (some true)
      | throw (IO.userError "expected matching lookup on recovered sp_src_a")
    check (runId == receipt.attempt.invocation.toNat && epoch == "20261224001")
      "lookup returned mismatched run handle"
    let .some .triggerConflict ← durable.lookupTrigger "demo" "a" "tok-a" (some false)
      | throw (IO.userError "expected force conflict on opposite bit")
    -- 5. Same-name database replacement refusal for setup and attach-group (src & led).
    let (host, port, user) ← parseServiceConn services "sp_part_man"
    let rcAs ← testSameNameReplacement setupBin psql services dir host port user "a_recreate_src"
      authA portA "sp_rc_as_src" "sp_rc_as_led" "sp_rc_as_man" false
    let rcAl ← testSameNameReplacement setupBin psql services dir host port user "a_recreate_led"
      authA portA "sp_rc_al_src" "sp_rc_al_led" "sp_rc_al_man" true
    discard <| testSameNameReplacement setupBin psql services dir host port user "b_recreate_src"
      authB portB "sp_rc_bs_src" "sp_rc_bs_led" "sp_rc_as_man" false (some (← existingManagedFrom rcAs))
    discard <| testSameNameReplacement setupBin psql services dir host port user "b_recreate_led"
      authB portB "sp_rc_bl_src" "sp_rc_bl_led" "sp_rc_al_man" true (some (← existingManagedFrom rcAl))
  -- With both listeners stopped, --verify-journal MUST refuse --recover-receipt.
  let cfgAPath := System.FilePath.mk dir / "setup-a.json"
  let offline ← runSetup setupBin psql #["--recover-receipt", cfgAPath.toString, "--verify-journal"]
  check (offline.exitCode != 0 && offline.stdout.isEmpty)
    s!"--verify-journal unexpectedly succeeded offline: {offline.stdout}"
  Hydra.Sql.Postgres.closePool
  IO.println "SetupPrecommitRecovery: precommitted continuation, OID pinning, legacy refusal, live journal verification, and trigger lookup verified"
