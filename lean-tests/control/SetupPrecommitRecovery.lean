import HydraEvaluationApi.JournalAuthority
import HydraEvaluationRpc.Grpc
import HydraSqlPostgres.Service
import HydraWeb.Jobsets.Durable
import HydraRegistryPostgres.JobsetRunRegistry
import Lean.Data.Json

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

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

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
  -- With both listeners stopped, --verify-journal MUST refuse --recover-receipt.
  let cfgAPath := System.FilePath.mk dir / "setup-a.json"
  let offline ← runSetup setupBin psql #["--recover-receipt", cfgAPath.toString, "--verify-journal"]
  check (offline.exitCode != 0 && offline.stdout.isEmpty)
    s!"--verify-journal unexpectedly succeeded offline: {offline.stdout}"
  Hydra.Sql.Postgres.closePool
  IO.println "SetupPrecommitRecovery: precommitted continuation, live journal verification, and trigger lookup verified"
