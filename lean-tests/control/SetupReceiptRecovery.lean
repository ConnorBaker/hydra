import HydraSqlPostgres.Service
import Lean.Data.Json

/-!
Real PostgreSQL integration test for `H13b` (`hydra-managed-warm-setup-postgres`):
1. Pre-receipt crash / partial DB state: creating `hydra_resource_reserved` without
   an `installation_receipts` row causes BOTH fresh setup AND `--recover-receipt`
   to exit nonzero (never silently adopting or fabricating a receipt).
2. Post-retention lost stdout:
   - Run fresh grouped setup for lane A → capture receipt `R_A`.
   - Run `--attach-group` for lane B → capture receipt `R_B`.
   - Run `--recover-receipt` on lane A and `--recover-attach-receipt` on lane B →
     verify byte-identical JSON receipts and unchanged `warm_fleet.epoch == 0`.
   - Verify wrong kind (`--recover-attach-receipt` on lane A) and altered intent
     config both exit nonzero.
-/

open Lean (Json toJson)

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def runSetup (setupBin psql : String) (args : Array String) : IO (IO.Process.Output) :=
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

private def mkSetupConfig (services src led man jobset auth : String) (range : Json) : Json :=
  Json.mkObj [
    ("source", mkSvc src services),
    ("ledger", mkSvc led services),
    ("managed", mkSvc man services),
    ("project", toJson "demo"),
    ("jobset", toJson jobset),
    ("host", toJson "127.0.0.1"),
    ("port", toJson (50070 : Nat)),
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
      Json.mkObj [
        ("authority", toJson "reg-a"),
        ("first", toJson (1 : Nat)),
        ("last", toJson (1000 : Nat))
      ],
      Json.mkObj [
        ("authority", toJson "reg-b"),
        ("first", toJson (1001 : Nat)),
        ("last", toJson (2000 : Nat))
      ]
    ])
  ]

def main (args : List String) : IO Unit := do
  let [setupBin, psql, services, dir] := args
    | throw (IO.userError "expected setup-bin psql services dir")
  IO.FS.createDirAll dir
  let authA := "hydra-journal-v1:" ++ String.ofList (List.replicate 64 'a')
  let authB := "hydra-journal-v1:" ++ String.ofList (List.replicate 64 'b')
  let rangeA := mkRange "reg-a"
  let rangeB := mkRange "reg-b"
  -- 1. Negative control: pre-receipt partial DB must refuse both fresh setup and --recover-receipt.
  let partialTx := (({ service := "sr_part_man", serviceFile := services } : Hydra.Sql.Postgres.ServiceTarget).connection psql).transaction
  discard <| partialTx "CREATE SCHEMA hydra_resource_reserved; SELECT 'ok'" false
  let partialCfg := System.FilePath.mk dir / "partial.json"
  IO.FS.writeFile partialCfg (mkSetupConfig services "sr_part_src" "sr_part_led" "sr_part_man" "a" authA rangeA).compress
  let pFresh ← runSetup setupBin psql #[partialCfg.toString]
  check (pFresh.exitCode != 0) s!"partial DB setup unexpectedly succeeded: {pFresh.stdout}"
  let pRec ← runSetup setupBin psql #["--recover-receipt", partialCfg.toString]
  check (pRec.exitCode != 0) s!"partial DB --recover-receipt unexpectedly succeeded: {pRec.stdout}"
  -- 2. Fresh grouped setup for lane A.
  let cfgAPath := System.FilePath.mk dir / "setup-a.json"
  let cfgA := mkSetupConfig services "sr_src_a" "sr_led_a" "sr_man" "a" authA rangeA
  IO.FS.writeFile cfgAPath cfgA.compress
  let outA ← runSetup setupBin psql #[cfgAPath.toString]
  check (outA.exitCode == 0) s!"lane A setup failed ({outA.exitCode}): {outA.stderr}"
  let receiptAText := outA.stdout.trimAscii.toString
  let receiptA ← IO.ofExcept (Json.parse receiptAText)
  let queueA ← IO.ofExcept (receiptA.getObjVal? "managedWarmQueue")
  let destA ← IO.ofExcept (queueA.getObjVal? "destination")
  -- 3. Recover lane A receipt read-only (simulating lost stdout / controller disk).
  let recA ← runSetup setupBin psql #["--recover-receipt", cfgAPath.toString]
  check (recA.exitCode == 0) s!"lane A --recover-receipt failed ({recA.exitCode}): {recA.stderr}"
  check (recA.stdout.trimAscii.toString == receiptAText)
    s!"lane A recovered receipt differed from original:\norig={receiptAText}\nrec={recA.stdout}"
  -- Wrong kind must refuse.
  let wrongKind ← runSetup setupBin psql #["--recover-attach-receipt", cfgAPath.toString]
  check (wrongKind.exitCode != 0) "expected --recover-attach-receipt to reject setup receipt"
  -- Altered config must refuse.
  let badAPath := System.FilePath.mk dir / "setup-a-bad.json"
  IO.FS.writeFile badAPath (cfgA.setObjVal! "port" (toJson (50071 : Nat))).compress
  let badA ← runSetup setupBin psql #["--recover-receipt", badAPath.toString]
  check (badA.exitCode != 0) "expected altered config to fail --recover-receipt"
  -- Redirected source or ledger pointing at a foreign/empty DB must refuse.
  let redirSrcPath := System.FilePath.mk dir / "setup-a-redir-src.json"
  IO.FS.writeFile redirSrcPath (cfgA.setObjVal! "source" (mkSvc "sr_part_src" services)).compress
  let redirSrc ← runSetup setupBin psql #["--recover-receipt", redirSrcPath.toString]
  check (redirSrc.exitCode != 0) "expected redirected source DB to fail --recover-receipt"
  let redirLedPath := System.FilePath.mk dir / "setup-a-redir-led.json"
  IO.FS.writeFile redirLedPath (cfgA.setObjVal! "ledger" (mkSvc "sr_part_led" services)).compress
  let redirLed ← runSetup setupBin psql #["--recover-receipt", redirLedPath.toString]
  check (redirLed.exitCode != 0) "expected redirected ledger DB to fail --recover-receipt"
  -- 4. Attach lane B onto existing managed DB and test --recover-attach-receipt.
  let existingManaged := Json.mkObj [
    ("evaluationOrigin", ← IO.ofExcept (destA.getObjVal? "evaluationOrigin")),
    ("realizationOrigin", ← IO.ofExcept (destA.getObjVal? "realizationOrigin")),
    ("ledgerHistory", ← IO.ofExcept (destA.getObjVal? "ledgerHistory")),
    ("pool", ← IO.ofExcept (destA.getObjVal? "pool")),
    ("resourceLimits", ← IO.ofExcept (destA.getObjVal? "resourceLimits")),
    ("wireHistory", ← IO.ofExcept (queueA.getObjVal? "wireHistory")),
    ("scope", ← IO.ofExcept (queueA.getObjVal? "scope"))
  ]
  let cfgBPath := System.FilePath.mk dir / "attach-b.json"
  let cfgB := (mkSetupConfig services "sr_src_b" "sr_led_b" "sr_man" "b" authB rangeB).setObjVal! "existingManaged" existingManaged
  IO.FS.writeFile cfgBPath cfgB.compress
  let outB ← runSetup setupBin psql #["--attach-group", cfgBPath.toString]
  check (outB.exitCode == 0) s!"lane B attach-group failed ({outB.exitCode}): {outB.stderr}"
  let receiptBText := outB.stdout.trimAscii.toString
  let recB ← runSetup setupBin psql #["--recover-attach-receipt", cfgBPath.toString]
  check (recB.exitCode == 0) s!"lane B --recover-attach-receipt failed ({recB.exitCode}): {recB.stderr}"
  check (recB.stdout.trimAscii.toString == receiptBText)
    s!"lane B recovered receipt differed from original:\norig={receiptBText}\nrec={recB.stdout}"
  -- Wrong kind on lane B must refuse.
  let wrongB ← runSetup setupBin psql #["--recover-receipt", cfgBPath.toString]
  check (wrongB.exitCode != 0) "expected --recover-receipt to reject attach-group receipt"
  -- Verify warm_fleet.epoch was never bumped by setup or recovery.
  let manTx := (({ service := "sr_man", serviceFile := services } : Hydra.Sql.Postgres.ServiceTarget).connection psql).transaction
  let epoch ← manTx "SELECT epoch::text FROM hydra_resource_reserved.warm_fleet LIMIT 1" true
  check (epoch == "0") s!"expected warm_fleet.epoch == 0 after setup/attach/recovery, got {epoch}"
  IO.println "SetupReceiptRecovery: partial DB refusal and exact setup/attach receipt recovery verified"
