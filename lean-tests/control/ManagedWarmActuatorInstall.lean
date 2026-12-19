import HydraElasticityPostgres.Managed
import HydraSqlPostgres.Service

/-! Prepare an idle stock worker with its launch gate closed. -/

open Lean (Json FromJson toJson)
open Hydra.Controller.WarmPool

private structure Config where
  claimant : UInt64
  profile : System.FilePath
  psql : System.FilePath
  directory : System.FilePath
  port : Nat
  system : String
  deriving FromJson

private def provision (c : Config) : IO Unit := do
  let postgres : Hydra.Sql.Postgres.ServiceTarget := ⟨"fixture", c.profile⟩
  let tx := (postgres.connection c.psql).transaction
  let fleet ← Postgres.Managed.provision tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", 1⟩], String.ofList (List.replicate 64 'a'), #[c.claimant]⟩
  let ledger ← Postgres.Managed.openLedger tx fleet
  unless (← ledger.observe c.claimant) == ⟨false, none, 0⟩ do
    throw (IO.userError "expected a closed, uncharged worker")
  let worker := Json.mkObj [
    ("postgres", toJson postgres), ("history", toJson fleet.history), ("wireHistory", toJson fleet.wireHistory),
    ("scope", toJson fleet.scope), ("pool", toJson fleet.pool), ("resourceLimits", toJson fleet.limits),
    ("claimants", toJson fleet.claimants), ("claimant", toJson c.claimant), ("host", "0.0.0.0"),
    ("port", toJson c.port), ("directory", toJson (c.directory / "execution")),
    ("launchScopes", .arr #[.mkObj [("key", "fixture"), ("systems", toJson #[c.system])]])]
  IO.FS.writeFile (c.directory / "worker.json") worker.compress

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "missing fixture configuration")
  provision (← IO.ofExcept ((Json.parse (← IO.FS.readFile path)).bind Lean.fromJson?))
