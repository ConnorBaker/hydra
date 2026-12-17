import HydraElasticityPostgres.Managed.Election
import HydraElasticityScheduler.WarmPool.Command
import HydraSqlPostgres.Service

/-! Exercise a fresh election fleet, then run independent contenders using
only the fixed deployment inputs. An elected process always installs the
entire provider roster before running the controller. -/

open Hydra.Completion Hydra.Controller.WarmPool
open Hydra.Controller.WarmPool.Postgres
open Hydra.Sql.Postgres (Transaction)

private def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

private def reject (op : IO α) (why : String) : IO Unit := do
  let .error _ ← op.toBaseIO | throw (IO.userError why)

private def election (tx : Transaction) (c : Config) : IO Unit := do
  let counters := tx "SELECT epoch || ':' || pulse FROM hydra_resource_reserved.warm_fleet" true
  reject (Managed.openLedger tx c) "plain enrollment bypassed the election"
  reject (Managed.Election.acquire tx { c with wireHistory := c.scope } 1) "crossed history"
  check ((← counters) == "0:0") "rejected attempts changed state"
  -- Interleave the other contender between the sample and its comparison.
  let interrupt := fun (action : IO Unit) => show Transaction from fun sql ro => do
    if sql.contains "WITH won AS" then action
    tx sql ro
  let won ← IO.mkRef (none : Option Scaler)
  let first ← Managed.Election.acquire (interrupt do won.set (← Managed.Election.acquire tx c 1)) c 1
  let some owner ← won.get | throw (IO.userError "no winner")
  check (first.isNone && owner.epoch == 1) "both candidates won"
  owner.completed 19
  owner.completed 19
  discard <| Managed.inspect tx c
  check ((← counters) == "1:1") "a partial roster or inspector advanced progress"
  let delayed ← Managed.Election.acquire (interrupt (owner.completed 20)) c 1
  check (delayed.isNone && (← counters) == "1:2") "delayed election ignored roster progress"
  let lose := fun (part : String) => show Transaction from fun sql ro => do
    let reply ← tx sql ro
    if sql.contains part then throw (IO.userError "lost committed reply")
    return reply
  reject (Managed.Election.acquire (lose "WITH won AS") c 1) "lost election returned a handle"
  check ((← counters) == "2:3") "election did not commit before reply loss"
  reject (owner.ledger.closeIdle 19 0) "old epoch changed a gate"
  let some next ← Managed.Election.acquire (lose "SET pulse = pulse + 1") c 1
    | throw (IO.userError "lost election did not admit a fresh comparison")
  next.completed 19
  reject (next.completed 20) "accepted lost pulse"
  check ((← counters) == "3:5") "pulse did not commit before reply loss"
  reject (next.ledger.observe 19) "continued after a lost pulse"
  reject (next.completed 20) "continued to renew a disabled handle"

private def install (tx : Transaction) (config : Config) : IO Unit := do
  let c ← Managed.Election.provision tx config
  election tx c
  let pool ← Managed.reopen tx c 19
  let key : Key := ⟨17, 1⟩
  let bytes ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"pending", #[⟨"cpu", 1⟩]⟩)
  pool.store.reserve key
  let .grant (.recorded (.granted 0)) ← pool.store.grant key 3 ⟨19, none, bytes⟩
    | throw (IO.userError "missing initial grant")
  IO.println c.history

private def contend (tx : Transaction) (config : Config) (file : System.FilePath) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let settings ← IO.ofExcept (parseSettings json)
  let history ← IO.ofExcept (json.getObjValAs? String "history")
  let c := {config with history}
  check (settings.workers.map (·.claimant) == c.claimants) "wrong roster"
  let takeover := fun (scaler : Scaler) => Kubernetes.takeover scaler.epoch scaler.ledger
    settings.kubernetes c.wireHistory c.scope settings.workers
  repeat
    try
      let some owner ← Managed.Election.acquire tx c 2000 | do
        IO.eprintln "standby"
        continue
      let storage := { Managed.storage tx c with openScaler := pure owner }
      discard <| runPrepared storage settings c.wireHistory c.scope false (some takeover) "contender"
    catch err =>
      IO.eprintln s!"retired: {err}"
      IO.sleep 100

def main (args : List String) : IO Unit := do
  let [psql, profile, command] := args | throw (IO.userError "expected psql profile install|config")
  let service : Hydra.Sql.Postgres.ServiceTarget := ⟨"election", profile⟩
  let tx := (service.connection psql).transaction
  let config : Config := ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", 1⟩], String.ofList (List.replicate 64 'a'), #[19, 20]⟩
  if command == "install" then install tx config else contend tx config command
