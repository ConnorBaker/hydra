import HydraElasticityPostgres.Managed.Election
import HydraSqlPostgres.Service

/-! Exercise the installed PostgreSQL scaler with a real managed hold.
Only the scaler may enroll or change launch gates. -/

open Lean (Json toJson)
open Hydra.Completion Hydra.Controller.WarmPool.Postgres

private def run (psql profile : System.FilePath) (args : List String) : IO Unit := do
  let elected := args.head? == some "elected"
  let args := if elected then args.drop 1 else args
  let postgres : Hydra.Sql.Postgres.ServiceTarget := ⟨if elected then "elected" else "fixture", profile⟩
  let tx := (postgres.connection psql).transaction
  let config : Config := ⟨"", String.ofList (List.replicate 64 (if elected then 'd' else 'c')), "warm",
    #[⟨"cpu", 1⟩], String.ofList (List.replicate 64 (if elected then 'b' else 'a')), #[19, 20]⟩
  if args == ["install"] then
    let fleet ← if elected then Managed.Election.provision tx config else Managed.provision tx config
    IO.println (Json.mkObj [
      ("postgres", toJson postgres), ("history", toJson fleet.history), ("wireHistory", toJson fleet.wireHistory),
      ("scope", toJson fleet.scope), ("pool", toJson fleet.pool), ("resourceLimits", toJson fleet.limits)]).compress
    return
  let [action, history] := args | throw (IO.userError "expected action and history")
  let fleet := { config with history }
  let pool ← Managed.reopen tx fleet 19
  let key : Key := ⟨17, 1⟩
  let bytes ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"pending", #[⟨"cpu", 1⟩]⟩)
  let request : GrantRecovery.Request UInt64 _ := ⟨19, none, bytes⟩
  if action == "grant" then
    unless (← Managed.admitted tx fleet 19).isNone do throw (IO.userError "expected closed gate")
    pool.store.reserve key
    let .grant (.recorded (.granted 0)) ← pool.store.grant key 3 request
      | throw (IO.userError "missing fresh grant")
  else unless action == "check" do throw (IO.userError "expected grant or check")
  let .pending ← pool.store.read key | throw (IO.userError "resolved held work")
  unless (← pool.store.lookupGrantReceipt key 3 request) == some (.recorded (.granted 0)) &&
      (← pool.store.held) == #[(key, 0)] && (← pool.capacity) == #[⟨"cpu", 1, 1⟩] &&
      (← pool.journal.read key ⟨3, 19, 0, bytes⟩) == .unrecorded &&
      (← tx "SELECT count(*) FROM hydra_resource_reserved.launches" true) == "0" do
    throw (IO.userError "changed or launched the held assignment")

def main : List String → IO Unit
  | psql :: profile :: args => run psql profile args
  | _ => throw (IO.userError "expected psql and service file")
