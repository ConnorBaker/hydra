module

public import HydraElasticity.WarmPool.Storage
public import HydraCompletionApi.Reserved
import HydraWorkerRecoverySQLite.Recovery.WarmSQLite
import HydraWorker.ReservationScope.Core
import HydraCompletionSQLite.History
import Std.Data.HashSet.Basic

/-! Bind warm workers to an existing named grant history. -/

namespace Hydra.Controller.WarmPool.SQLite

open Hydra.Completion Hydra.Completion.SQLiteHistory
open Hydra.Agent.Recovery.WarmSQLite

/-- Enroll a fixed fleet on an activated route. Each new claimant must have
no holds and starts closed. Existing gates retain their state and
replace their scaler. Keep the full history and stop the previous scaler
before starting its successor. The fence covers delayed gate commands. -/
public def openScaler (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (scope : String) (claimants : Array UInt64) : IO Scaler := do
  unless lineage.domain == "hydra_resource_reserved" && Agent.ReservationScope.valid scope &&
      !claimants.isEmpty do
    throw (IO.userError "expected a named history, retained route and nonempty worker fleet")
  let database ← absoluteDatabasePath database
  let query := queryPinned lineage sqlite database
  checkGates query scope claimants
  let some prior := (← query previous).toNat?
    | throw (IO.userError "missing or invalid scaler epoch")
  unless (← query (enroll scope claimants prior)) == "1" do
    throw (IO.userError "inactive route, held new worker or conflicting scaler enrollment")
  let owner := prior + 1
  let members := Std.HashSet.ofArray claimants
  let run := fun (who : UInt64) (sql : String) => do
    unless members.contains who do throw (IO.userError "worker outside configured fleet")
    query sql
  let invalid := IO.userError "missing, inconsistent or superseded warm worker gate"
  let ledger : Ledger := {
    observe := fun who => do
      let [held, value, count] := (← run who (observe scope who owner)).splitOn ":" | throw invalid
      let some generation := count.toNat? | throw invalid
      unless held == "0" || held == "1" do throw invalid
      return { charged := held == "1", admitted := ← decodeBinding value, generation }
    closeIdle := fun who count => do
      match ← run who (closeIdle scope who count owner) with
      | "1" => return true
      | "0" => return false
      | _ => throw invalid
    reopen := fun who worker => do
      unless (← run who (reopen scope who owner worker)) == "1" do throw invalid
  }
  return { epoch := owner, ledger }

/-- Open the gates for a caller that only needs ledger operations. -/
public def openLedger (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (scope : String) (claimants : Array UInt64) : IO Ledger :=
  (·.ledger) <$> openScaler sqlite database lineage scope claimants

end Hydra.Controller.WarmPool.SQLite
