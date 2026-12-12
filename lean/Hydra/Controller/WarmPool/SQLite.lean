module

public import Hydra.Controller.WarmPool
public import Hydra.Completion.Reserved
import all Hydra.Agent.Recovery.WarmSQLite
import Hydra.Agent.ReservationScope.Core
import Hydra.Completion.SQLiteHistory

/-! Bind warm workers to an existing named grant history. -/

namespace Hydra.Controller.WarmPool.SQLite

open Hydra.Completion Hydra.Completion.SQLiteHistory
open Hydra.Agent.Recovery.WarmSQLite

/-- Enroll a fixed fleet on an activated route. Each new claimant must have
no holds and starts closed. Existing gates retain their state. Keep the full
grant history and serialize gate writers for this fleet. -/
public def openLedger (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (scope : String) (claimants : Array UInt64) : IO Ledger := do
  unless lineage.domain == "hydra_resource_reserved" && Agent.ReservationScope.valid scope &&
      !claimants.isEmpty do
    throw (IO.userError "expected a named history, retained route and nonempty worker fleet")
  let database ← absoluteDatabasePath database
  let query := queryPinned lineage sqlite database
  unless (← query (enroll scope claimants)) == "1" do
    throw (IO.userError "inactive worker route or newly enrolled worker still has held grants")
  let run := fun (who : UInt64) (sql : String) => do
    unless claimants.contains who do throw (IO.userError "worker outside configured fleet")
    query sql
  let invalid := IO.userError "missing or inconsistent warm worker gate"
  return {
    observe := fun who => do
      let [held, enabled, count] := (← run who (observe scope who)).splitOn ":" | throw invalid
      let some generation := count.toNat? | throw invalid
      unless (held == "0" || held == "1") && (enabled == "0" || enabled == "1") do throw invalid
      return { charged := held == "1", openForLaunch := enabled == "1", generation }
    closeIdle := fun who count => do
      match ← run who (closeIdle scope who count) with
      | "1" => return true
      | "0" => return false
      | _ => throw invalid
    reopen := fun who => do
      unless (← run who (reopen scope who)) == "1" do throw invalid
  }

end Hydra.Controller.WarmPool.SQLite
