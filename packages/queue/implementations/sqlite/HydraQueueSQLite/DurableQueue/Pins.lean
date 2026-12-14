module

public import HydraQueueSQLite.DurableQueue.Config
public import HydraQueueSQLite.DurableQueue.Pins.Core
import all HydraQueueSQLite.DurableQueue.Pins.Core
import HydraCompletionSQLite.ResourceReserved
import HydraSqlSQLite.Client
import Lean.Data.Json

namespace Hydra.Controller.DurableQueue.Pins

open Hydra.Completion Lean

/-- Read the initialized named queue's retained identity using two
read-only SQLite connections. This does not run a reconciliation pass. -/
public def read (config : Config) : IO Hydra.Agent.ReservationIdentity := do
  let some limits := config.resourceLimits
    | throw (IO.userError "named-pins requires a named capacity queue")
  IO.ofExcept (ResourceReservedSQLite.validateLimits config.pool limits)
  let some sqlite ← (match config.sqlite with
    | some path => pure (some path)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "configure sqlite or set HYDRA_SCHEDULER_SQLITE")
  unless [sqlite, config.registrations, config.ledger].all
      (fun path => path.isAbsolute && !path.toString.contains '\x00') do
    throw (IO.userError "expected absolute SQLite, registrations and ledger paths")
  let registrations ← Sql.readOnlySQLite sqlite config.registrations source
  let observation ← Sql.readOnlySQLite sqlite config.ledger (← ledger config.pool limits)
  let some identity := decode registrations observation
    | throw (IO.userError "uninitialized or inconsistent named queue, limits or registration history")
  return identity

/-- Print a single JSON object for operator review. -/
public def runFile (file : System.FilePath) : IO UInt32 := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let identity ← read config
  IO.println (Json.mkObj [("history", toJson identity.history), ("scope", toJson identity.scope)]).compress
  return 0

end Hydra.Controller.DurableQueue.Pins
