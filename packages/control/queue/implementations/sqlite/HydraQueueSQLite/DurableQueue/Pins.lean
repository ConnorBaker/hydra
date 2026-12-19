module

public import HydraQueueSQLite.DurableQueue.Config
public import HydraQueueSQLite.DurableQueue.Pins.Core
import Lean.Data.Json

namespace Hydra.Controller.DurableQueue.Pins

open Hydra.Completion Lean

/-- Read the initialized named queue's retained identity using two
read-only SQLite connections. This does not run a reconciliation pass. -/
public def read (config : Config) : IO Hydra.Agent.ReservationIdentity := do
  let some limits := config.resourceLimits
    | throw (IO.userError "named-pins requires a named capacity queue")
  let some sqlite ← (match config.sqlite with
    | some path => pure (some path)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "configure sqlite or set HYDRA_SCHEDULER_SQLITE")
  readAt sqlite config.registrations config.ledger config.pool limits

/-- Print a single JSON object for operator review. -/
public def runFile (file : System.FilePath) : IO UInt32 := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let identity ← read config
  IO.println (Json.mkObj [("history", toJson identity.history), ("scope", toJson identity.scope)]).compress
  return 0

end Hydra.Controller.DurableQueue.Pins
