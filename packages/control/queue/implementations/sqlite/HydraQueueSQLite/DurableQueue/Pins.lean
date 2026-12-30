module

public import HydraQueueSQLite.DurableQueue.Config
public import HydraQueueSQLite.DurableQueue.Pins.Core
import all HydraQueueSQLite.DurableQueue.Pins.Core
import HydraAdmissionSQLite.GrantProposalJournal
import Lean.Data.Json

namespace Hydra.Controller.DurableQueue.Pins

open Hydra.Completion Lean

private def inspect (config : Config) : IO (System.FilePath × Hydra.Agent.ReservationIdentity) := do
  let some limits := config.resourceLimits
    | throw (IO.userError "named-pins requires a named capacity queue")
  let sqlite ← resolveSQLite config.sqlite "configure sqlite or set HYDRA_SCHEDULER_SQLITE"
  return (sqlite, ← readAt sqlite config.registrations config.ledger config.pool limits)

/-- Read the initialized named queue's retained identity using two
read-only SQLite connections. This does not run a reconciliation pass. -/
public def read (config : Config) : IO Hydra.Agent.ReservationIdentity :=
  Prod.snd <$> inspect config

-- The caller journal uses the pool as its scope, not the worker activation.
-- Keep the outer descriptor (including demand) exactly as prepared.
private def proposal (sqlite : System.FilePath) (config : Config) (id : Hydra.Agent.ReservationIdentity)
    (key : Key) (operation : UInt64) : IO Json := do
  let call ← SQLiteGrantProposalJournal.readPendingFirst sqlite config.ledger config.pool key operation
    fun pool => s!"EXISTS (SELECT 1 FROM hydra_resource_reserved_scope p
      JOIN hydra_resource_reserved_lineage l USING (singleton)
      JOIN hydra_resource_worker_scope r USING (singleton)
      WHERE p.singleton = 1 AND p.name = {pool}
        AND l.identity = X'{id.history}' AND r.identity = X'{id.scope}')"
  return Json.mkObj [("request", toJson key.request), ("generation", toJson key.generation),
    ("operation", toJson operation), ("claimant", toJson call.request.claimant),
    ("descriptor", toJson call.request.descriptor)]

/-- Print pins and, only on explicit request, one pending caller preparation.
Protected file bindings must span the reads. This is not authorization. -/
public def runFile (file : System.FilePath) (selected : Option (Key × UInt64) := none) : IO UInt32 := do
  let config ← readJsonFile file
  let (sqlite, id) ← inspect config
  let pins := [("history", toJson id.history), ("scope", toJson id.scope)]
  let extra ← selected.mapM fun (key, op) => do
    pure ("calls", Json.arr #[← proposal sqlite config id key op])
  IO.println (Json.mkObj (extra.toList ++ pins)).compress
  return 0

end Hydra.Controller.DurableQueue.Pins
