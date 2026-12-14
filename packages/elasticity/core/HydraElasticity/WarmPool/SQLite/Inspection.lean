module

public import HydraElasticity.WarmPool
public import HydraCompletionApi.Reserved
import all HydraWorkerRecoverySQLite.Recovery.WarmSQLite
import HydraWorker.ReservationScope.Core
import HydraSqlSQLite.Client

/-! Observe existing warm gates and demand without obtaining a scaler epoch. -/

namespace Hydra.Controller.WarmPool.SQLite

open Hydra.Completion Hydra.Agent.Recovery.WarmSQLite

-- One statement gives all configured workers the same ledger cut. A
-- disjoint enrollment can advance the global epoch without replacing
-- every worker. Preserve each worker's own epoch.
private def snapshot (history scope : String) (claimants : Array UInt64) : String :=
  let fleet := String.intercalate "," (claimants.toList.zipIdx.map fun (id, i) => s!"({i},'{id}')")
  s!"WITH fleet(pos, id) AS (VALUES {fleet})
    SELECT w.claimant || ':' || s.epoch || ':' || {charged "w.claimant"}
      || ':' || {binding} || ':' || {generationFor "w.claimant"}
    FROM fleet AS f
    JOIN hydra_resource_worker_gate AS w ON w.claimant = f.id
    JOIN hydra_resource_worker_scaler AS s ON s.claimant = w.claimant
    JOIN hydra_resource_worker_scaler AS counter ON counter.claimant = ''
    WHERE EXISTS (SELECT 1 FROM hydra_resource_reserved_lineage
        WHERE singleton = 1 AND identity = X'{history}')
      AND {active scope} AND w.scope = X'{scope}' AND ({gateShape})
      AND typeof(counter.epoch) = 'integer' AND typeof(s.epoch) = 'integer'
      AND s.epoch BETWEEN 1 AND counter.epoch
    ORDER BY f.pos;"

/-- Read the named ledger's active route, per-worker enrollment epochs,
gate bindings and demand in configured order. Require every worker to
be enrolled. This snapshot conveys neither authority nor scaler liveness. -/
public def inspect (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (scope : String) (claimants : Array UInt64) : IO (Array (UInt64 × Nat × Demand)) := do
  unless [sqlite, database].all (fun path => path.isAbsolute && !path.toString.contains '\x00') &&
      lineage.domain == "hydra_resource_reserved" && Agent.ReservationScope.valid lineage.identity &&
      Agent.ReservationScope.valid scope && !claimants.isEmpty && claimants.toList.Nodup do
    throw (IO.userError "expected absolute paths, named history, scope and distinct warm workers")
  let result ← Sql.readOnlySQLite sqlite database (snapshot lineage.identity scope claimants)
  let invalid := IO.userError "missing, inconsistent or unenrolled warm worker in inspected ledger"
  let lines := result.splitOn "\n"
  unless lines.length == claimants.size do throw invalid
  let mut rows := #[]
  for line in lines, claimant in claimants do
    let [who, owner, held, value, count] := line.splitOn ":" | throw invalid
    let some epoch := owner.toNat? | throw invalid
    let some generation := count.toNat? | throw invalid
    unless who == toString claimant && epoch > 0 && (held == "0" || held == "1") do throw invalid
    let demand : Demand := { charged := held == "1", admitted := ← decodeBinding value, generation }
    rows := rows.push (claimant, epoch, demand)
  return rows

end Hydra.Controller.WarmPool.SQLite
