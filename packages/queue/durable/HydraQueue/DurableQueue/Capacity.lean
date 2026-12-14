module

public import HydraQueue.DurableQueue.Capacity.Placements
public import HydraAdmission.LiveAdmission
import HydraCompletionSQLite.ResourceReserved
import HydraSqlSQLite.Client

/-! A dedicated queue retains either its unit or its named reservation
authority. Its immutable registration evidence supplies the named demands.
Planning reads those demands in the same order as the committed loads. -/

namespace Hydra.Controller.DurableQueue.Capacity

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Binding)

public def Mode.requestsTable : Mode → String
  | .unit _ => "hydra_reserved_requests"
  | .named _ => "hydra_resource_reserved_requests"

private def Mode.name : Mode → String
  | .unit _ => "unit"
  | .named _ => "named"

/-- Validate the accounting configuration before opening either namespace. -/
public def Mode.validate (mode : Mode) (pool : String) : Except String Unit :=
  match mode with
  | .unit slots => do
    unless !pool.trimAscii.isEmpty && slots > 0 && slots < UInt64.size do
      throw "configure a named pool and positive uint64 quota"
  | .named limits => ResourceReservedSQLite.validateLimits pool limits

/-- Claim the dedicated queue ledger for exactly one accounting mode before
opening a grant authority. Existing unit ledgers can retain their mode when
first opened by this version. Two competing modes cannot choose independent
namespaces for an already admitted request. -/
public def Mode.bind (mode : Mode) (sqlite ledger : System.FilePath) : IO Unit := do
  let otherTable := match mode with
    | .unit _ => (Mode.named #[]).requestsTable
    | .named _ => (Mode.unit 1).requestsTable
  let status ← Hydra.Sql.SQLite.query sqlite ledger s!"
    BEGIN IMMEDIATE;
    CREATE TABLE IF NOT EXISTS hydra_queue_capacity_mode (
      singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
      mode TEXT NOT NULL CHECK (mode IN ('unit', 'named'))
    ) STRICT;
    INSERT INTO hydra_queue_capacity_mode (singleton, mode)
    SELECT 1, '{mode.name}'
    WHERE NOT EXISTS (
      SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = '{otherTable}'
    ) ON CONFLICT DO NOTHING;
    SELECT COALESCE((SELECT mode FROM hydra_queue_capacity_mode WHERE singleton = 1), 'mismatch');
    COMMIT;"
  unless status == mode.name do
    throw (IO.userError "the scheduler ledger belongs to a different capacity mode")

/-- Read the live named limits and align each frozen exact descriptor's
charges to those names. An omitted declaration of a configured dimension has
zero charge. The reservation writer checks these named charges at commit. -/
public def observeNamed (store : ResourceReservation.Store) : IO (LiveAdmission.CapacityView String) := do
  let resources := (← store.capacity).map fun load => ⟨load.name, load.limit, load.held⟩
  return ⟨resources, fun descriptor => do
    let binding ← Binding.decode descriptor
    return resources.map fun resource =>
      (binding.demand.find? (·.name == resource.name)).elim 0 (·.units)⟩

end Hydra.Controller.DurableQueue.Capacity
