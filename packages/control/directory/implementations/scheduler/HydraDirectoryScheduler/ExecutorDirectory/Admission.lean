module

public import HydraDirectoryScheduler.ExecutorDirectory.Admission.Config
public import HydraQueue.DurableQueue.PinnedRoutes
public import HydraQueueSQLite.DurableQueue.Pins

/-! Admission uses the consumers' configured destinations. Changing a
directory entry can withhold a grant but cannot reroute execution. The
trusted configuration must be shared with the actual consumers. -/

namespace Hydra.Controller.ExecutorDirectory.Admission

open Lean (Json)

/-- Open only an initialized named queue and its separately provisioned
directory. Read current registrations afresh for every route check. -/
public def openDirectory (json : Json) (config : DurableQueue.Config) : IO DurableQueue.PinnedRoutes := do
  let some path ← IO.ofExcept (psql json) | throw (IO.userError "missing executorDirectory")
  let fixed ← IO.ofExcept (roster json)
  let id ← DurableQueue.Pins.read config
  let provider ← Postgres.openProvider path id
  return ⟨id, observe provider.read id (approves fixed)⟩

end Hydra.Controller.ExecutorDirectory.Admission
