module

public import HydraDirectoryApi.ExecutorDirectory
import Std.Sync.Mutex

namespace Hydra.Controller.ExecutorDirectory

variable {Route : Type}

/-- An atomic provider for callers sharing one process. Outstanding
comparisons cannot be carried over to a different provider. -/
public def Provider.localMemory (initial : Snapshot Route) : IO (Provider Route) := do
  let state ← Std.Mutex.new initial
  return ⟨state.atomically get, fun id role expected change => state.atomically do
    modifyGet fun current => current.update id role expected change⟩

end Hydra.Controller.ExecutorDirectory
