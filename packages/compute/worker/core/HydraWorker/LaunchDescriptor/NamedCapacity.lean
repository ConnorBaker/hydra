module

public import HydraWorker.LaunchDescriptor.Core
public import HydraCompletionApi.ResourceReservation.Json

/-! Interpret a named reservation's work at the execution adapter. The
outer descriptor stays unchanged in grants and worker control messages. -/

namespace Hydra.Agent.LaunchDescriptor.NamedCapacity

open Hydra.Completion.ResourceReservation (Binding)

/-- Recover the original launch descriptor and its required exact selection. -/
@[expose] public def interpret (descriptor : String) : Except String (String × Expected) := do
  let binding ← Binding.decode descriptor
  let .exact expected ← decode binding.work
    | throw "named realization requires an exact launch descriptor"
  return (binding.work, expected)

end Hydra.Agent.LaunchDescriptor.NamedCapacity
