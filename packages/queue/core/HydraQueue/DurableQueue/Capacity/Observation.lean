module

public import HydraAdmission.LiveAdmission
public import HydraCompletionApi.ResourceReservation.Json

namespace Hydra.Controller.DurableQueue.Capacity

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Binding)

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
