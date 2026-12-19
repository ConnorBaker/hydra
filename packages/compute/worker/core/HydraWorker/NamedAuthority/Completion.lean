module

public import HydraWorker.NamedAuthority.Worker
public import HydraWorker.ExecutionAuthority.Completion
import all HydraWorker.NamedAuthority.Worker
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion

/-! Attribute a returned guarded receipt to the original remote dispatch. -/

namespace Hydra.Agent.NamedAuthority

open Hydra.Agent.ExecutionAuthority Hydra.Completion

open Hydra.Agent.Control (DispatchHandle)

/-- A direct worker uses this exact journal and has no managed claim path. -/
public def UsesJournal (worker : Worker UInt64 UInt64 String Output)
    (route : Route) (call : Call) (source : ClaimSource) : Prop :=
  worker.launches = some (route.journal call source) ∧ worker.managed = none

end Hydra.Agent.NamedAuthority
