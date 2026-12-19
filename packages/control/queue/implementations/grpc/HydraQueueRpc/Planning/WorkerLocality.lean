module

public import HydraWorkerRpc.Grpc.Footprint.Group
public import HydraQueue.Planning.WorkerLocality.Observation

@[expose] public section

namespace Hydra.Controller.Planning.WorkerLocality.Grpc

open Hydra.Controller.NamedRealizationConsumer (Route)

/-- Same route parameters as the scheduled realization controller. -/
def endpoint (route : Route) : Hydra.Transport.Grpc.Endpoint :=
  ⟨route.host, route.port.toUInt16, route.timeoutMs.getD 5000⟩

/-- The scheduler's observation function including the port guard. -/
def observe : Observe := fun route scope call deadline => do
  unless 0 < route.port && route.port < UInt16.size do return none
  Hydra.Agent.Grpc.Footprint.client (endpoint route) route.claimant scope call deadline

/-- Observe one group through the same pinned worker route. -/
def observeGroup (route : Route) (scope : String) (calls : Array Hydra.Agent.Grpc.Footprint.Call)
    (deadline : Nat) : IO (Option Nat) :=
  if 0 < route.port ∧ route.port < UInt16.size then
    Hydra.Agent.Grpc.Footprint.Group.client (endpoint route) route.claimant scope calls deadline
  else pure none

end Hydra.Controller.Planning.WorkerLocality.Grpc
