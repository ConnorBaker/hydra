import Hydra.Agent.Grpc.Footprint
import Hydra.Controller.Planning.WorkerLocality

namespace Hydra.Controller.Planning.WorkerLocality.Grpc

open Hydra.Controller.NamedRealizationConsumer (Route)

/-- Same route parameters as the scheduled realization controller. -/
def endpoint (route : Route) : Hydra.Transport.Grpc.Endpoint :=
  ⟨route.host, route.port.toUInt16, route.timeoutMs.getD 5000⟩

/-- The scheduler's observation function including the port guard. -/
def observe : Observe := fun route scope call deadline => do
  unless 0 < route.port && route.port < UInt16.size do return none
  Hydra.Agent.Grpc.Footprint.client (endpoint route) route.claimant scope call deadline

end Hydra.Controller.Planning.WorkerLocality.Grpc
