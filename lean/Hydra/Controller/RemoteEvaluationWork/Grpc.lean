import Hydra.Controller.RemoteEvaluationWork
import Hydra.Evaluator.Grpc.Start
import Hydra.Evaluator.Grpc

namespace Hydra.Controller.RemoteEvaluationWork

/-- Serve the admitted caller through the attributed Start and report-page
RPCs on the same provisioned journal authority. Each call has its own socket
and deadline, so report pulls and Start can run independently. -/
def Endpoint.grpc (authority : String) (claimant : UInt64) (transport : Hydra.Evaluator.Grpc.Endpoint) :
    Endpoint Hydra.Evaluator.Grpc.Start.Error where
  authority := authority
  claimant := claimant
  start := Hydra.Evaluator.Grpc.Start.startAttributedOn transport
  reader := Hydra.Evaluator.Grpc.reader transport

end Hydra.Controller.RemoteEvaluationWork
