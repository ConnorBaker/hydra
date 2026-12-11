import Hydra.Controller.ParallelEvaluation
import Hydra.Evaluator.Grpc
import Hydra.Evaluator.Grpc.Start

namespace Hydra.Controller.ParallelEvaluation

/-- Use bounded native gRPC calls at the authorized evaluator and journal endpoint. -/
def Calls.grpc (endpoint : Hydra.Evaluator.Grpc.Endpoint) : Calls Hydra.Evaluator.Grpc.Start.Error where
  start := Hydra.Evaluator.Grpc.Start.startBoundOn endpoint
  reader := Hydra.Evaluator.Grpc.reader endpoint
  maxPageReports := some Hydra.Evaluator.Grpc.maxPageReports

end Hydra.Controller.ParallelEvaluation
