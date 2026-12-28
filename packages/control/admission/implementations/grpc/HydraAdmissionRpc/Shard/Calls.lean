module

public import HydraEvaluationShards.ParallelEvaluation
public import HydraAdmission.RemoteEvaluationWork
public import HydraEvaluationRpc.Grpc.Start.Client
public import HydraEvaluationRpc.Grpc.Client

open Hydra.Transport.Grpc (CallError)

@[expose] public section

namespace Hydra.Controller.ParallelEvaluation

open Hydra.Evaluator

/-- Bound Start without a separate operation token, for profiles that bind the invocation. -/
def Calls.grpc (endpoint : Grpc.Endpoint) : Calls CallError where
  openJournal := fun request binding => do
    return (← Grpc.Start.startBoundOn endpoint request binding).map .admission
  reader := Grpc.reader endpoint
  maxPageReports := some Grpc.maxPageReports

/-- Keep the selected Start and journal route together for a reusable profile.
A protected route uses its retained authority on both calls. -/
def Calls.attributed (route : RemoteEvaluationWork.Endpoint CallError)
    (operation : ByteArray) : Calls CallError where
  openJournal := fun request binding => do
    return (← route.start request binding operation).map .admission
  reader := route.reader
  maxPageReports := some Grpc.maxPageReports

end Hydra.Controller.ParallelEvaluation
