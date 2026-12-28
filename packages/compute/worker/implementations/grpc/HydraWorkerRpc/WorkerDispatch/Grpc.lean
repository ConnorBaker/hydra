module

public import HydraWorkerRpc.Grpc
public import HydraWorker.WorkerDispatch

/-! The native gRPC adapter for the controller's worker control client. -/

public section

namespace Hydra.Controller.WorkerDispatch

private def failure : Hydra.Transport.Grpc.CallError → Hydra.Agent.Control.Failure
  | .invalidRequest message => .invalidRequest message
  | .transport cause => .unobserved cause
  | .invalidReply message => .unobserved (IO.userError message)
  | .status status =>
    match status.code with
    | .notFound => .launchRejected
    | .failedPrecondition => .scopeRejected
    | _ => .unobserved (IO.userError s!"gRPC worker call failed: {status.message}")

/-- Send worker commands over native gRPC. The configured worker uses the
two explicit refusal statuses before executing the command. Other call
failures provide no usable observation of its effect. -/
def Client.viaGrpc (call : String → String → ByteArray → IO _root_.Grpc.CallResult)
    (scope : String := "") : Client where
  send handle command := do
    match ← (Hydra.Agent.Grpc.callVia call ⟨handle, command⟩ scope).toBaseIO with
    | .ok reply => return reply.mapError failure
    | .error cause => return .error (.unobserved cause)

/-- The scheduler opens a fresh connection budget for each worker command. -/
def ScopedTransport.endpointCall (endpoint : Hydra.Transport.Grpc.Endpoint)
    (service method : String) (request : ByteArray) : IO _root_.Grpc.CallResult := do
  endpoint.callBefore (← endpoint.deadline) service method request

/-- The ledger supplying a worker command also selects its wire scope. -/
def ScopedTransport.viaGrpc (call : String → String → ByteArray → IO _root_.Grpc.CallResult) :
    ScopedTransport where
  send scope := (Client.viaGrpc call scope).send

/-- Use a caller-owned h2c connection to a worker serving the unscoped protocol. -/
def Client.onChannel (channel : Hydra.Transport.Grpc.UnaryChannel) : Client :=
  Client.viaGrpc channel.call

end Hydra.Controller.WorkerDispatch
