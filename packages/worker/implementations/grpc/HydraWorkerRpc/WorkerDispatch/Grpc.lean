import HydraWorkerRpc.Grpc
import HydraWorker.WorkerDispatch

/-! The native gRPC adapter for the controller's worker control client. -/

namespace Hydra.Controller.WorkerDispatch

private def failure : Hydra.Agent.Grpc.Error → Hydra.Agent.Control.Failure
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

namespace GrpcObservation

open Hydra.Agent.Control (DispatchHandle Snapshot)
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {call : String → String → ByteArray → IO _root_.Grpc.CallResult}
    {h : DispatchHandle} {snap : Snapshot} {s t : Token}

/-- A successful observation by the scoped client has the same handle,
scope, snapshot and IO boundaries at the native unary adapter. -/
theorem via_observation {scope : String}
    (sent : ((ScopedTransport.viaGrpc call).send scope h .observe).toIO s =
      .ok (.ok (.observation (some snap))) t) :
    Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ scope s =
      .ok (.ok (.observation (some snap))) t := by
  have liftBind {α β} (x : BaseIO α) (k : α → BaseIO β) :
      (x >>= k).toIO s = (k (x s).val).toIO (x s).state := rfl
  simp only [ScopedTransport.viaGrpc, Client.viaGrpc] at sent
  rw [liftBind] at sent
  unfold EIO.toBaseIO at sent
  cases res : Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ scope s with
  | error => rw [res] at sent; cases sent
  | ok r u =>
    rw [res] at sent
    cases r with
    | error => cases sent
    | ok reply => cases sent; rfl

end GrpcObservation

end Hydra.Controller.WorkerDispatch
