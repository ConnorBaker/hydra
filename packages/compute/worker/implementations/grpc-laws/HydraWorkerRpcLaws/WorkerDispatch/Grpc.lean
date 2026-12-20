module

public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraWorkerRpc.Grpc
public import HydraWorker.WorkerDispatch
import all HydraWorkerRpc.WorkerDispatch.Grpc
import all HydraWorkerRpc.Grpc
public import HydraFoundationProof.WP

namespace Hydra.Controller.WorkerDispatch

namespace GrpcObservation

open Hydra.Agent.Control (DispatchHandle Snapshot)
open Hydra.WP Std.WP

variable {call : String → String → ByteArray → IO _root_.Grpc.CallResult}
    {h : DispatchHandle} {snap : Snapshot} {s t : World}

/-- A successful observation by the scoped client has the same handle,
scope, snapshot and IO boundaries at the native unary adapter. -/
public theorem via_observation {scope : String}
    (sent : ((ScopedTransport.viaGrpc call).send scope h .observe).toIO s =
      .ok (.ok (.observation (some snap))) t) :
    Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ scope s =
      .ok (.ok (.observation (some snap))) t := by
  simp only [ScopedTransport.viaGrpc, Client.viaGrpc, BaseIO.toIO_eq_ok,
    BaseIO.bind_eq, EIO.toBaseIO_eq] at sent
  cases hcall : Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ scope s <;>
    simp_all [BaseIO.pure_mk_iff]

end GrpcObservation

end Hydra.Controller.WorkerDispatch
