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
  simp only [ScopedTransport.viaGrpc, Client.viaGrpc] at sent
  have hbase := BaseIO.toIO_eq_ok.mp sent
  rw [BaseIO.bind_eq, EIO.toBaseIO_eq] at hbase
  cases hcall : Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ scope s <;> rw [hcall] at hbase
  · obtain ⟨heq, rfl⟩ := BaseIO.pure_mk_iff.mp hbase
    rename_i reply _
    cases reply <;> cases heq
    rfl
  · cases (BaseIO.pure_mk_iff.mp hbase).1

end GrpcObservation

end Hydra.Controller.WorkerDispatch
