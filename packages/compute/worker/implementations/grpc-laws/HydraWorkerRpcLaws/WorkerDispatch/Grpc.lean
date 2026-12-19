module

public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraWorkerRpc.Grpc
public import HydraWorker.WorkerDispatch
import all HydraWorkerRpc.WorkerDispatch.Grpc
import all HydraWorkerRpc.Grpc
import HydraFoundationProof.WP

namespace Hydra.Controller.WorkerDispatch

namespace GrpcObservation

open Hydra.Agent.Control (DispatchHandle Snapshot)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {call : String → String → ByteArray → IO _root_.Grpc.CallResult}
    {h : DispatchHandle} {snap : Snapshot} {s t : Token}

/-- A successful observation by the scoped client has the same handle,
scope, snapshot and IO boundaries at the native unary adapter. -/
public theorem via_observation {scope : String}
    (sent : ((ScopedTransport.viaGrpc call).send scope h .observe).toIO s =
      .ok (.ok (.observation (some snap))) t) :
    Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ scope s =
      .ok (.ok (.observation (some snap))) t := by
  simp only [ScopedTransport.viaGrpc, Client.viaGrpc] at sent
  have hbase := BaseIO.toIO_eq_ok.mp sent
  apply Triple.of_BaseIO hbase
  refine Triple.bind (Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ scope).toBaseIO _
    (fun r u => match r with
      | .ok reply => Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ scope s = .ok reply u
      | .error _ => True) ?_ ?_
  · refine Triple.intro fun w hw => ?_
    rw [hw]
    exact (Spec.toBaseIO_EIO (Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ scope) _ estack⟨⟩).le_wp s (by
      rw [EIO.wp_apply_eq]
      cases hcall : Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ scope s with
      | ok r u => exact rfl
      | error e u => trivial)
  · intro x
    cases x with
    | error cause =>
      exact Triple.pure (Except.error (Hydra.Agent.Control.Failure.unobserved cause) :
          Except Hydra.Agent.Control.Failure Hydra.Agent.Control.Reply)
        fun _ _ hres _ => by cases hres
    | ok reply =>
      exact Triple.pure (reply.mapError failure)
        fun _ hcall hres ht => by
          subst ht
          cases reply with
          | error => cases hres
          | ok r => cases hres; exact hcall

end GrpcObservation

end Hydra.Controller.WorkerDispatch
