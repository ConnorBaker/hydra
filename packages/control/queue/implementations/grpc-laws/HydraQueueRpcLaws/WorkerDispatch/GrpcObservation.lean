module

public import HydraWorkerServer.Grpc
public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraQueueLaws.WorkerDispatch.Projected
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
public import HydraWorkerServerLaws.Grpc

/-! Native endpoints of the observation projection. Matching a successful
unary call to a particular server invocation requires transport evidence. -/

namespace Hydra.Controller.WorkerDispatch.GrpcObservation

open Hydra.Agent.Control (DispatchHandle Snapshot)
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Controller.NamedRealizationConsumer (Identity)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {call : String → String → ByteArray → IO _root_.Grpc.CallResult}
    {h : DispatchHandle} {snap : Snapshot} {s t : Token}
    {id : Identity} {activation : String} {allowed : UInt64}
    {worker : Worker UInt64 UInt64 String Hydra.Store.Realization.Bundle Decision}

/-- A native server observation supplies the worker phase and invocation
required by the projection when the activated route check is supplied. -/
public theorem matched_interpreter
    (permitted : Hydra.Agent.ReservationScope.permitsWorker worker.ledgerIdentity
      (some id.history) (some activation) allowed h.dispatch.claimant id.scope = true)
    (result : Hydra.Agent.Grpc.Interpreted worker h snap s t) :
    Projected.Matched worker id h snap activation allowed s t := by
  obtain ⟨observed, read, phase, _⟩ := Hydra.Agent.Grpc.interpreted_observation result
  exact ⟨permitted, observed, read, phase⟩

/-- Supply the delivery premise of `Projected.advance_projection` by relating
the native client and interpreter results. The relation may record which
server invocation accounts for each client observation. No such relation is
inferred from repeated identical replies. -/
public theorem paired (linked : Token → Token → Token → Token → Prop)
    (native : ∀ u v, Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ id.scope u =
        .ok (.ok (.observation (some snap))) v →
      ∃ a b, linked u v a b ∧
        Hydra.Agent.ReservationScope.permitsWorker worker.ledgerIdentity
          (some id.history) (some activation) allowed h.dispatch.claimant id.scope = true ∧
        Hydra.Agent.Grpc.Interpreted worker h snap a b) :
    ∀ u v, ((ScopedTransport.viaGrpc call).send id.scope h .observe).toIO u =
        .ok (.ok (.observation (some snap))) v →
      ∃ a b, linked u v a b ∧ Projected.Matched worker id h snap activation allowed a b := by
  intro u v sent
  obtain ⟨a, b, corresponding, permitted, result⟩ := native u v (via_observation sent)
  exact ⟨a, b, corresponding, matched_interpreter permitted result⟩

end Hydra.Controller.WorkerDispatch.GrpcObservation
