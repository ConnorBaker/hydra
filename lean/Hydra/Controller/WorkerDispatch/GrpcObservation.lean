import Hydra.Controller.WorkerDispatch.Grpc
import Hydra.Controller.WorkerDispatch.Projected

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

/-- A native server observation supplies the worker phase and invocation
required by the projection when the activated route check is supplied. -/
theorem matched_interpreter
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
theorem paired (linked : Token → Token → Token → Token → Prop)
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
