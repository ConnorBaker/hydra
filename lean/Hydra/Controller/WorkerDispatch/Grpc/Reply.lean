import Batteries.Tactic.OpenPrivate
import Hydra.Controller.WorkerDispatch.Grpc
import Hydra.Transport.Grpc.Reply

namespace Hydra.Controller.WorkerDispatch.Client

open private Hydra.Agent.Grpc.encodeRequest Hydra.Agent.Grpc.decodeRequest Hydra.Agent.Grpc.decodeReply
  Hydra.Agent.Grpc.serviceName Hydra.Agent.Grpc.methodName from Hydra.Agent.Grpc
open Hydra.Agent.Control (DispatchHandle Command Reply)
open Hydra.Agent.Grpc (decodeRequest encodeRequest decodeReply serviceName methodName)
open Hydra.Transport.Grpc (unaryResult Decoded unaryResult_answered)
open Hydra.Protocol.AuthorityCall (Answered Value)

private abbrev Token := ST.Internal.Void IO.RealWorld
private abbrev Call := String → String → ByteArray → IO _root_.Grpc.CallResult

/-- The worker reply checker accepts this payload for the issued command,
scope and exact dispatch. -/
def Accepts (scope : String) (reply : Reply) (request : Agent.Grpc.Request) (body : ByteArray) : Prop :=
  decodeReply request body scope = .ok reply

variable {scope : String} {call : Call} {handle : DispatchHandle}
  {command : Command} {reply : Reply} {s t : Token}

private theorem call_ok {request : Agent.Grpc.Request}
    (run : Agent.Grpc.callVia call request scope s = .ok (.ok reply) t) :
    ∃ result, call serviceName methodName (encodeRequest request scope) s = .ok result t ∧
      result.status.code = .ok ∧ Accepts scope reply request result.message := by
  simp only [Agent.Grpc.callVia] at run
  cases hreq : decodeRequest (encodeRequest request scope) <;> rw [hreq] at run <;> [cases run; skip]
  obtain ⟨v, u, returned, more⟩ := EST.bind_ok.mp run
  let action := call serviceName methodName (encodeRequest request scope)
  change (BaseIO.toEIO (EIO.toBaseIO action)) s = _ at returned
  unfold BaseIO.toEIO EIO.toBaseIO at returned
  cases h : action s with
  | error =>
    rw [h] at returned
    cases returned
    cases more
  | ok result =>
    rw [h] at returned
    cases returned
    simp only at more
    split at more <;> [skip; cases more]
    next good =>
      split at more <;> [skip; cases more]
      cases decoded : decodeReply request result.message scope with
      | error => rw [decoded] at more; cases more
      | ok answer =>
        rw [decoded] at more
        cases more
        exact ⟨result, h, (Transport.Grpc.status_ok_iff _).mp good, decoded⟩

private theorem base_apply {α β : Type} (act : IO α) (f : Except IO.Error α → BaseIO β) :
    (act.toBaseIO >>= f) s = match act s with
      | .ok a u => f (.ok a) u
      | .error e u => f (.error e) u := by
  change ST.bind act.toBaseIO f s = _
  unfold ST.bind EIO.toBaseIO
  cases act s <;> rfl

private theorem client_ok
    (run : (viaGrpc call scope).send handle command s = ⟨.ok reply, t⟩) :
    Agent.Grpc.callVia call ⟨handle, command⟩ scope s = .ok (.ok reply) t := by
  simp only [viaGrpc, base_apply] at run
  cases h : Agent.Grpc.callVia call ⟨handle, command⟩ scope s with
  | error => rw [h] at run; cases run
  | ok result =>
    rw [h] at run
    cases result <;> cases run
    rfl

/-- An accepted worker result fixes the callback invocation and its decoded
reply. For every complete response explaining this result the exchange uses
the client's reply checks. Physical attribution is a transport obligation. -/
theorem viaGrpc_answered
    (run : (viaGrpc call scope).send handle command s = ⟨.ok reply, t⟩) :
    let request : Agent.Grpc.Request := ⟨handle, command⟩
    ∃ result, call serviceName methodName (encodeRequest request scope) s = .ok result t ∧
      result.status.code = .ok ∧ Accepts scope reply request result.message ∧
      ∀ response limit u v, unaryResult limit response u = .ok result v →
        ∀ old : Value Agent.Grpc.Request ByteArray, ∃ payload, Decoded limit response payload u v ∧
          Answered (Accepts scope reply) request old [payload] result.message := by
  obtain ⟨result, called, good, accepted⟩ := call_ok (client_ok run)
  refine ⟨result, called, good, accepted, ?_⟩
  intro response limit u v read old
  exact (unaryResult_answered _ _ old read good).mpr accepted

end Hydra.Controller.WorkerDispatch.Client
