module

public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraTransportLaws.Grpc.Reply
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import HydraFoundationProof.WP
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.WorkerDispatch.Grpc
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc
import all HydraTransport.Grpc

namespace Hydra.Controller.WorkerDispatch.Client

open Hydra.Agent.Control (DispatchHandle Command Reply)
open Hydra.Agent.Grpc (decodeRequest encodeRequest decodeReply serviceName methodName checkedReply encodeReply)
open Hydra.Transport.Grpc (unaryResult Decoded unaryResult_answered)
open Hydra.Protocol.AuthorityCall (Answered Value)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem baseio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : BaseIO α) s = ⟨b, t⟩) : a = b ∧ s = t :=
  Triple.of_BaseIO ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem lift_toBaseIO_inv {α : Type} {x : IO α} {r : Except IO.Error α} {s t : Token}
    (h : (liftM x.toBaseIO : IO (Except IO.Error α)) s = .ok r t) :
    match r with
    | .ok a => x s = .ok a t
    | .error e => x s = .error e t := by
  cases r with
  | ok a =>
    have hwp := (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
      (fun r' u => r' = .ok a → u = t → x s = .ok a t) (fun _ _ => True)).le_wp s
      ((Spec.toBaseIO_EIO x (fun r' u => r' = .ok a → u = t → x s = .ok a t) estack⟨⟩).le_wp s
        (by
          rw [EIO.wp_apply_eq]
          cases x s with
          | ok _ _ => intro h1 h2; cases h1; subst h2; rfl
          | error _ _ => intro h1; cases h1))
    rw [EIO.wp_apply_eq] at hwp
    change (MonadLift.monadLift x.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok a) t at h
    rw [h] at hwp
    exact hwp rfl rfl
  | error e =>
    have hwp := (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
      (fun r' u => r' = .error e → u = t → x s = .error e t) (fun _ _ => True)).le_wp s
      ((Spec.toBaseIO_EIO x (fun r' u => r' = .error e → u = t → x s = .error e t) estack⟨⟩).le_wp s
        (by
          rw [EIO.wp_apply_eq]
          cases x s with
          | ok _ _ => intro h1; cases h1
          | error _ _ => intro h1 h2; cases h1; subst h2; rfl))
    rw [EIO.wp_apply_eq] at hwp
    change (MonadLift.monadLift x.toBaseIO : IO (Except IO.Error α)) s = .ok (.error e) t at h
    rw [h] at hwp
    exact hwp rfl rfl

/-- The worker reply checker accepts this payload for the issued command,
scope and exact dispatch. -/
public def Accepts (scope : String) (reply : Reply) (request : Agent.Grpc.Request) (body : ByteArray) : Prop :=
  decodeReply request body scope = .ok reply

/-- Each successful encoding at the registered handler checks against
the original request and reproduces the actual interpreter result. -/
public theorem checked_reply {q : Agent.Grpc.Request} {scope : String} {body : ByteArray}
    {reply : Reply} (ok : checkedReply q reply scope = .ok body) :
    encodeReply q reply scope = .ok body ∧ Accepts scope reply q body := by
  unfold Accepts
  cases encoded : encodeReply q reply scope with
  | error => simp [checkedReply, encoded, bind, Except.bind] at ok
  | ok bytes =>
    cases decoded : decodeReply q bytes scope with
    | error => simp [checkedReply, encoded, decoded, bind, Except.bind] at ok
    | ok actual =>
      by_cases eq : actual = reply
      · subst actual
        simp [checkedReply, encoded, decoded, bind, Except.bind] at ok
        cases ok
        exact ⟨rfl, decoded⟩
      · simp [checkedReply, encoded, decoded, eq, bind, Except.bind] at ok

variable {scope : String} {call : Call} {handle : DispatchHandle}
  {command : Command} {reply : Reply} {s t : Token}

private theorem call_ok {request : Agent.Grpc.Request}
    (run : Agent.Grpc.callVia call request scope s = .ok (.ok reply) t) :
    decodeRequest (encodeRequest request scope) = .ok (request, scope) ∧
    ∃ result, call serviceName methodName (encodeRequest request scope) s = .ok result t ∧
      result.status.code = .ok ∧ Accepts scope reply request result.message := by
  simp only [Agent.Grpc.callVia] at run
  cases hreq : decodeRequest (encodeRequest request scope) <;> rw [hreq] at run <;>
    [cases (eio_pure_ok run).1; skip]
  simp only at run
  split at run <;> [skip; cases (eio_pure_ok run).1]
  refine ⟨by congr 1, ?_⟩
  obtain ⟨v, u, returned, more⟩ := eio_bind_ok run
  have hret := lift_toBaseIO_inv returned
  cases v with
  | error =>
    cases (eio_pure_ok more).1
  | ok result =>
    simp only at more
    split at more <;> [skip; cases (eio_pure_ok more).1]
    next good =>
      split at more <;> [skip; cases (eio_pure_ok more).1]
      cases decoded : decodeReply request result.message scope with
      | error => rw [decoded] at more; cases (eio_pure_ok more).1
      | ok answer =>
        rw [decoded] at more
        obtain ⟨heq, rfl⟩ := eio_pure_ok more
        cases heq
        exact ⟨result, hret, (Transport.Grpc.status_ok_iff _).mp good, decoded⟩

private theorem base_apply {α β : Type} (act : IO α) (f : Except IO.Error α → BaseIO β) :
    (act.toBaseIO >>= f) s = match act s with
      | .ok a u => f (.ok a) u
      | .error e u => f (.error e) u := by
  cases hx : act s with
  | ok a u =>
    cases hres : f (.ok a) u with
    | mk b v =>
      apply Triple.BaseIO_of
      refine Triple.bind act.toBaseIO f (fun r w => r = .ok a ∧ w = u) ?_ ?_
      · refine Triple.intro fun w hw => ?_
        rw [hw]
        exact (Spec.toBaseIO_EIO act (fun r w => r = .ok a ∧ w = u) estack⟨⟩).le_wp s
          (by rw [EIO.wp_apply_eq, hx]; exact ⟨rfl, rfl⟩)
      · intro r
        refine Triple.intro fun w ⟨hr, hw⟩ => ?_
        subst hr hw
        rw [BaseIO.wp_apply_eq, hres]
        exact ⟨rfl, rfl⟩
  | error e u =>
    cases hres : f (.error e) u with
    | mk b v =>
      apply Triple.BaseIO_of
      refine Triple.bind act.toBaseIO f (fun r w => r = .error e ∧ w = u) ?_ ?_
      · refine Triple.intro fun w hw => ?_
        rw [hw]
        exact (Spec.toBaseIO_EIO act (fun r w => r = .error e ∧ w = u) estack⟨⟩).le_wp s
          (by rw [EIO.wp_apply_eq, hx]; exact ⟨rfl, rfl⟩)
      · intro r
        refine Triple.intro fun w ⟨hr, hw⟩ => ?_
        subst hr hw
        rw [BaseIO.wp_apply_eq, hres]
        exact ⟨rfl, rfl⟩

private theorem client_ok
    (run : (viaGrpc call scope).send handle command s = ⟨.ok reply, t⟩) :
    Agent.Grpc.callVia call ⟨handle, command⟩ scope s = .ok (.ok reply) t := by
  simp only [viaGrpc, base_apply] at run
  cases h : Agent.Grpc.callVia call ⟨handle, command⟩ scope s with
  | error => rw [h] at run; cases (baseio_pure_ok run).1
  | ok result =>
    rw [h] at run
    obtain ⟨heq, rfl⟩ := baseio_pure_ok run
    cases result with
    | error => cases heq
    | ok r => cases heq; rfl

/-- Before sending a command the client decoded its generated bytes to
the original dispatch, command (including any evidence) and scope. -/
public theorem viaGrpc_request
    (run : (viaGrpc call scope).send handle command s = ⟨.ok reply, t⟩) :
    let request : Agent.Grpc.Request := ⟨handle, command⟩
    decodeRequest (encodeRequest request scope) = .ok (request, scope) :=
  (call_ok (client_ok run)).1

/-- An accepted worker result fixes the callback invocation and its decoded
reply. For every complete response explaining this result the exchange uses
the client's reply checks. Physical attribution is a transport obligation. -/
public theorem viaGrpc_answered
    (run : (viaGrpc call scope).send handle command s = ⟨.ok reply, t⟩) :
    let request : Agent.Grpc.Request := ⟨handle, command⟩
    ∃ result, call serviceName methodName (encodeRequest request scope) s = .ok result t ∧
      result.status.code = .ok ∧ Accepts scope reply request result.message ∧
      ∀ response limit u v, unaryResult limit response u = .ok result v →
        ∀ old : Value Agent.Grpc.Request ByteArray, ∃ payload, Decoded limit response payload u v ∧
          Answered (Accepts scope reply) request old [payload] result.message := by
  obtain ⟨_, result, called, good, accepted⟩ := call_ok (client_ok run)
  refine ⟨result, called, good, accepted, ?_⟩
  intro response limit u v read old
  exact (unaryResult_answered _ _ old read good).mpr accepted

end Hydra.Controller.WorkerDispatch.Client
