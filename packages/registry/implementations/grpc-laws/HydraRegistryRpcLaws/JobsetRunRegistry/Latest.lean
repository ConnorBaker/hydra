import HydraRegistryRpcLaws.JobsetRunRegistry.Inventory

/-! Latest at the installed trigger listener. The method selects the last row.
Pair the invocation and response separately from the provider's history. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest

open Hydra.Transport.Grpc (AddressResolver oneRequest)
open Hydra.Controller.JobsetRunRegistry.Grpc (ByteRegistry ObservedRows)
open private handle execute Grpc.Method.latest Grpc.Command.latest Grpc.Method.decode
  Grpc.Result.observed maxRequestBytes encodeCommand encodeReply receive call decodeReply
  Grpc.observed single from HydraRegistryRpc.JobsetRunRegistry.Grpc

local notation "Answer" => Option (ByteArray × Run ByteArray ByteArray)
local notation "Token" => ST.Internal.Void IO.RealWorld

def callback (authority : ByteArray) (registry : ByteRegistry) :=
  oneRequest (handle authority registry Grpc.Method.latest)

theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Hydra.Transport.Grpc.Routes.lookup (Inventory.listener authority registry)
      "/hydra.registry.v1.JobsetRunRegistry/Latest" = some (.clientStream (callback authority registry)) := by
  exact rfl

def request (authority scope : ByteArray) :=
  encodeCommand authority scope Grpc.Command.latest

def Admitted (authority scope : ByteArray) : Prop :=
  (request authority scope).size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
  Grpc.Method.decode Grpc.Method.latest (request authority scope) =
    .ok (authority, scope, Grpc.Command.latest)

def entries (answer : Answer) := answer.toArray

def response (authority scope : ByteArray) (answer : Answer) :=
  encodeReply authority scope Grpc.Result.observed (entries answer)

variable {authority scope body : ByteArray} {registry : ByteRegistry}
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : Token}

theorem invoked
    (valid : Admitted authority scope)
    (sent : callback authority registry #[request authority scope] u = .ok (body, .ok) v) :
    ∃ result, registry.latest scope u = .ok result v ∧
      response authority scope result = .ok body := by
  obtain ⟨size, named, decoded⟩ := valid
  simp only [callback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size,
    ite_false, decoded, named, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true] at sent
  have liftBind {α β} (x : BaseIO α) (k : α → IO β) :
      (liftM x >>= k) u = k (x u).val (x u).state := rfl
  simp only [execute, liftBind, EIO.toBaseIO] at sent
  erw [EST.bind_apply] at sent
  cases port : registry.latest scope u with
  | error e w => rw [port] at sent; cases sent
  | ok result w =>
    rw [port] at sent
    have runPure {α} (a : α) (z : Token) : (pure a : IO α) z = .ok a z := rfl
    simp only [runPure] at sent
    cases encoded : encodeReply authority scope Grpc.Result.observed result.toArray <;>
      rw [encoded] at sent <;> cases sent
    exact ⟨_, rfl, encoded⟩

/-- Supply the actual invocation and receive at their own IO boundaries.
These equalities cannot establish physical delivery, authentication,
or the order of this receive relative to any commit. -/
structure Exchange (authority scope : ByteArray) (registry : ByteRegistry)
    (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s t : Token) : Prop where
  /-- The request decodes as Latest on exactly this authority and scope. -/
  valid : Admitted authority scope
  /-- The designated invocation and receive share a successful response body.
  The actual encoded reply must decode to the rows of this call. -/
  transferred : ∃ body,
    callback authority registry #[request authority scope] u = .ok (body, .ok) v ∧
    receive authority endpoint resolve scope Grpc.Command.latest s = .ok body t ∧
    ∀ result, registry.latest scope u = .ok result v →
      response authority scope result = .ok body →
      ObservedRows authority scope body (entries result)

/-- Recover the exact result of this provider invocation, including absence.
Only the codec round trip for its actual response is needed. -/
theorem Exchange.client
    (exchange : Exchange authority scope registry endpoint resolve u v s t) :
    ∃ result, registry.latest scope u = .ok result v ∧
      (Grpc.client authority endpoint resolve).latest scope s = .ok result t := by
  obtain ⟨body, sent, received, codec⟩ := exchange.transferred
  obtain ⟨result, port, encoded⟩ := invoked exchange.valid sent
  have decoded := codec result port encoded
  unfold ObservedRows at decoded
  have read : Grpc.observed (call authority endpoint resolve scope Grpc.Command.latest) s =
      .ok (entries result) t := by
    unfold Grpc.observed
    refine EST.bind_ok.mpr ⟨(Grpc.Result.observed, entries result), t, ?_, rfl⟩
    unfold call
    refine EST.bind_ok.mpr ⟨body, t, received, ?_⟩
    rw [decoded]
    rfl
  refine ⟨result, port, ?_⟩
  change single (call authority endpoint resolve scope Grpc.Command.latest) s = _
  delta single
  refine EST.bind_ok.mpr ⟨_, _, read, ?_⟩
  cases result
  · rw [show entries none = #[] by simp [entries]]; rfl
  · rename_i row
    rw [show entries (some row) = #[row] by simp [entries]]; rfl

end Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest
