module

public import HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
public import HydraFoundationProof.WP

/-! Latest at the installed trigger listener. The method selects the last row.
Pair the invocation and response separately from the provider's history. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest

open Hydra.Transport.Grpc (AddressResolver oneRequest)
open Hydra.Controller.JobsetRunRegistry.Grpc
open Hydra.WP

local notation "Answer" => Option (ByteArray × Run ByteArray ByteArray)

public def callback (authority : ByteArray) (registry : ByteRegistry) :=
  oneRequest (handle authority registry Grpc.Method.latest)

public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Hydra.Transport.Grpc.Routes.lookup (Inventory.listener authority registry)
      "/hydra.registry.v1.JobsetRunRegistry/Latest" = some (.clientStream (callback authority registry)) := by
  exact rfl

public def request (authority scope : ByteArray) :=
  encodeCommand authority scope Grpc.Command.latest

public def Admitted (authority scope : ByteArray) : Prop :=
  (request authority scope).size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
  Grpc.Method.decode Grpc.Method.latest (request authority scope) =
    .ok (authority, scope, Grpc.Command.latest)

public def entries (answer : Answer) := answer.toArray

public def response (authority scope : ByteArray) (answer : Answer) :=
  encodeReply authority scope Grpc.Result.observed (entries answer)

variable {authority scope body : ByteArray} {registry : ByteRegistry}
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : World}

public theorem invoked
    (valid : Admitted authority scope)
    (sent : callback authority registry #[request authority scope] u = .ok (body, .ok) v) :
    ∃ result, registry.latest scope u = .ok result v ∧
      response authority scope result = .ok body := by
  obtain ⟨size, named, decoded⟩ := valid
  simp only [callback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size,
    ite_false, decoded, named, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true,
    execute, EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq] at sent
  cases port : registry.latest scope u with
  | error e w =>
    rw [EIO.bind_of_error _ port] at sent
    dsimp only at sent
    cases (EIO.pure_ok sent).1
  | ok result w =>
    rw [EIO.bind_of_ok _ port, EIO.pure_eq] at sent
    dsimp only at sent
    cases encoded : encodeReply authority scope Grpc.Result.observed result.toArray <;>
      rw [encoded] at sent
    · dsimp only at sent; cases (EIO.pure_ok sent).1
    · dsimp only at sent
      obtain ⟨heq, rfl⟩ := EIO.pure_ok sent
      cases heq
      exact ⟨_, rfl, encoded⟩

/-- Supply the actual invocation and receive at their own IO boundaries.
These equalities cannot establish physical delivery, authentication,
or the order of this receive relative to any commit. -/
public structure Exchange (authority scope : ByteArray) (registry : ByteRegistry)
    (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s t : World) : Prop where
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
public theorem Exchange.client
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
    refine EIO.bind_ok_iff.mpr ⟨(Grpc.Result.observed, entries result), t, ?_, EIO.pure_eq _ _⟩
    unfold call
    refine EIO.bind_ok_iff.mpr ⟨body, t, received, ?_⟩
    rw [decoded, IO.ofExcept_ok_eq]
    exact EIO.pure_eq _ _
  refine ⟨result, port, ?_⟩
  change single (call authority endpoint resolve scope Grpc.Command.latest) s = _
  delta single
  refine EIO.bind_ok_iff.mpr ⟨_, _, read, ?_⟩
  cases result
  · rw [show entries none = #[] by simp [entries]]; exact EIO.pure_eq _ _
  · rename_i row
    rw [show entries (some row) = #[row] by simp [entries]]; exact EIO.pure_eq _ _

end Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest
