module

public import HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
public import HydraFoundationProof.WP

/-! Latest at the installed trigger listener. The method selects the last row.
Pair the invocation and response separately from the provider's history. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest

open Hydra.Transport.Grpc (AddressResolver)
open Hydra.Controller.JobsetRunRegistry.Grpc
open Hydra.WP

local notation "Answer" => Option (ByteArray × Run ByteArray ByteArray)

public def callback (authority : ByteArray) (registry : ByteRegistry) :=
  Grpc.methodCallback authority registry .latest

public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Hydra.Transport.Grpc.Routes.lookup (Inventory.listener authority registry)
      "/hydra.registry.v1.JobsetRunRegistry/Latest" = some (.clientStream (callback authority registry)) :=
  Grpc.listener_lookup authority registry .latest

public def request (authority scope : ByteArray) :=
  encodeCommand authority scope Grpc.Command.latest

public def Admitted (authority scope : ByteArray) : Prop :=
  AdmittedCommand authority (request authority scope) scope .latest .latest

public def entries (answer : Answer) := answer.toArray

public def response (authority scope : ByteArray) (answer : Answer) :=
  encodeReply authority scope Grpc.Result.observed (entries answer)

variable {authority scope body : ByteArray} {registry : ByteRegistry}
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : World}

public theorem invoked
    (valid : Admitted authority scope)
    (sent : callback authority registry #[request authority scope] u = .ok (body, .ok) v) :
    ∃ result, registry.latest scope u = .ok result v ∧
      response authority scope result = .ok body :=
  Grpc.callback_read_ok valid (act := registry.latest scope) (f := entries) rfl sent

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
  exact ⟨result, port, Grpc.single_of_receive received (codec result port encoded)⟩

end Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest
