module

public import HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import HydraFoundationProof.WP

/-! Latest at the installed trigger listener. The method selects the last row.
Pair the invocation and response separately from the provider's history. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest

open Hydra.Transport.Grpc (AddressResolver oneRequest)
open Hydra.Controller.JobsetRunRegistry.Grpc

local notation "Answer" => Option (ByteArray × Run ByteArray ByteArray)
local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_refl {ε α : Type} (a : α) (s : Hydra.WP.World) :
    (Pure.pure a : EIO ε α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals assumption

private theorem io_ofExcept_ok_refl {α : Type} (a : α) (s : Hydra.WP.World) :
    IO.ofExcept (.ok a : Except String α) s = .ok a s := by
  apply Hydra.WP.Triple.ok_of
  vcgen
  all_goals grind

private theorem eio_toBaseIO_bind {ε α β : Type} (x : EIO ε α) (k : Except ε α → IO β) (u : Token) :
    (liftM (m := BaseIO) x.toBaseIO >>= k) u =
      match x u with
      | .ok a w => k (.ok a) w
      | .error e w => k (.error e) w := by
  have hlift : ∀ {γ : Type} (b : BaseIO γ) (s : Hydra.WP.World),
      (liftM (m := BaseIO) b : IO γ) s = .ok (b s).val (b s).state := by
    intro γ b s
    apply Hydra.WP.Triple.ok_of
    vcgen
    all_goals (cases hbs : b s; simp_all)
  rw [Hydra.WP.EIO.bind_of_ok k (hlift x.toBaseIO u)]
  cases hx : x u with
  | ok a w => rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr hx]
  | error e w => rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr hx]

end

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
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : Token}

public theorem invoked
    (valid : Admitted authority scope)
    (sent : callback authority registry #[request authority scope] u = .ok (body, .ok) v) :
    ∃ result, registry.latest scope u = .ok result v ∧
      response authority scope result = .ok body := by
  obtain ⟨size, named, decoded⟩ := valid
  simp only [callback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size,
    ite_false, decoded, named, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true] at sent
  simp only [execute, eio_toBaseIO_bind] at sent
  cases port : registry.latest scope u with
  | error e w =>
    rw [Hydra.WP.EIO.bind_of_error _ port] at sent
    dsimp only at sent
    cases (eio_pure_ok sent).1
  | ok result w =>
    rw [Hydra.WP.EIO.bind_of_ok _ port, eio_pure_refl] at sent
    dsimp only at sent
    cases encoded : encodeReply authority scope Grpc.Result.observed result.toArray <;>
      rw [encoded] at sent
    · dsimp only at sent; cases (eio_pure_ok sent).1
    · dsimp only at sent
      obtain ⟨heq, rfl⟩ := eio_pure_ok sent
      cases heq
      exact ⟨_, rfl, encoded⟩

/-- Supply the actual invocation and receive at their own IO boundaries.
These equalities cannot establish physical delivery, authentication,
or the order of this receive relative to any commit. -/
public structure Exchange (authority scope : ByteArray) (registry : ByteRegistry)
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
    refine io_bind_ok.mpr ⟨(Grpc.Result.observed, entries result), t, ?_, eio_pure_refl _ _⟩
    unfold call
    refine io_bind_ok.mpr ⟨body, t, received, ?_⟩
    rw [decoded]
    exact io_ofExcept_ok_refl _ _
  refine ⟨result, port, ?_⟩
  change single (call authority endpoint resolve scope Grpc.Command.latest) s = _
  delta single
  refine io_bind_ok.mpr ⟨_, _, read, ?_⟩
  cases result
  · rw [show entries none = #[] by simp [entries]]; exact eio_pure_refl _ _
  · rename_i row
    rw [show entries (some row) = #[row] by simp [entries]]; exact eio_pure_refl _ _

end Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest
