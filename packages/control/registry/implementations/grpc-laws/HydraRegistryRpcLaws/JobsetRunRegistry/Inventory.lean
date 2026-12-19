module

public import HydraRegistryRpcLaws.JobsetRunRegistry.Observation
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Routes
import all Grpc.Server
import HydraFoundationProof.WP

/-! One Inventory call on the native registry listener. A complete snapshot
is a provider premise. Distinct rows alone cannot establish completeness. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Inventory

open Hydra.Protocol.JobsetRegistryRead
open Hydra.Transport.Grpc.Routes (lookup Unique)
open Hydra.Transport.Grpc (AddressResolver oneRequest)
open Hydra.Controller.JobsetRunRegistry.Grpc

local notation "Rows" => Array (ByteArray × Run ByteArray ByteArray)
local notation "View" => Snapshot ByteArray ByteArray ByteArray ByteArray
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

/-- The registry executable registers the five application methods after health. -/
public def listener (authority : ByteArray) (registry : ByteRegistry) :=
  Grpc.register (_root_.Grpc.Health.register _root_.Grpc.Server.empty) authority registry

/-- The buffered callback installed for Inventory. -/
public def callback (authority : ByteArray) (registry : ByteRegistry) :=
  oneRequest (handle authority registry Grpc.Method.inventory)

public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Unique (listener authority registry) ∧
      lookup (listener authority registry) "/hydra.registry.v1.JobsetRunRegistry/Inventory" =
        some (.clientStream (callback authority registry)) := by
  refine ⟨?_, rfl⟩
  change ["/grpc.health.v1.Health/Check", "/hydra.registry.v1.JobsetRunRegistry/Register",
    "/hydra.registry.v1.JobsetRunRegistry/Lookup", "/hydra.registry.v1.JobsetRunRegistry/Latest",
    "/hydra.registry.v1.JobsetRunRegistry/Page", "/hydra.registry.v1.JobsetRunRegistry/Inventory"].Nodup
  decide

public def request (authority scope : ByteArray) := encodeCommand authority scope Grpc.Command.inventory

variable {authority scope body : ByteArray} {registry : ByteRegistry}
  {s t : Token} {rows : Rows}

/-- Only the method path distinguishes Latest from Inventory at the request body. -/
public theorem latest_same_body (authority scope : ByteArray) :
    request authority scope = encodeCommand authority scope Grpc.Command.latest := by
  simp [request, encodeCommand]

/-- The listener admits the exact encoded query for this identity. -/
public def Admitted (authority scope : ByteArray) : Prop :=
  (request authority scope).size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
  Grpc.Method.decode Grpc.Method.inventory (request authority scope) =
    .ok (authority, scope, Grpc.Command.inventory)

public theorem invoked {u v : Token}
    (admitted : Admitted authority scope)
    (sent : callback authority registry #[request authority scope] u = .ok (body, .ok) v) :
    ∃ found, registry.inventory scope u = .ok found v ∧
      encodeReply authority scope Grpc.Result.observed found = .ok body := by
  obtain ⟨size, named, decoded⟩ := admitted
  simp only [callback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size,
    ite_false, decoded, named, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true] at sent
  simp only [execute, eio_toBaseIO_bind] at sent
  cases port : registry.inventory scope u with
  | error e w => rw [Hydra.WP.EIO.bind_of_error _ port] at sent; dsimp only at sent; cases (Hydra.WP.EIO.pure_ok sent).1
  | ok answer w =>
    rw [Hydra.WP.EIO.bind_of_ok _ port, eio_pure_refl] at sent
    dsimp only at sent
    cases encoded : encodeReply authority scope Grpc.Result.observed answer <;>
      rw [encoded] at sent
    · simp only [eio_pure_refl] at sent; cases sent
    · simp only [eio_pure_refl] at sent; cases sent
      exact ⟨_, rfl, encoded⟩

variable {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver}

/-- The concrete client sends the Inventory path and the encoded scope,
even though Latest has the same request body. -/
public theorem receive_eq (authority scope : ByteArray) (endpoint : IO Grpc.Endpoint)
    (resolve : AddressResolver) :
    receive authority endpoint resolve scope Grpc.Command.inventory = (do
      let bytes := request authority scope
      unless !authority.isEmpty && bytes.size ≤ maxRequestBytes do
        throw (IO.userError "empty trigger registry authority or oversized request")
      let ep ← endpoint
      ep.withConnectionBefore (← ep.deadline)
        (maxReceivedWireBytes := some maxReceivedWireBytes) (resolve := resolve) fun connection => do
          let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection maxReceivedWireBytes
            "hydra.registry.v1.JobsetRunRegistry" "Inventory" ep.authority bytes
          Hydra.Transport.Grpc.unaryBody "trigger registry" maxReplyBytes response) := by
  unfold receive
  simp only [request, Command.method, Method.name, service,
    Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore_eq]
  rfl

private theorem returned
    (received : receive authority endpoint resolve scope Grpc.Command.inventory s = .ok body t)
    (decoded : ObservedRows authority scope body rows)
    (distinct : Grpc.distinct rows = true) :
    (Grpc.client authority endpoint resolve).inventory scope s = .ok rows t := by
  unfold ObservedRows at decoded
  change (Grpc.observed (call authority endpoint resolve scope Grpc.Command.inventory) >>=
    checkBatch) s = _
  refine io_bind_ok.mpr ⟨rows, t, ?_, ?_⟩
  · unfold Grpc.observed
    refine io_bind_ok.mpr ⟨(Grpc.Result.observed, rows), t, ?_, eio_pure_refl _ _⟩
    unfold call
    refine io_bind_ok.mpr ⟨body, t, received, ?_⟩
    rw [decoded, Hydra.WP.IO.ofExcept_ok_eq]
    exact Hydra.WP.EIO.pure_eq _ _
  · simp only [checkBatch, distinct, ite_true]
    exact eio_pure_refl _ _

/-- Pair the designated invocation with this client's receive action.
Only the successful encoding used by this invocation must decode faithfully.
Delivery, including selection of this listener and method, remains external. -/
public structure Exchange (authority scope : ByteArray) (registry : ByteRegistry)
    (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s t : Token) : Prop where
  admitted : Admitted authority scope
  transferred : ∃ body,
    callback authority registry #[request authority scope] u = .ok (body, .ok) v ∧
    receive authority endpoint resolve scope Grpc.Command.inventory s = .ok body t ∧
    ∀ found, registry.inventory scope u = .ok found v →
      encodeReply authority scope Grpc.Result.observed found = .ok body →
      ObservedRows authority scope body found

/-- One provider cut fixes membership and multiplicity, leaving presentation
order to the registry. No other read has to share this cut. -/
public def Complete (registry : ByteRegistry) (scope : ByteArray) (u v : Token) (view : View) : Prop :=
  ∀ found, registry.inventory scope u = .ok found v → found.toList.Perm (view.rows scope)

variable {u v : Token} {view : View}

/-- Choose the provider's presentation for the queried scope alone. -/
private def presented (view : View) (scope : ByteArray) (rows : Rows)
    (complete : rows.toList.Perm (view.rows scope)) : View where
  rows := view.rows
  positive := view.positive
  ordered := view.ordered
  unique := view.unique
  listing key := if key = scope then rows else view.listing key
  complete key := by
    split
    · subst key; exact complete
    · exact view.complete key

/-- The concrete client returns the very rows of the port read. This
includes successful empty reads, which require an empty retained scope. -/
public theorem Exchange.client
    (exchange : Exchange authority scope registry endpoint resolve u v s t)
    (complete : Complete registry scope u v view) :
    ∃ found, registry.inventory scope u = .ok found v ∧
      (Grpc.client authority endpoint resolve).inventory scope s = .ok found t ∧
      found.toList.Perm (view.rows scope) := by
  obtain ⟨bytes, sent, received, codec⟩ := exchange.transferred
  obtain ⟨found, port, encoded⟩ := invoked exchange.admitted sent
  have perm := complete found port
  refine ⟨found, port, returned received (codec found port encoded) ?_, perm⟩
  have unique := (snapshot_distinct (presented view scope found perm) scope 0 0).1
  simpa only [observe, presented, ite_true] using unique

/-- A successful transfer admits an exchange for the same retained history,
using the order actually returned. Every trigger lookup at that cut agrees. -/
public theorem Exchange.projected
    (exchange : Exchange authority scope registry endpoint resolve u v s t)
    (complete : Complete registry scope u v view)
    (got : (Grpc.client authority endpoint resolve).inventory scope s = .ok rows t) :
    ∃ snapshot : View, snapshot.rows = view.rows ∧
      (∀ trigger run, observe view (.lookup scope trigger) = some run ↔ (trigger, run) ∈ rows) ∧
      ∀ old, let q := Command.inventory (Trigger := ByteArray) scope
        Hydra.Protocol.AuthorityCall.Projected (Accepts snapshot) q old
          [.request q, .response ⟨q, rows⟩] := by
  obtain ⟨_, _, returnedRows, perm⟩ := exchange.client complete
  rw [got] at returnedRows
  cases returnedRows
  let sample := presented view scope rows perm
  have listing : observe sample (.inventory scope) = rows := by
    simp [sample, presented, observe]
  refine ⟨sample, rfl, ?_, ?_⟩
  · intro trigger run
    rw [← listing]
    exact lookup_iff sample scope trigger run
  · intro old q
    rw [Hydra.Protocol.AuthorityCall.projected_iff]
    simp [accepted_iff, q, listing]

/-- A single Latest row always passes the distinctness check. When an
earlier registration is also visible, the paired Inventory cannot return
only that row, regardless of the provider's presentation order. -/
public theorem latest_omits_earlier (last : ByteArray × Run ByteArray ByteArray)
    (latest : observe view (.latest scope) = some last)
    (many : 1 < (view.rows scope).length) :
    Grpc.distinct (observe view (.latest scope)).toArray = true ∧
    (Exchange authority scope registry endpoint resolve u v s t →
      Complete registry scope u v view →
      (Grpc.client authority endpoint resolve).inventory scope s ≠ .ok #[last] t) := by
  constructor
  · simp [latest, Grpc.distinct_iff]
  · intro exchange complete returnedRows
    obtain ⟨_, _, got, perm⟩ := exchange.client complete
    rw [returnedRows] at got
    cases got
    exact (Nat.ne_of_lt many) perm.length_eq

end Hydra.Controller.JobsetRunRegistry.GrpcObservation.Inventory
