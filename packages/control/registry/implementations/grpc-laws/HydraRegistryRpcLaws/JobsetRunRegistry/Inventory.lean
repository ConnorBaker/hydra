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
public import HydraFoundationProof.WP

/-! One Inventory call on the native registry listener. A complete snapshot
is a provider premise. Distinct rows alone cannot establish completeness. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Inventory

open Hydra.Protocol.JobsetRegistryRead
open Hydra.Transport.Grpc.Routes (lookup Unique)
open Hydra.Transport.Grpc (AddressResolver)
open Hydra.Controller.JobsetRunRegistry.Grpc
open Hydra.WP

local notation "Rows" => Array (ByteArray × Run ByteArray ByteArray)
local notation "View" => Snapshot ByteArray ByteArray ByteArray ByteArray

/-- The registry executable registers the five application methods after health. -/
public def listener (authority : ByteArray) (registry : ByteRegistry) :=
  Grpc.listener authority registry

/-- The buffered callback installed for Inventory. -/
public def callback (authority : ByteArray) (registry : ByteRegistry) :=
  Grpc.methodCallback authority registry .inventory

public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Unique (listener authority registry) ∧
      lookup (listener authority registry) "/hydra.registry.v1.JobsetRunRegistry/Inventory" =
        some (.clientStream (callback authority registry)) :=
  ⟨Grpc.listener_unique authority registry, Grpc.listener_lookup authority registry .inventory⟩

public def request (authority scope : ByteArray) := encodeCommand authority scope Grpc.Command.inventory

variable {authority scope body : ByteArray} {registry : ByteRegistry}
  {s t : World} {rows : Rows}

/-- Only the method path distinguishes Latest from Inventory at the request body. -/
public theorem latest_same_body (authority scope : ByteArray) :
    request authority scope = encodeCommand authority scope Grpc.Command.latest := by
  simp [request, encodeCommand]

/-- The listener admits the exact encoded query for this identity. -/
public def Admitted (authority scope : ByteArray) : Prop :=
  AdmittedCommand authority (request authority scope) scope .inventory .inventory

public theorem invoked {u v : World}
    (admitted : Admitted authority scope)
    (sent : callback authority registry #[request authority scope] u = .ok (body, .ok) v) :
    ∃ found, registry.inventory scope u = .ok found v ∧
      encodeReply authority scope Grpc.Result.observed found = .ok body :=
  Grpc.callback_read_ok admitted (act := registry.inventory scope) (f := id) rfl sent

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

/-- Pair the designated invocation with this client's receive action.
Only the successful encoding used by this invocation must decode faithfully.
Delivery, including selection of this listener and method, remains external. -/
public structure Exchange (authority scope : ByteArray) (registry : ByteRegistry)
    (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s t : World) : Prop where
  /-- The encoded request is admitted as an Inventory query for `authority` and `scope`. -/
  admitted : Admitted authority scope
  /-- The callback and client receive share one body with faithful reply decoding. -/
  transferred : ∃ body,
    callback authority registry #[request authority scope] u = .ok (body, .ok) v ∧
    receive authority endpoint resolve scope Grpc.Command.inventory s = .ok body t ∧
    ∀ found, registry.inventory scope u = .ok found v →
      encodeReply authority scope Grpc.Result.observed found = .ok body →
      ObservedRows authority scope body found

/-- One provider cut fixes membership and multiplicity, leaving presentation
order to the registry. No other read has to share this cut. -/
public def Complete (registry : ByteRegistry) (scope : ByteArray) (u v : World) (view : View) : Prop :=
  ∀ found, registry.inventory scope u = .ok found v → found.toList.Perm (view.rows scope)

variable {u v : World} {view : View}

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
  have unique := (snapshot_distinct (presented view scope found perm) scope 0 0).1
  have dist : Grpc.distinct found = true := by
    simpa only [observe, presented, ite_true] using unique
  have obs := Grpc.observed_of_receive received (codec found port encoded)
  refine ⟨found, port, ?_, perm⟩
  change (Grpc.observed (call authority endpoint resolve scope Grpc.Command.inventory) >>= checkBatch) s = _
  refine EIO.bind_ok_iff.mpr ⟨found, t, obs, ?_⟩
  simp only [checkBatch, dist, ite_true]
  exact EIO.pure_eq _ _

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
