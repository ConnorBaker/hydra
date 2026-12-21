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

/-! Read-only Inventory, Latest, and Lookup calls on the native registry listener.
A complete snapshot for Inventory is a provider premise; distinct rows alone
cannot establish completeness. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation

open Hydra.Protocol.JobsetRegistryRead
open Hydra.Transport.Grpc.Routes (lookup Unique)
open Hydra.Transport.Grpc (AddressResolver)
open Hydra.Controller.JobsetRunRegistry.Grpc
open Hydra.WP Std.WP

namespace Inventory

local notation "Rows" => Array (ByteArray × Run ByteArray ByteArray)
local notation "View" => Snapshot ByteArray ByteArray ByteArray ByteArray

/-- The registry executable registers the five application methods after health. -/
public def listener (authority : ByteArray) (registry : ByteRegistry) := Grpc.listener authority registry

/-- The buffered callback installed for Inventory. -/
@[expose] public def callback (authority : ByteArray) (registry : ByteRegistry) := Grpc.methodCallback authority registry .inventory

public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Unique (listener authority registry) ∧
      lookup (listener authority registry) "/hydra.registry.v1.JobsetRunRegistry/Inventory" = some (.clientStream (callback authority registry)) :=
  ⟨Grpc.listener_unique authority registry, Grpc.listener_lookup authority registry .inventory⟩

@[expose] public def request (authority scope : ByteArray) := encodeCommand authority scope Grpc.Command.inventory

variable {authority scope body : ByteArray} {registry : ByteRegistry} {s t : World} {rows : Rows}

/-- Only the method path distinguishes Latest from Inventory at the request body. -/
public theorem latest_same_body (authority scope : ByteArray) :
    request authority scope = encodeCommand authority scope Grpc.Command.latest := by simp [request, encodeCommand]

/-- The listener admits the exact encoded query for this identity. -/
@[expose] public def Admitted (authority scope : ByteArray) : Prop :=
  AdmittedCommand authority (request authority scope) scope .inventory .inventory

public theorem invoked {u v : World} (admitted : Admitted authority scope)
    (sent : callback authority registry #[request authority scope] u = .ok (body, .ok) v) :
    ∃ found, registry.inventory scope u = .ok found v ∧ encodeReply authority scope Grpc.Result.observed found = .ok body :=
  Grpc.callback_read_ok admitted (act := registry.inventory scope) (f := id) rfl sent

variable {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver}

/-- The concrete client sends the Inventory path and the encoded scope,
even though Latest has the same request body. -/
public theorem receive_eq (authority scope : ByteArray) (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) :
    receive authority endpoint resolve scope Grpc.Command.inventory = (do
      let bytes := request authority scope
      unless !authority.isEmpty && bytes.size ≤ maxRequestBytes do throw (IO.userError "empty trigger registry authority or oversized request")
      let ep ← endpoint
      ep.withConnectionBefore (← ep.deadline) (maxReceivedWireBytes := some maxReceivedWireBytes) (resolve := resolve) fun connection => do
        let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection maxReceivedWireBytes "hydra.registry.v1.JobsetRunRegistry" "Inventory" ep.authority bytes
        Hydra.Transport.Grpc.unaryBody "trigger registry" maxReplyBytes response) := by
  unfold receive; simp only [request, Command.method, Method.name, service, Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore_eq]; rfl

/-- Pair the designated invocation with this client's receive action.
Only the successful encoding used by this invocation must decode faithfully.
Delivery, including selection of this listener and method, remains external. -/
@[expose] public def Exchange (authority scope : ByteArray) (registry : ByteRegistry)
    (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s t : World) : Prop :=
  ReadExchange authority scope .inventory .inventory (request authority scope)
    (registry.inventory scope) id registry
    (fun body => receive authority endpoint resolve scope Grpc.Command.inventory s = .ok body t) u v

/-- One provider cut fixes membership and multiplicity, leaving presentation
order to the registry. No other read has to share this cut. -/
public def Complete (registry : ByteRegistry) (scope : ByteArray) (u v : World) (view : View) : Prop :=
  ∀ found, registry.inventory scope u = .ok found v → found.toList.Perm (view.rows scope)

variable {u v : World} {view : View}

/-- Choose the provider's presentation for the queried scope alone. -/
private def presented (view : View) (scope : ByteArray) (rows : Rows) (complete : rows.toList.Perm (view.rows scope)) : View where
  rows := view.rows; positive := view.positive; ordered := view.ordered; unique := view.unique
  listing key := if key = scope then rows else view.listing key
  complete key := by split; · subst key; exact complete
                     · exact view.complete key

/-- The concrete client returns the very rows of the port read. This
includes successful empty reads, which require an empty retained scope. -/
public theorem Exchange.client (exchange : Exchange authority scope registry endpoint resolve u v s t)
    (complete : Complete registry scope u v view) :
    ∃ found, registry.inventory scope u = .ok found v ∧ (Grpc.client authority endpoint resolve).inventory scope s = .ok found t ∧ found.toList.Perm (view.rows scope) := by
  obtain ⟨found, _, port, received, decoded⟩ := exchange.read rfl; have perm := complete found port
  have dist : Grpc.distinct found = true := by simpa only [observe, presented, ite_true] using (snapshot_distinct (presented view scope found perm) scope 0 0).1
  refine ⟨found, port, ?_, perm⟩; unfold Grpc.client; dsimp only
  rw [EIO.bind_of_ok _ (Grpc.observed_of_receive received decoded)]; simp [Grpc.checkBatch, dist, EIO.pure_eq]

/-- A successful transfer admits an exchange for the same retained history,
using the order actually returned. Every trigger lookup at that cut agrees. -/
public theorem Exchange.projected (exchange : Exchange authority scope registry endpoint resolve u v s t)
    (complete : Complete registry scope u v view) (got : (Grpc.client authority endpoint resolve).inventory scope s = .ok rows t) :
    ∃ snapshot : View, snapshot.rows = view.rows ∧ (∀ trigger run, observe view (.lookup scope trigger) = some run ↔ (trigger, run) ∈ rows) ∧
      ∀ old, let q := Command.inventory (Trigger := ByteArray) scope
        Hydra.Protocol.AuthorityCall.Projected (Accepts snapshot) q old [.request q, .response ⟨q, rows⟩] := by
  obtain ⟨_, _, returnedRows, perm⟩ := exchange.client complete; rw [got] at returnedRows; cases returnedRows
  let sample := presented view scope rows perm; have listing : observe sample (.inventory scope) = rows := by simp [sample, presented, observe]
  refine ⟨sample, rfl, fun trigger run => by rw [← listing]; exact lookup_iff sample scope trigger run, fun old => ?_⟩
  intro q; rw [Hydra.Protocol.AuthorityCall.projected_iff]; simp [accepted_iff, q, listing]

/-- A single Latest row always passes the distinctness check. When an
earlier registration is also visible, the paired Inventory cannot return
only that row, regardless of the provider's presentation order. -/
public theorem latest_omits_earlier (last : ByteArray × Run ByteArray ByteArray) (latest : observe view (.latest scope) = some last)
    (many : 1 < (view.rows scope).length) :
    Grpc.distinct (observe view (.latest scope)).toArray = true ∧
    (Exchange authority scope registry endpoint resolve u v s t → Complete registry scope u v view →
      (Grpc.client authority endpoint resolve).inventory scope s ≠ .ok #[last] t) := by
  refine ⟨by simp [latest, Grpc.distinct_iff], fun exchange complete returnedRows => ?_⟩
  obtain ⟨_, _, got, perm⟩ := exchange.client complete; rw [returnedRows] at got; cases got; exact (Nat.ne_of_lt many) perm.length_eq

end Inventory

namespace Latest

local notation "Answer" => Option (ByteArray × Run ByteArray ByteArray)

@[expose] public def callback (authority : ByteArray) (registry : ByteRegistry) := Grpc.methodCallback authority registry .latest

public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    lookup (Inventory.listener authority registry) "/hydra.registry.v1.JobsetRunRegistry/Latest" = some (.clientStream (callback authority registry)) :=
  Grpc.listener_lookup authority registry .latest

@[expose] public def request (authority scope : ByteArray) := encodeCommand authority scope Grpc.Command.latest
@[expose] public def Admitted (authority scope : ByteArray) : Prop := AdmittedCommand authority (request authority scope) scope .latest .latest
public def entries (answer : Answer) := answer.toArray
public def response (authority scope : ByteArray) (answer : Answer) := encodeReply authority scope Grpc.Result.observed (entries answer)

variable {authority scope body : ByteArray} {registry : ByteRegistry} {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : World}

public theorem invoked (valid : Admitted authority scope) (sent : callback authority registry #[request authority scope] u = .ok (body, .ok) v) :
    ∃ result, registry.latest scope u = .ok result v ∧ response authority scope result = .ok body :=
  Grpc.callback_read_ok valid (act := registry.latest scope) (f := entries) rfl sent

/-- Supply the actual invocation and receive at their own IO boundaries.
These equalities cannot establish physical delivery, authentication,
or the order of this receive relative to any commit. -/
@[expose] public def Exchange (authority scope : ByteArray) (registry : ByteRegistry)
    (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s t : World) : Prop :=
  ReadExchange authority scope .latest .latest (request authority scope) (registry.latest scope) entries registry
    (fun body => receive authority endpoint resolve scope Grpc.Command.latest s = .ok body t) u v

/-- Recover the exact result of this provider invocation, including absence.
Only the codec round trip for its actual response is needed. -/
public theorem Exchange.client (exchange : Exchange authority scope registry endpoint resolve u v s t) :
    ∃ result, registry.latest scope u = .ok result v ∧ (Grpc.client authority endpoint resolve).latest scope s = .ok result t :=
  ReadExchange.single_client rfl (fun _ => rfl) exchange

end Latest

namespace Lookup

local notation "Answer" => Option (Run ByteArray ByteArray)

@[expose] public def callback (authority : ByteArray) (registry : ByteRegistry) := Grpc.methodCallback authority registry .lookup

public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    lookup (Inventory.listener authority registry) "/hydra.registry.v1.JobsetRunRegistry/Lookup" = some (.clientStream (callback authority registry)) :=
  Grpc.listener_lookup authority registry .lookup

@[expose] public def request (authority scope trigger : ByteArray) := encodeCommand authority scope (Grpc.Command.lookup trigger)
@[expose] public def Admitted (authority scope trigger : ByteArray) : Prop := AdmittedCommand authority (request authority scope trigger) scope .lookup (.lookup trigger)
public def entries (trigger : ByteArray) (answer : Answer) := answer.toArray.map (trigger, ·)
public def response (authority scope trigger : ByteArray) (answer : Answer) := encodeReply authority scope Grpc.Result.observed (entries trigger answer)

/-- The reply to an absent lookup omits the trigger, even for distinct
requests to the same authority, scope and method. -/
public theorem miss_omits_trigger (authority scope : ByteArray) :
    ∃ bytes, ∀ trigger, response authority scope trigger none = .ok bytes :=
  ⟨putVarint (encodeScope authority scope) 3 1, fun trigger => by rw [response, show entries trigger none = #[] by simp [entries]]; rfl⟩

variable {authority scope trigger body : ByteArray} {registry : ByteRegistry} {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : World}

public theorem invoked (valid : Admitted authority scope trigger)
    (sent : callback authority registry #[request authority scope trigger] u = .ok (body, .ok) v) :
    ∃ result, registry.lookup scope trigger u = .ok result v ∧ response authority scope trigger result = .ok body :=
  Grpc.callback_read_ok valid (act := registry.lookup scope trigger) (f := entries trigger) rfl sent

/-- Supply the actual invocation and receive at their own IO boundaries.
These equalities cannot establish physical delivery, authentication,
or the order of this receive relative to any commit. -/
@[expose] public def Exchange (authority scope trigger : ByteArray) (registry : ByteRegistry)
    (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s t : World) : Prop :=
  ReadExchange authority scope .lookup (.lookup trigger) (request authority scope trigger) (registry.lookup scope trigger) (entries trigger) registry
    (fun body => receive authority endpoint resolve scope (Grpc.Command.lookup trigger) s = .ok body t) u v

/-- Recover the exact result of this provider invocation, including absence.
Only the codec round trip for its actual response is needed. -/
public theorem Exchange.client (exchange : Exchange authority scope trigger registry endpoint resolve u v s t) :
    ∃ result, registry.lookup scope trigger u = .ok result v ∧ (Grpc.client authority endpoint resolve).lookup scope trigger s = .ok result t := by
  obtain ⟨result, port, hsingle⟩ := ReadExchange.single_client (f := Option.map (trigger, ·)) rfl (fun x => by cases x <;> simp [entries]) exchange
  refine ⟨result, port, ?_⟩; unfold Grpc.client; dsimp only; rw [EIO.bind_of_ok _ hsingle]; cases result <;> simp [Option.mapM, EIO.pure_eq]

open Hydra.Protocol.JobsetRegistration
variable {calls : List Invocation} {cut : Promotion.Cut (Issued authority calls) scope}

/-- Justify this port read against the applied rows for the queried scope.
A listener name and an echoed trigger supply no such evidence. -/
public def AtCut (registry : ByteRegistry) (trigger : ByteArray) (u v : World) (cut : Promotion.Cut (Issued authority calls) scope) : Prop :=
  ∀ result, registry.lookup scope trigger u = .ok result v → ∀ run, result = some run ↔ (trigger, run) ∈ cut.rows

/-- A miss excludes exactly the entries at this serving cut. A hit has an
issued registration for the original submission, binding and attempt.
This does not require an answer to that registration. -/
public theorem Exchange.observation (exchange : Exchange authority scope trigger registry endpoint resolve u v s t) (served : AtCut registry trigger u v cut) :
    let read := (Grpc.client authority endpoint resolve).lookup scope trigger s
    (read = .ok none t ↔ ∀ run, (trigger, run) ∉ cut.rows) ∧
    ∀ run, (read = .ok (some run) t ↔ (trigger, run) ∈ cut.rows) ∧
      (read = .ok (some run) t → Issued authority calls ⟨⟨(scope, trigger), run.request⟩, run.binding⟩ run.attempt) := by
  obtain ⟨result, port, returned⟩ := exchange.client; have entries := served result port
  simp only [returned, EST.Out.ok.injEq, and_true]
  exact ⟨by simp only [← entries]; cases result <;> simp, fun run => ⟨entries run, fun hit => cut.origin ((entries run).mp hit)⟩⟩

/-- Protect the row separately. Any covered serving cut then forces the
native client to return the original run, ruling out an old miss. -/
public theorem Exchange.retained {run : Run ByteArray ByteArray} {before}
    (exchange : Exchange authority scope trigger registry endpoint resolve u v s t) (served : AtCut registry trigger u v cut)
    (steps : Relation.ReflTransGen (Promotion.Step (Issued authority calls) scope) before cut.active)
    (protectedRow : (trigger, run) ∈ before.protectedLog) :
    (Grpc.client authority endpoint resolve).lookup scope trigger s = .ok (some run) t :=
  ((exchange.observation served).2 run).1.mpr ((AuthorityPromotion.State.served_prefix_of_steps (Promotion.history steps) cut.served).subset protectedRow)

end Lookup

end Hydra.Controller.JobsetRunRegistry.GrpcObservation
