module

public import HydraRegistryRpcLaws.JobsetRunRegistry.Observation
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryLaws.Protocol.JobsetRegistryRead

/-! Read-only Inventory and Lookup calls on the native registry listener.
A complete snapshot for Inventory is a provider premise; distinct rows alone
cannot establish completeness. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation

open Hydra.Protocol.JobsetRegistryRead
open Hydra.Transport.Grpc (AddressResolver)
open Hydra.Controller.JobsetRunRegistry.Grpc
open Hydra.WP

variable {authority scope trigger : ByteArray} {registry : ByteRegistry}
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : World}

namespace Inventory

local notation "View" => Snapshot ByteArray ByteArray ByteArray ByteArray

/-- One provider cut fixes membership and multiplicity, leaving presentation
order to the registry. No other read has to share this cut. -/
public def Complete (registry : ByteRegistry) (scope : ByteArray) (u v : World) (view : View) : Prop :=
  ∀ found, registry.inventory scope u = .ok found v → found.toList.Perm (view.rows scope)

/-- The concrete client returns the provider's presentation, including
empty reads. Completeness, unlike distinctness, is not a wire check. -/
public theorem Exchange.client {view : View}
    (exchange : Grpc.Exchange authority scope .inventory registry endpoint resolve u v s t)
    (complete : Complete registry scope u v view) :
    ∃ found, registry.inventory scope u = .ok found v ∧
      (Grpc.client authority endpoint resolve).inventory scope s = .ok found t ∧
      found.toList.Perm (view.rows scope) := by
  obtain ⟨found, port, got⟩ := exchange.client (by
    intro rows read
    have perm := (view.complete scope).trans (complete rows read).symm
    obtain ⟨keys, ids⟩ := (Grpc.distinct_iff _).mp (snapshot_distinct view scope 0 0).1
    exact ⟨keys.perm (perm.map _), ids.perm (perm.map _)⟩)
  exact ⟨found, port, got, complete found port⟩

end Inventory

namespace Lookup

open Hydra.Protocol.JobsetRegistration
variable {calls : List Invocation} {cut : Promotion.Cut (Issued authority calls) scope}

/-- Justify this port read against the applied rows for the queried scope.
A listener name and an echoed trigger supply no such evidence. -/
public def AtCut (registry : ByteRegistry) (trigger : ByteArray) (u v : World) (cut : Promotion.Cut (Issued authority calls) scope) : Prop :=
  ∀ result, registry.lookup scope trigger u = .ok result v → ∀ run, result = some run ↔ (trigger, run) ∈ cut.rows

/-- A miss excludes exactly the entries at this serving cut. A hit has an
issued registration for the original submission, binding and attempt.
This does not require an answer to that registration. -/
public theorem Exchange.observation
    (exchange : Grpc.Exchange authority scope (.lookup trigger) registry endpoint resolve u v s t)
    (served : AtCut registry trigger u v cut) :
    let read := (Grpc.client authority endpoint resolve).lookup scope trigger s
    (read = .ok none t ↔ ∀ run, (trigger, run) ∉ cut.rows) ∧
    ∀ run, (read = .ok (some run) t ↔ (trigger, run) ∈ cut.rows) ∧
      (read = .ok (some run) t → Issued authority calls ⟨⟨(scope, trigger), run.request⟩, run.binding⟩ run.attempt) := by
  obtain ⟨result, port, returned⟩ := exchange.client fun _ _ => trivial
  have entries := served result port
  change (Grpc.client authority endpoint resolve).lookup scope trigger s = .ok result t at returned
  simp only [returned, EST.Out.ok.injEq, and_true]
  exact ⟨by simp only [← entries]; cases result <;> simp, fun run => ⟨entries run, fun hit => cut.origin ((entries run).mp hit)⟩⟩

/-- Protect the row separately. Any covered serving cut then forces the
native client to return the original run, ruling out an old miss. -/
public theorem Exchange.retained {run : Run ByteArray ByteArray} {before}
    (exchange : Grpc.Exchange authority scope (.lookup trigger) registry endpoint resolve u v s t)
    (served : AtCut registry trigger u v cut)
    (steps : Relation.ReflTransGen (Promotion.Step (Issued authority calls) scope) before cut.active)
    (protectedRow : (trigger, run) ∈ before.protectedLog) :
    (Grpc.client authority endpoint resolve).lookup scope trigger s = .ok (some run) t :=
  ((Exchange.observation exchange served).2 run).1.mpr (((Promotion.projection (Issued authority calls) scope).served_prefix_of_steps steps cut.served).subset protectedRow)

end Lookup

end Hydra.Controller.JobsetRunRegistry.GrpcObservation
