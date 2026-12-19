module

public import HydraWebGatewayLaws.Jobsets.SQLiteLoopback
public import HydraWebGatewayLaws.Jobsets.GatewayObservation

/-! Native registry client calls behind one successful gateway trigger.
The gateway must use the opened route. Delivery to a physical listener,
serialization and retention of the winner remain backend obligations. -/

namespace Hydra.Controller.JobsetRunRegistry.ColocatedSQLite

open Hydra.Web.Jobsets Hydra.Web.Jobsets.DurableService

/-- A registered trigger traces back to the configured native listeners.
After a miss, each Ensure submits the same final candidate bytes, including
any registration metadata added by the gateway. Fresh acceptance returns
those bytes exactly. A raced replay can return a different binding. -/
public theorem gateway_registration {route : Route} {history : History} {registry : Grpc.ByteRegistry}
    {s₀ t₀ s t : ST.Internal.Void IO.RealWorld} {service : DurableService}
    {wake : DurableReceipt → BaseIO Bool} {project name token : String} {force replayed : Bool} {id : Nat}
    (opened : route.open history s₀ = .ok registry t₀) (uses : service.Uses registry)
    (valid : ¬token.trimAscii.isEmpty = true)
    (registered : service.trigger wake project name force (some token) s = .ok (.registered id replayed) t) :
    ∃ endpoints pref, Attached route history registry s₀ t₀ endpoints pref ∧
      ∃ (r : Matched (project, name) token force) (run : Run ByteArray ByteArray)
          (u : ST.Internal.Void IO.RealWorld),
        Decodes (project, name) token run r.val ∧ run.attempt.invocation.toNat = id ∧
        (wake r.val u).state = t ∧ run.request.data = (forceBytes force).data ∧
        let clients := native history endpoints
        let scope := scopeBytes (project, name)
        let lookup := fun (client : Grpc.ByteRegistry) => client.lookup scope token.toUTF8
        (Routed clients pref lookup s (.ok (some run) u) ∧ replayed = true) ∨
        (∃ v w candidate, Routed clients pref lookup s (.ok none v) ∧
          service.Candidate (project, name) candidate v w ∧
          Routed clients pref
            (fun client => client.ensure scope token.toUTF8 (forceBytes force) candidate)
            w (.ok (if replayed then .replayed run else .accepted run) u) ∧
          (replayed = false → run.binding = candidate)) := by
  obtain ⟨endpoints, pref, attached⟩ := Route.opened opened
  obtain ⟨r, u, call, same, woke⟩ := (registered_iff valid).mp registered
  obtain ⟨run, ⟨exactRequest, recorded⟩, decoded⟩ := register_recorded uses call
  rw [decoded.attempt] at same
  refine ⟨endpoints, pref, attached, r, run, u, decoded, same, woke, exactRequest, ?_⟩
  rcases recorded with ⟨lookup, replay⟩ | ⟨v, w, candidate, miss, chosen, ensured, fresh⟩
  · exact .inl ⟨(attached.lookup _ _ _ _).mp lookup, replay⟩
  · exact .inr ⟨v, w, candidate, (attached.lookup _ _ _ _).mp miss, chosen,
      (attached.ensure _ _ _ _ _ _).mp ensured, fun h => congrArg ByteArray.mk (fresh h)⟩

end Hydra.Controller.JobsetRunRegistry.ColocatedSQLite
