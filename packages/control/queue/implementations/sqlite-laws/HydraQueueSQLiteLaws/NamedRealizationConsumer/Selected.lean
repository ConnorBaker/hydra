module

public import HydraQueueSQLiteLaws.NamedRealizationConsumer.SQLiteProjection
public import HydraQueueSQLite.NamedRealizationConsumer
public import HydraWorkerLaws.WorkerDispatch.Grant
import all HydraQueue.NamedRealizationConsumer.Route
import all HydraQueueSQLite.NamedRealizationConsumer

/-! Follow a named realization claimant through the configured client table.
The connector remains a parameter. Neither a successful lookup nor the
reservation scope authenticates the process reached by that connector. -/

namespace Hydra.Controller.NamedRealizationConsumer

variable {α : Type} {config : Config} {connect : Route → α}
  {clients : Std.HashMap UInt64 α}

private theorem selected (routes : List Route) (start : Std.HashMap UInt64 α)
    (ok : routes.foldlM (addClient connect) start = .ok clients) :
    (∀ k ∈ start, clients[k]? = start[k]?) ∧
    ∀ r ∈ routes, clients[r.claimant]? = some (connect r) ∧
      0 < r.port ∧ r.port.toUInt16.toNat = r.port ∧ 0 < r.timeoutMs.getD 5000 := by
  induction routes generalizing start with
  | nil => cases ok; simp
  | cons hd tl ih =>
    rw [List.foldlM_cons] at ok
    unfold addClient at ok
    split at ok
    · rename_i valid
      simp only [Route.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
      have absent : hd.claimant ∉ start := by simpa using valid.2
      obtain ⟨kept, later⟩ := ih (start.insert hd.claimant (connect hd)) ok
      constructor
      · intro k mem
        have ne : hd.claimant ≠ k := by rintro rfl; contradiction
        rw [kept k (by simp [mem])]
        simp [Std.HashMap.getElem?_insert, ne]
      · intro r mem
        rcases List.mem_cons.mp mem with rfl | mem
        · refine ⟨?_, valid.1.1.1.2, ?_, valid.1.2⟩
          · rw [kept _ (by simp)]
            simp
          · exact Nat.mod_eq_of_lt valid.1.1.2
        · exact later r mem
    · cases ok

/-- A configured route selects its own client even when other claimants
follow it. Conversion to the transport port width preserves the number. -/
public theorem Config.client_at {route : Route} (ok : config.clients connect = .ok clients)
    (member : route ∈ config.realizationWorkers) :
    clients[route.claimant]? = some (connect route) ∧
      0 < route.port ∧ route.port.toUInt16.toNat = route.port ∧ 0 < route.timeoutMs.getD 5000 := by
  unfold Config.clients at ok
  split at ok
  · cases ok
  · rw [← Array.foldlM_toList] at ok
    exact (selected _ _ ok).2 route (by simpa using member)

end Hydra.Controller.NamedRealizationConsumer

namespace Hydra.Controller.WorkerDispatch.Projected

open Hydra.Controller.NamedRealizationConsumer (Config Route Identity Ledger)
open Hydra.Agent.Control (Reply)
open Hydra.Protocol.WorkerControl (Command)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Match the successful receipt lookup and a separately observed command
on the recovered handle to the route selected by the original claimant.
Recovery can be historical. These observations imply neither a current
launch permission nor a shared roster with directory admission. -/
public theorem sqlite_recovered_send {id : Identity} {ledger : Ledger id}
    {sqlite database : System.FilePath} {config : Config}
    {connect : Route → ScopedTransport} {clients : Std.HashMap UInt64 ScopedTransport}
    {proposal : Hydra.GrantProposal.Call UInt64 UInt64 String} {grant : Grant}
    {tr : ScopedTransport} {client : Client} {cmd : Command} {reply : Reply}
    {a b s t : Token}
    (opened : config.clients connect = .ok clients)
    (picked : clients[proposal.request.claimant]? = some tr)
    (receipt : recover ledger.store.authority proposal a = .ok (.granted grant) b)
    (via : SQLiteClient ledger sqlite database tr client)
    (sent : Sent client grant.handle cmd reply s t) :
    ∃ route ∈ config.realizationWorkers, ∃ assignment u,
      route.claimant = proposal.request.claimant ∧ tr = connect route ∧
      ledger.store.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request a =
        .ok (some (.recorded (.granted assignment))) b ∧
      grant.handle = ⟨proposal.key, ⟨proposal.operation, route.claimant, assignment,
        proposal.request.descriptor⟩⟩ ∧
      Hydra.Agent.ReservationScope.valid id.scope ∧
      pinnedRead id sqlite database s = .ok (id.history, some id.scope) u ∧
      ((connect route).send id.scope grant.handle cmd).toIO u = .ok (.ok reply) t := by
  have present : proposal.request.claimant ∈ clients :=
    Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [picked])
  obtain ⟨route, member, same⟩ := Array.mem_map.mp ((Config.client_keys opened).2 _ |>.mp present)
  have exactRoute := (Config.client_at opened member).1
  rw [same, picked] at exactRoute
  cases exactRoute
  obtain ⟨assignment, lookup, handle⟩ := (recover_iff _ _ _).mp receipt
  obtain ⟨valid, u, checked, transport⟩ := sqlite_observed_scope _ _ _ _ _ _ _ via sent
  exact ⟨route, member, assignment, u, same, rfl, lookup, by rw [same, handle], valid,
    checked, transport⟩

end Hydra.Controller.WorkerDispatch.Projected
