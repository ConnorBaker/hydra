module

public import HydraQueueSQLite.NamedRealizationConsumer
public import HydraQueue.NamedRealizationConsumer
public import HydraQueue.NamedRealizationConsumer.Route
public import HydraWorkerRecoverySQLite.Recovery
public import HydraWorkerRecoverySQLite.ReservationScope
public import HydraCompletionApi.ResourceReservation.Json
public import HydraCompletionSQLite.ResourceReserved
public import HydraCompletionSQLite.History
public import HydraQueueSQLite.DurableQueue.HeldRound
public import HydraQueue.DurableQueue.HeldRound
public import HydraQueueSQLite.DurableQueue.Cursor
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import Std.Data.ExtTreeMap
public import HydraQueueLaws.NamedRealizationConsumer.Port
public import HydraQueueLaws.WorkerDispatch.Projected
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraFoundationProof.WP
import all HydraQueueSQLite.DurableQueue.HeldRound
import all HydraWorkerRecoverySQLite.ReservationScope
import all HydraQueue.NamedRealizationConsumer
import all HydraQueue.NamedRealizationConsumer.Route
import all HydraCompletionSQLite.History
import all HydraQueueSQLite.NamedRealizationConsumer
import all HydraQueueLaws.WorkerDispatch.Projected

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.WP Std.WP Hydra.Completion Hydra.Agent
open Lean (FromJson Json fromJson?)

private theorem client_keys (connect : Route → α) (routes : List Route)
    (start finish : Std.ExtTreeMap UInt64 α compare) (ok : routes.foldlM (addClient connect) start = .ok finish) :
    (routes.map Route.claimant).Nodup ∧ (∀ k ∈ routes.map Route.claimant, k ∉ start) ∧
    ∀ k, k ∈ finish ↔ k ∈ start ∨ k ∈ routes.map Route.claimant := by
  induction routes generalizing start with
  | nil => cases ok; simp
  | cons hd tl ih =>
    rw [List.foldlM_cons] at ok; unfold addClient at ok; split at ok
    · rename_i valid; obtain ⟨_, _, _⟩ := ih (start.insert hd.claimant (connect hd)) ok
      simp only [Bool.and_eq_true, Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq,
        List.map_cons, List.nodup_cons, List.mem_cons] at *; grind
    · cases ok

/-- A successful consumer has a route for exactly the configured claimants.
The same check rules out duplicate claimant IDs. -/
public theorem Config.client_keys {config : Config} {connect : Route → α}
    {clients : Std.ExtTreeMap UInt64 α compare} (ok : config.clients connect = .ok clients) :
    (config.realizationWorkers.toList.map Route.claimant).Nodup ∧
    ∀ k, k ∈ clients ↔ k ∈ config.realizationWorkers.map Route.claimant := by
  unfold Config.clients at ok; split at ok
  · cases ok
  · rw [← Array.foldlM_toList] at ok
    obtain ⟨unique, _, mem⟩ := Hydra.Controller.NamedRealizationConsumer.client_keys _ _ _ _ ok
    exact ⟨unique, fun k => by simpa using mem k⟩

private theorem selected {α : Type} {connect : Route → α} {clients : Std.ExtTreeMap UInt64 α compare}
    (routes : List Route) (start : Std.ExtTreeMap UInt64 α compare) (ok : routes.foldlM (addClient connect) start = .ok clients) :
    (∀ k ∈ start, clients[k]? = start[k]?) ∧
    ∀ r ∈ routes, clients[r.claimant]? = some (connect r) ∧
      0 < r.port ∧ r.port.toUInt16.toNat = r.port ∧ 0 < r.timeoutMs.getD 5000 := by
  induction routes generalizing start with
  | nil => cases ok; simp
  | cons hd tl ih =>
    rw [List.foldlM_cons] at ok; unfold addClient at ok; split at ok
    · rename_i valid; simp only [Route.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
      have absent : hd.claimant ∉ start := fun hm => by
        have h : start.contains hd.claimant = true := Std.ExtTreeMap.contains_iff_mem.mpr hm
        simp [h] at valid
      obtain ⟨kept, later⟩ := ih (start.insert hd.claimant (connect hd)) ok
      refine ⟨fun k mem => by rw [kept k (by simp [mem]), Std.ExtTreeMap.getElem?_insert]; simp [Std.LawfulEqCmp.compare_eq_iff_eq, show hd.claimant ≠ k from fun h => absent (h ▸ mem)],
        fun r mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨by rw [kept _ (by simp)]; simp, valid.1.1.1.2, Nat.mod_eq_of_lt valid.1.1.2, valid.1.2⟩
      · exact later r mem
    · cases ok

/-- A configured route selects its own client even when other claimants
follow it. Conversion to the transport port width preserves the number. -/
public theorem Config.client_at {α : Type} {config : Config} {connect : Route → α}
    {clients : Std.ExtTreeMap UInt64 α compare} {route : Route}
    (ok : config.clients connect = .ok clients) (member : route ∈ config.realizationWorkers) :
    clients[route.claimant]? = some (connect route) ∧
      0 < route.port ∧ route.port.toUInt16.toNat = route.port ∧ 0 < route.timeoutMs.getD 5000 := by
  unfold Config.clients at ok; split at ok
  · cases ok
  · rw [← Array.foldlM_toList] at ok; exact (selected _ _ ok).2 route (by simpa using member)

end Hydra.Controller.NamedRealizationConsumer

/-! ### SQLite worker projection and selected route theorems -/

namespace Hydra.Controller.WorkerDispatch.Projected

open Hydra.Controller.NamedRealizationConsumer (Config Route Identity Ledger checkedClient verifySQLite verifyObserved)
open Hydra.Agent
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.Control (DispatchHandle Reply)
open Hydra.Protocol.WorkerControl
open Hydra.WP

/-- The combined transaction whose final token goes to the transport. -/
public abbrev pinnedRead (id : Identity) (sqlite database : System.FilePath) :=
  ReservationScope.observePinnedSQLite sqlite database .named
    (Completion.SQLiteHistory.atIdentity id.domain id.history sqlite database)

/-- Both pins include the verification actions for this SQLite path, and
the client uses exactly the joint check at that path before each send. -/
public def SQLiteClient {id : Identity} (ledger : Ledger id) (sqlite database : System.FilePath)
    (tr : ScopedTransport) (client : Client) : Prop :=
  let pin := Completion.SQLiteHistory.atIdentity id.domain id.history sqlite database
  ledger.store.authority.lineage = some pin ∧ ledger.journal.lineage = some pin ∧
    client = checkedClient id (verifySQLite id sqlite database) tr

/-- Concrete SQLite conformance instance for the backend-neutral
`Projected.VerifiedClient` port. -/
public def sqliteVerifiedClient {id : Identity} {ledger : Ledger id}
    {sqlite database : System.FilePath} {tr : ScopedTransport} {client : Client}
    (via : SQLiteClient ledger sqlite database tr client) :
    VerifiedClient ledger (fun id => verifySQLite id sqlite database) tr client where
  pinnedRead := pinnedRead id sqlite database
  checked := via.2.2
  route_ok := fun h => by
    unfold verifySQLite at h
    exact route_ok h

/-- Match the successful receipt lookup and a separately observed command
on the recovered handle to the route selected by the original claimant.
Recovery can be historical. These observations imply neither a current
launch permission nor a shared roster with directory admission. -/
public theorem sqlite_recovered_send {id : Identity} {ledger : Ledger id}
    {sqlite database : System.FilePath} {config : Config}
    {connect : Route → ScopedTransport} {clients : Std.ExtTreeMap UInt64 ScopedTransport compare}
    {proposal : Hydra.GrantProposal.Call UInt64 UInt64 String} {grant : Grant}
    {tr : ScopedTransport} {client : Client} {cmd : Command} {reply : Reply} {a b s t : World}
    (opened : config.clients connect = .ok clients) (picked : clients[proposal.request.claimant]? = some tr)
    (receipt : recover ledger.store.authority proposal a = .ok (.granted grant) b)
    (via : SQLiteClient ledger sqlite database tr client) (sent : Sent client grant.handle cmd reply s t) :
    ∃ route ∈ config.realizationWorkers, ∃ assignment u,
      route.claimant = proposal.request.claimant ∧ tr = connect route ∧
      ledger.store.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request a =
        .ok (some (.recorded (.granted assignment))) b ∧
      grant.handle = proposal.handle assignment ∧
      Hydra.Agent.ReservationScope.valid id.scope ∧
      pinnedRead id sqlite database s = .ok (id.history, some id.scope) u ∧
      ((connect route).send id.scope grant.handle cmd).toIO u = .ok (.ok reply) t := by
  exact Hydra.Controller.NamedRealizationConsumer.recovered_send (Config.client_keys opened).2
    (fun _ member => (Config.client_at opened member).1) picked receipt (sqliteVerifiedClient via) sent

end Hydra.Controller.WorkerDispatch.Projected
