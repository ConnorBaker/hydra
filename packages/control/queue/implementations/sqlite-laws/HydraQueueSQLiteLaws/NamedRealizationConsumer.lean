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
public import Std.Data.HashMap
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

namespace Hydra.Controller.DurableQueue.HeldRound.SQLite

open Hydra.Completion Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Opening binds the same ledger and role to the read and its cursor.
The returned observer is exactly the one opened for this roster. -/
public theorem openSource_ok (sqlite ledger : System.FilePath) (role : Role) (pin : LedgerLineage)
    (batch : Nat) {s t source} (ok : openSource sqlite ledger role pin batch s = .ok source t) :
    source.read = read sqlite ledger role pin batch ∧
    (match role with
     | .evaluation _ roster => SQLiteCursor.openEvaluationSweep sqlite ledger roster (some pin)
     | .realization _ _ claimants => SQLiteCursor.openRealizationSweep sqlite ledger claimants pin)
      s = .ok source.observe t := by
  apply Triple.of_ok ok; unfold openSource; cases role <;> vcgen <;> (subst_vars; first | rfl | exact by assumption)

/-- The successful read preserved order and marker at the exact IO cut. -/
public theorem read_ok (sqlite ledger : System.FilePath) (role : Role) (pin : LedgerLineage)
    (batch : Nat) (after : Option String) {s t rows marker}
    (ok : read sqlite ledger role pin batch after s = .ok (rows, marker) t) :
    ∃ originals, ResourceReservedSQLite.heldRound sqlite ledger role.last after batch role.first
      (some pin) s = .ok (originals, marker) t ∧ rows = originals.map (grant role pin) := by
  apply Triple.of_ok ok; unfold read; vcgen; subst_vars
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (Array.map (grant role pin) _, _) = (_, _))
  exact ⟨_, by assumption, rfl⟩

end

end Hydra.Controller.DurableQueue.HeldRound.SQLite

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.WP Std.WP Hydra.Completion Hydra.Agent
open Lean (FromJson Json fromJson?)

/-- The successful answers of an IO operation at every initial world
token under a fixed snapshot.
Error details and the identity of the final token are outside this comparison. -/
public def Answers {α : Type} (action : IO α) (p : α → Prop) : Prop :=
  ∀ (s : World) a, (∃ t, action s = .ok a t) ↔ p a

private theorem Answers.bind {α β : Type} {a : IO α} {k : α → IO β}
    {p : α → Prop} {q : α → β → Prop} (first : Answers a p) (next : ∀ x, Answers (k x) (q x)) :
    Answers (a >>= k) (fun y => ∃ x, p x ∧ q x y) := fun s y =>
  ⟨fun ⟨_, run⟩ => let ⟨x, _, ax, ky⟩ := EIO.bind_ok run; ⟨x, (first _ _).mp ⟨_, ax⟩, (next x _ _).mp ⟨_, ky⟩⟩,
   fun ⟨x, px, qy⟩ => let ⟨_, ax⟩ := (first s x).mpr px; let ⟨_, ky⟩ := (next x _ y).mpr qy; ⟨_, EIO.bind_ok_iff.mpr ⟨x, _, ax, ky⟩⟩⟩

section
set_option experimental.vcgen true

private theorem decoded (row : String) : Answers (ReservationScope.decodeObservation .named row)
    (fun pair => ReservationScope.parseObservation .named row = .ok pair) := fun s pair =>
  ⟨fun ⟨_, ok⟩ => by apply Triple.of_ok ok; unfold ReservationScope.decodeObservation; vcgen; grind,
   fun _ => ⟨s, by apply Triple.ok_of; unfold ReservationScope.decodeObservation; vcgen <;> grind⟩⟩

private theorem checked (id : Identity) {read : IO (String × Option String)}
    {p : (String × Option String) → Prop} (obs : Answers read p) :
    Answers (verifyObserved id read) (fun _ => p (id.history, some id.scope) ∧ ReservationScope.valid id.scope) := fun s u =>
  ⟨fun ⟨_, run⟩ => by
    have ⟨x, v, ax, valid⟩ : ∃ x v, read s = .ok x v ∧ x = (id.history, some id.scope) ∧ ReservationScope.valid id.scope := by
      apply Triple.of_ok run; unfold verifyObserved; vcgen; grind
    exact ⟨(obs s _).mp ⟨v, valid.1 ▸ ax⟩, valid.2⟩,
   fun ⟨px, valid⟩ => let ⟨v, ax⟩ := (obs s _).mpr px; ⟨v, by apply Triple.ok_of; unfold verifyObserved; cases u; vcgen <;> grind⟩⟩

end

/-- On one SQLite snapshot, suppose each handle checks the same BLOB
guard, and the guarded scope query returns exactly the original raw row
when that guard succeeds. The original three invocations and the single
joint verification agree on acceptance, including parse failures. This
does not assume that separate opens of a mutable path see one snapshot. -/
public theorem same_snapshot {id : Identity} (ledger : Ledger id)
    (sqlite database : System.FilePath) (guard : Prop) (rows : String → Prop)
    (domain : id.domain = "hydra_resource_reserved")
    (observer : ledger.observe = ReservationScope.observeSQLite sqlite database .named)
    (store : Answers (ledger.store.authority.lineage.forM (·.verify)) (fun _ => guard))
    (journal : Answers (ledger.journal.lineage.forM (·.verify)) (fun _ => guard))
    (scope : Answers (SQLiteHistory.query sqlite database ReservationScope.Family.named.observationSQL) rows)
    (joint : Answers (SQLiteHistory.queryPinned
        (SQLiteHistory.atIdentity id.domain id.history sqlite database) sqlite database
        ReservationScope.Family.named.observationSQL) (fun row => guard ∧ rows row))
    (s : World) : (∃ t, ledger.verify s = .ok () t) ↔ (∃ t, verifySQLite id sqlite database s = .ok () t) := by
  have a := store.bind (fun _ => journal.bind (fun _ => checked id (scope.bind decoded)))
  have b := checked id (joint.bind decoded)
  unfold Ledger.verify verifySQLite; rw [observer]; unfold ReservationScope.observePinnedSQLite ReservationScope.observeSQLite
  have route : ((SQLiteHistory.atIdentity id.domain id.history sqlite database).domain ==
      ReservationScope.Family.named.tables.1) = true := beq_iff_eq.mpr domain
  simp only [route, ↓reduceIte]; exact (a s ()).trans (by rw [b s ()]; grind)

private theorem client_keys (connect : Route → α) (routes : List Route)
    (start finish : Std.HashMap UInt64 α) (ok : routes.foldlM (addClient connect) start = .ok finish) :
    (routes.map Route.claimant).Nodup ∧ (∀ k ∈ routes.map Route.claimant, k ∉ start) ∧
    ∀ k, k ∈ finish ↔ k ∈ start ∨ k ∈ routes.map Route.claimant := by
  induction routes generalizing start with
  | nil => cases ok; simp
  | cons hd tl ih =>
    rw [List.foldlM_cons] at ok; unfold addClient at ok; split at ok
    · rename_i valid; obtain ⟨_, _, _⟩ := ih (start.insert hd.claimant (connect hd)) ok
      simp only [Bool.and_eq_true, Std.HashMap.mem_insert, beq_iff_eq, List.map_cons, List.nodup_cons, List.mem_cons] at *; grind
    · cases ok

/-- A successful consumer has a route for exactly the configured claimants.
The same check rules out duplicate claimant IDs. -/
public theorem Config.client_keys {config : Config} {connect : Route → α}
    {clients : Std.HashMap UInt64 α} (ok : config.clients connect = .ok clients) :
    (config.realizationWorkers.toList.map Route.claimant).Nodup ∧
    ∀ k, k ∈ clients ↔ k ∈ config.realizationWorkers.map Route.claimant := by
  unfold Config.clients at ok; split at ok
  · cases ok
  · rw [← Array.foldlM_toList] at ok
    obtain ⟨unique, _, mem⟩ := Hydra.Controller.NamedRealizationConsumer.client_keys _ _ _ _ ok
    exact ⟨unique, fun k => by simpa using mem k⟩

private theorem selected {α : Type} {connect : Route → α} {clients : Std.HashMap UInt64 α}
    (routes : List Route) (start : Std.HashMap UInt64 α) (ok : routes.foldlM (addClient connect) start = .ok clients) :
    (∀ k ∈ start, clients[k]? = start[k]?) ∧
    ∀ r ∈ routes, clients[r.claimant]? = some (connect r) ∧
      0 < r.port ∧ r.port.toUInt16.toNat = r.port ∧ 0 < r.timeoutMs.getD 5000 := by
  induction routes generalizing start with
  | nil => cases ok; simp
  | cons hd tl ih =>
    rw [List.foldlM_cons] at ok; unfold addClient at ok; split at ok
    · rename_i valid; simp only [Route.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
      have absent : hd.claimant ∉ start := by simpa using valid.2
      obtain ⟨kept, later⟩ := ih (start.insert hd.claimant (connect hd)) ok
      refine ⟨fun k mem => by rw [kept k (by simp [mem]), Std.HashMap.getElem?_insert]; simp [show hd.claimant ≠ k from fun h => absent (h ▸ mem)],
        fun r mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨by rw [kept _ (by simp)]; simp, valid.1.1.1.2, Nat.mod_eq_of_lt valid.1.1.2, valid.1.2⟩
      · exact later r mem
    · cases ok

/-- A configured route selects its own client even when other claimants
follow it. Conversion to the transport port width preserves the number. -/
public theorem Config.client_at {α : Type} {config : Config} {connect : Route → α}
    {clients : Std.HashMap UInt64 α} {route : Route}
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

/-- Opening both handles at the same pin admits the concrete SQLite client. -/
public theorem sqlite_client {id : Identity} (ledger : Ledger id) (tr : ScopedTransport)
    (sqlite database : System.FilePath)
    (store : ledger.store.authority.lineage = some (Completion.SQLiteHistory.atIdentity id.domain id.history sqlite database))
    (journal : ledger.journal.lineage = ledger.store.authority.lineage) :
    ∃ client, SQLiteClient ledger sqlite database tr client :=
  ⟨checkedClient id (verifySQLite id sqlite database) tr, store, journal.trans store, rfl⟩

private theorem SQLiteClient.checked {id : Identity} {ledger : Ledger id} {tr : ScopedTransport}
    {sqlite database : System.FilePath} {client : Client} (via : SQLiteClient ledger sqlite database tr client) :
    Checked {ledger with observe := pinnedRead id sqlite database} tr client := by
  rcases via with ⟨_, _, rfl⟩
  exact ⟨pure (), by congr 1; exact (pure_bind () (fun _ => verifyObserved id (pinnedRead id sqlite database))).symm⟩

/-- The joint SQLite check observes the exact route immediately before passing its token
to the transport. This does not identify the remote peer. -/
public theorem sqlite_observed_scope {id : Identity} (ledger : Ledger id) (tr : ScopedTransport) (h : DispatchHandle)
    (c : Command) (r : Reply) (s t : World) {client : Client} {sqlite database : System.FilePath}
    (via : SQLiteClient ledger sqlite database tr client) (call : Sent client h c r s t) :
    Hydra.Agent.ReservationScope.valid id.scope ∧
    ∃ u, pinnedRead id sqlite database s = .ok (id.history, some id.scope) u ∧
      (tr.send id.scope h c).toIO u = .ok (.ok r) t := by
  rcases via with ⟨_, _, rfl⟩
  obtain ⟨u, checked, sent⟩ := named id (verifySQLite id sqlite database) tr h c r s t call
  unfold verifySQLite at checked; obtain ⟨valid, read⟩ := route_ok checked; exact ⟨valid, _, read, sent⟩

/-- The joint check supplies the pre-send observation for the same single
projected exchange. Pairing with the worker is an external hypothesis. -/
public theorem sqlite_advance_projection {id : Identity} {ledger : Ledger id} {tr : ScopedTransport}
    {client : Client} {grant : Grant} {accept snapshot started completion} {s t : World}
    {Output Decision : Type} {worker : Worker UInt64 UInt64 String Output Decision}
    {activation : String} {allowed : UInt64}
    (verified : Scoped.Origin → Prop) (linked : World → World → World → World → Prop)
    {sqlite database : System.FilePath} (via : SQLiteClient ledger sqlite database tr client)
    (advance : client.advance grant accept s = .ok (.ok (.observed (some snapshot) started completion)) t)
    (paired : ∀ u v, (tr.send id.scope grant.handle .observe).toIO u = .ok (.ok (.observation (some snapshot))) v →
      ∃ a b, linked u v a b ∧ Matched worker id grant.handle snapshot activation allowed a b) :
    Projection id (pinnedRead id sqlite database) tr grant snapshot worker activation allowed verified linked :=
  advance_checked verified linked via.checked advance paired

/-- Match the successful receipt lookup and a separately observed command
on the recovered handle to the route selected by the original claimant.
Recovery can be historical. These observations imply neither a current
launch permission nor a shared roster with directory admission. -/
public theorem sqlite_recovered_send {id : Identity} {ledger : Ledger id}
    {sqlite database : System.FilePath} {config : Config}
    {connect : Route → ScopedTransport} {clients : Std.HashMap UInt64 ScopedTransport}
    {proposal : Hydra.GrantProposal.Call UInt64 UInt64 String} {grant : Grant}
    {tr : ScopedTransport} {client : Client} {cmd : Command} {reply : Reply} {a b s t : World}
    (opened : config.clients connect = .ok clients) (picked : clients[proposal.request.claimant]? = some tr)
    (receipt : recover ledger.store.authority proposal a = .ok (.granted grant) b)
    (via : SQLiteClient ledger sqlite database tr client) (sent : Sent client grant.handle cmd reply s t) :
    ∃ route ∈ config.realizationWorkers, ∃ assignment u,
      route.claimant = proposal.request.claimant ∧ tr = connect route ∧
      ledger.store.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request a =
        .ok (some (.recorded (.granted assignment))) b ∧
      grant.handle = ⟨proposal.key, ⟨proposal.operation, route.claimant, assignment, proposal.request.descriptor⟩⟩ ∧
      Hydra.Agent.ReservationScope.valid id.scope ∧
      pinnedRead id sqlite database s = .ok (id.history, some id.scope) u ∧
      ((connect route).send id.scope grant.handle cmd).toIO u = .ok (.ok reply) t := by
  have present : proposal.request.claimant ∈ clients := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [picked])
  obtain ⟨route, member, same⟩ := Array.mem_map.mp ((Config.client_keys opened).2 _ |>.mp present)
  have exactRoute := (Config.client_at opened member).1; rw [same, picked] at exactRoute; cases exactRoute
  obtain ⟨assignment, lookup, handle⟩ := (recover_iff _ _ _).mp receipt
  obtain ⟨valid, u, checked, transport⟩ := sqlite_observed_scope _ _ _ _ _ _ _ via sent
  exact ⟨route, member, assignment, u, same, rfl, lookup, by rw [same, handle], valid, checked, transport⟩

end Hydra.Controller.WorkerDispatch.Projected
