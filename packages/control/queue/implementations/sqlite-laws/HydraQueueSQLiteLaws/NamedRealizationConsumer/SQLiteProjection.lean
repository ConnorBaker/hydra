module

public import HydraQueueLaws.WorkerDispatch.Projected
public import HydraQueueSQLite.NamedRealizationConsumer
import all HydraQueueLaws.WorkerDispatch.Projected
import all HydraQueue.NamedRealizationConsumer
import all HydraQueueSQLite.NamedRealizationConsumer
public import HydraQueueSQLiteLaws.NamedRealizationConsumer
import HydraFoundationProof.WP

/-! The same-path SQLite instance of the worker projection. Pinned reads
combine both handles' lineage checks with the activation observation. -/

namespace Hydra.Controller.WorkerDispatch.Projected

open Hydra.Controller.NamedRealizationConsumer (Identity Ledger checkedClient verifySQLite verifyObserved)
open Hydra.Agent
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.Control (DispatchHandle Reply)
open Hydra.Protocol.WorkerControl
open Hydra.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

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
    (store : ledger.store.authority.lineage =
      some (Completion.SQLiteHistory.atIdentity id.domain id.history sqlite database))
    (journal : ledger.journal.lineage = ledger.store.authority.lineage) :
    ∃ client, SQLiteClient ledger sqlite database tr client :=
  ⟨checkedClient id (verifySQLite id sqlite database) tr, store, journal.trans store, rfl⟩

private theorem SQLiteClient.checked {id : Identity} {ledger : Ledger id} {tr : ScopedTransport}
    {sqlite database : System.FilePath} {client : Client}
    (via : SQLiteClient ledger sqlite database tr client) :
    Checked {ledger with observe := pinnedRead id sqlite database} tr client := by
  rcases via with ⟨_, _, rfl⟩
  refine ⟨pure (), ?_⟩
  congr 1
  exact (pure_bind () (fun _ => verifyObserved id (pinnedRead id sqlite database))).symm

/-- The joint SQLite check observes the exact route immediately before passing its token
to the transport. This does not identify the remote peer. -/
public theorem sqlite_observed_scope {id : Identity} (ledger : Ledger id) (tr : ScopedTransport) (h : DispatchHandle)
    (c : Command) (r : Reply) (s t : Token)
    {client : Client} {sqlite database : System.FilePath}
    (via : SQLiteClient ledger sqlite database tr client) (call : Sent client h c r s t) :
    Hydra.Agent.ReservationScope.valid id.scope ∧
    ∃ u, pinnedRead id sqlite database s = .ok (id.history, some id.scope) u ∧
      (tr.send id.scope h c).toIO u = .ok (.ok r) t := by
  rcases via with ⟨_, _, rfl⟩
  obtain ⟨u, checked, sent⟩ := named id (verifySQLite id sqlite database) tr h c r s t call
  unfold verifySQLite at checked
  obtain ⟨valid, read⟩ := route_ok checked
  exact ⟨valid, _, read, sent⟩

/-- The joint check supplies the pre-send observation for the same single
projected exchange. Pairing with the worker is an external hypothesis. -/
public theorem sqlite_advance_projection {id : Identity} {ledger : Ledger id} {tr : ScopedTransport}
    {client : Client} {grant : Grant} {accept snapshot started completion} {s t : Token}
    {Output Decision : Type} {worker : Worker UInt64 UInt64 String Output Decision}
    {activation : String} {allowed : UInt64}
    (verified : Scoped.Origin → Prop)
    (linked : Token → Token → Token → Token → Prop)
    {sqlite database : System.FilePath}
    (via : SQLiteClient ledger sqlite database tr client)
    (advance : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) started completion)) t)
    (paired : ∀ u v, (tr.send id.scope grant.handle .observe).toIO u =
        .ok (.ok (.observation (some snapshot))) v →
      ∃ a b, linked u v a b ∧ Matched worker id grant.handle snapshot activation allowed a b) :
    Projection id (pinnedRead id sqlite database) tr grant snapshot worker activation allowed verified linked := by
  exact advance_checked verified linked via.checked advance paired

end Hydra.Controller.WorkerDispatch.Projected
