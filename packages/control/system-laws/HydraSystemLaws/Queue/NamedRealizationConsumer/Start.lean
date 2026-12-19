module

public import HydraSystemLaws.Queue.NamedRealizationConsumer.Poll
public import HydraQueueSQLiteLaws.NamedRealizationConsumer.Selected
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
import all HydraWorker.ReservationScope.Core
import all HydraFoundation.Hex
import HydraFoundationProof.WP

/-! Follow a fresh Start from an ordinary SQLite realization visit.
An exact configured route still requires paired delivery to its worker. -/

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.Agent Hydra.Completion WorkerDispatch
open WorkerDispatch.Client.NamedControl (Listener Paired)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "RPC" => String → String → ByteArray → IO _root_.Grpc.CallResult

variable {id : Identity} {ledger : Ledger id} {sqlite database : System.FilePath}
  {tr : ScopedTransport} {client : Client} {grant : Grant} {call : Call}
  {assignment : Authorized.Assignment}

private theorem base_result {α : Type} {action : BaseIO α} {value : α} {s t : Token}
    (observed : action.toIO s = .ok value t) : action s = ⟨value, t⟩ :=
  Hydra.WP.BaseIO.toIO_eq_ok.mp observed

/-- Extract the checked pending observation and the exact Start invocation.
Delivery must pair that invocation with the installed worker callback. -/
public theorem recovered_start
    {config : Config} {connect : Route → ScopedTransport} {clients : Std.HashMap UInt64 ScopedTransport}
    {rpc : RPC} {listener : Listener} {server : _root_.Grpc.Server}
    {snapshot : Control.Snapshot} {accept : Control.Evidence → IO Bool}
    {completion : Option Control.CompletionReply} {a b s t : Token}
    (opened : config.clients connect = .ok clients)
    (picked : clients[call.request.claimant]? = some tr)
    (receipt : recover ledger.store.authority call a = .ok (.granted grant) b)
    (same : grant.handle.dispatch.assignment = assignment)
    (via : Projected.SQLiteClient ledger sqlite database tr client)
    (advanced : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) (some .started) completion)) t)
    (native : tr = ScopedTransport.viaGrpc rpc)
    (installed : listener.Installed server)
    (sameHistory : ∀ x y h, listener.route.read x = .ok (h, some id.scope) y → h = id.history)
    (paired : ∀ u v, (tr.send id.scope grant.handle .start).toIO u = .ok (.ok (.start .started)) v →
      ∃ x y, Paired server rpc ⟨grant.handle, .start⟩ id.scope u v x y) :
    ∃ route ∈ config.realizationWorkers, ∃ (first : Control.Snapshot) (bound before sent checked : Token),
      route.claimant = call.request.claimant ∧ tr = connect route ∧
      ledger.store.authority.lookupGrantReceipt call.key call.operation call.request a =
        .ok (some (.recorded (.granted assignment))) b ∧
      grant.handle = ⟨call.key, ⟨call.operation, route.claimant, assignment, call.request.descriptor⟩⟩ ∧
      Sent client grant.handle .bind (.binding .bound) s bound ∧ first.phase = .pending ∧
      first.replyFitsPhase = true ∧
      Sent client grant.handle .observe (.observation (some first)) bound before ∧
      ReservationScope.valid id.scope ∧
      Projected.pinnedRead id sqlite database before = .ok (id.history, some id.scope) checked ∧
      ((connect route).send id.scope grant.handle .start).toIO checked = .ok (.ok (.start .started)) sent ∧
      ∃ x y u, Paired server rpc ⟨grant.handle, .start⟩ id.scope checked sent x y ∧
        listener.route.read x = .ok (id.history, some id.scope) u ∧
        listener.worker.ledgerIdentity = some id.history ∧
        listener.route.claimant = route.claimant ∧
        listener.allowed grant.handle.dispatch.descriptor = true ∧
        listener.worker.start grant.handle u = .ok .started y ∧
        (listener.worker.Journaled → ∃ acquired submitted,
          listener.worker.Acquired grant.handle acquired submitted ∧
          listener.worker.Handoff grant.handle u acquired submitted y) := by
  obtain ⟨_, bound, sent, _, binding, before, _, _⟩ := advance_observed_iff.mp advanced
  obtain ⟨first, readAt, pending, fits, observed, start⟩ := before
  obtain ⟨route, member, n, checked, exactRoute, transport, lookup, handle, valid, pinned, delivered⟩ :=
    Projected.sqlite_recovered_send opened picked receipt via start
  have exactAssignment : n = assignment := by simpa [handle] using same
  subst n
  have received := transport ▸ delivered
  obtain ⟨x, y, pair⟩ := paired checked sent received
  rw [native] at received
  have active : id.scope.isEmpty = false := String.isEmpty_eq_false_iff.mpr (by
    intro empty
    rw [empty] at valid
    contradiction)
  obtain ⟨u, ⟨history, routeRead, pin, claimant, allowed⟩, started, handoff⟩ :=
    pair.start installed active (base_result received)
  have samePin := sameHistory x u history routeRead
  have sameClaimant : listener.route.claimant = route.claimant := by simpa [handle] using claimant
  exact ⟨route, member, first, bound, readAt, sent, checked, exactRoute, transport, lookup, handle,
    binding, pending, fits, observed, valid, pinned, delivered, x, y, u, pair, samePin ▸ routeRead,
    samePin ▸ pin, sameClaimant, allowed, started, handoff rfl⟩

/-- Local checks in two distinct histories can permit the same claimant
under the same scope. The deployment must bind the listener to the
scheduler's original history. -/
public theorem scope_does_not_fix_history :
    let scope := String.ofList (List.replicate 64 'a')
    ReservationScope.valid scope = true ∧
    ReservationScope.permitsWorker (some "left") (some "left") (some scope) 7 7 scope = true ∧
    ReservationScope.permitsWorker (some "right") (some "right") (some scope) 7 7 scope = true ∧
    ("left" : String) ≠ "right" := by decide

end Hydra.Controller.NamedRealizationConsumer
