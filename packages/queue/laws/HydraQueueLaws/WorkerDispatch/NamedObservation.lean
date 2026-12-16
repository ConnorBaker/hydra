import HydraQueueLaws.NamedRealizationConsumer.SQLiteProjection
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
import HydraWorker.Protocol.WorkerControl.Scoped
import HydraWorker.ReservationScope.Core
import Init.System.IO
import Init.System.ST

/-! Recover the single observation projection of a named client from an
ordinary Control invocation. Work placement and cache continuity are
independent of this request/reply correspondence. -/

namespace Hydra.Controller.WorkerDispatch.Projected

open Hydra.Agent
open Hydra.Agent.Control (DispatchHandle Snapshot)
open Hydra.Controller.NamedRealizationConsumer (Identity Ledger)
open Hydra.Protocol.WorkerControl
open Client.NamedControl (Listener Paired Permitted)

local notation "World" => ST.Internal.Void IO.RealWorld
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

variable {listener : Listener} {server : _root_.Grpc.Server} {call : Call}
  {id : Identity} {h : DispatchHandle} {snapshot : Snapshot} {a b s t : World}

/-- An ordinary listener's paired snapshot satisfies the queue projection
when the separately selected ledger identity equals the worker's pin.
The relevant cache read starts after the handler verified its route. -/
theorem ordinary_observation
    (pair : Paired server call ⟨h, .observe⟩ id.scope a b s t)
    (installed : listener.Installed server) (active : id.scope.isEmpty = false)
    (received : (ScopedTransport.viaGrpc call).send id.scope h .observe a =
      ⟨.ok (.observation (some snapshot)), b⟩)
    (pinned : listener.worker.ledgerIdentity = some id.history) (ordinary : listener.winner = none) :
    ∃ u, Permitted listener ⟨h, .observe⟩ id.scope s u ∧
      Matched listener.worker id h snapshot id.scope listener.route.claimant u t := by
  obtain ⟨u, permit, live | retired⟩ := pair.observe installed active received
  · have authorized : listener.route.claimant = h.dispatch.claimant := by
      obtain ⟨_, _, _, claimant, _⟩ := permit
      exact claimant
    obtain ⟨seen, ran, phase, _⟩ := Hydra.Agent.Grpc.interpreted_observation live.1
    exact ⟨u, permit, ReservationScope.permitsWorker_iff.mpr
      ⟨pinned, ReservationScope.permits_scoped_iff.mpr ⟨rfl, authorized⟩⟩, seen, ran, phase⟩
  · obtain ⟨_, _, _, _, _, winner, _⟩ := retired
    simp [ordinary] at winner

/-- The attributed response comes from a worker invocation whose checked
route read ends at the start of the modeled observation. -/
def ObservationLink (listener : Listener) (server : _root_.Grpc.Server) (call : Call)
    (id : Identity) (h : DispatchHandle) (a b u t : World) : Prop :=
  ∃ s, Paired server call ⟨h, .observe⟩ id.scope a b s t ∧
    Permitted listener ⟨h, .observe⟩ id.scope s u

private theorem match_response
    (installed : listener.Installed server) (active : id.scope.isEmpty = false)
    (pinned : listener.worker.ledgerIdentity = some id.history) (ordinary : listener.winner = none)
    (delivered : ∃ s t, Paired server call ⟨h, .observe⟩ id.scope a b s t)
    (sent : ((ScopedTransport.viaGrpc call).send id.scope h .observe).toIO a =
      .ok (.ok (.observation (some snapshot))) b) :
    ∃ u t, ObservationLink listener server call id h a b u t ∧
      Matched listener.worker id h snapshot id.scope listener.route.claimant u t := by
  let checked := (ScopedTransport.viaGrpc call).send id.scope h .observe
  change EST.Out.ok (checked a).val (checked a).state =
    EST.Out.ok (.ok (.observation (some snapshot))) b at sent
  have received : checked a = ⟨.ok (.observation (some snapshot)), b⟩ := by
    cases run : checked a with
    | mk result after =>
      rw [run] at sent
      cases sent
      rfl
  obtain ⟨s, t, pair⟩ := delivered
  obtain ⟨u, permit, matched⟩ := ordinary_observation pair installed active received pinned ordinary
  exact ⟨u, t, ⟨s, pair, permit⟩, matched⟩

variable {ledger : Ledger id} {client : Client} {grant : Grant} {accept started completion}

/-- This accepted observation of a named client admits the precise
projected exchange. Other calls in the advance retain separate effects. -/
theorem ordinary_advance
    (installed : listener.Installed server) (active : id.scope.isEmpty = false)
    (pinned : listener.worker.ledgerIdentity = some id.history) (ordinary : listener.winner = none)
    (verified : Scoped.Origin → Prop)
    (via : NamedClient ledger (ScopedTransport.viaGrpc call) client)
    (advance : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) started completion)) t)
    (delivered : ∀ a b, ((ScopedTransport.viaGrpc call).send id.scope grant.handle .observe).toIO a =
      .ok (.ok (.observation (some snapshot))) b →
      ∃ x y, Paired server call ⟨grant.handle, .observe⟩ id.scope a b x y) :
    Projection id ledger.observe (ScopedTransport.viaGrpc call) grant snapshot
      listener.worker id.scope listener.route.claimant verified
      (ObservationLink listener server call id grant.handle) := by
  exact advance_projection verified _ via advance fun a b sent =>
    match_response installed active pinned ordinary (delivered a b sent) sent

/-- The deployed joint SQLite route read supplies the exact scope before
the same attributed observation. The pairing concerns this observation
only, and the proof makes no claim about observations after replacement. -/
theorem ordinary_sqlite_advance {sqlite database : System.FilePath}
    (installed : listener.Installed server) (active : id.scope.isEmpty = false)
    (pinned : listener.worker.ledgerIdentity = some id.history) (ordinary : listener.winner = none)
    (verified : Scoped.Origin → Prop)
    (via : SQLiteClient ledger sqlite database (ScopedTransport.viaGrpc call) client)
    (advance : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) started completion)) t)
    (delivered : ∀ a b, ((ScopedTransport.viaGrpc call).send id.scope grant.handle .observe).toIO a =
      .ok (.ok (.observation (some snapshot))) b →
      ∃ x y, Paired server call ⟨grant.handle, .observe⟩ id.scope a b x y) :
    Projection id (pinnedRead id sqlite database) (ScopedTransport.viaGrpc call) grant snapshot
      listener.worker id.scope listener.route.claimant verified
      (ObservationLink listener server call id grant.handle) := by
  exact sqlite_advance_projection verified _ via advance fun a b sent =>
    match_response installed active pinned ordinary (delivered a b sent) sent

end Hydra.Controller.WorkerDispatch.Projected
