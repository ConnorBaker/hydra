module

public import HydraWorker.ExecutionAuthority.Observation
public import HydraQueue.NamedRealizationConsumer
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerSession.Protocol.WorkerControl.Exchange
public import HydraFoundationProof.WP
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraAuthorityLaws.Execution.GrantAuthorization
public import HydraRegistryLaws.GrantRecoveryTrace
public import HydraWorker.WorkerDispatch.Grant
public import HydraWorkerLaws.Protocol.NamedAuthority
public import HydraAuthorityLaws.Execution.ExecutionAuthority
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraQueue.NamedRealizationConsumer
import all HydraWorkerSession.Protocol.WorkerControl.Exchange
import all HydraWorker.WorkerDispatch.Grant
import all HydraWorkerLaws.WorkerDispatch.RecoveredReport
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraRegistryLaws.GrantRecoveryTrace
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthorityLaws.Execution.BackendSubstitution
import all HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraWorkerLaws.WorkerDispatch.Observation

/-! A single positive observation, projected at its cache read, plus grant
start-interval and replay laws. The controller and worker do not share a world
token; matching their calls requires independent delivery, deployment and
history evidence. -/

namespace Hydra.Controller.WorkerDispatch.Projected

open Hydra.Controller.NamedRealizationConsumer (Identity Ledger checkedClient verifyObserved)
open Hydra.Agent
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.Control (DispatchHandle Reply Snapshot)
open Hydra.Protocol.WorkerControl
open Hydra.WorkerExecution (Phase)
open Hydra.WP Std.WP

/-- The concrete generic client independently verifies both ledger handles
before observing their shared authority and activation. -/
public def NamedClient {id : Identity} (ledger : Ledger id) (tr : ScopedTransport) (client : Client) :
    Prop := client = ledger.client tr

-- A setup can perform extra checks. It cannot bypass the route read,
-- comparison with the pinned identity, or the checked transport.
private def Checked {id : Identity} (ledger : Ledger id) (tr : ScopedTransport) (client : Client) : Prop :=
  ∃ setup : IO Unit, client = checkedClient id (setup >>= fun _ => verifyObserved id ledger.observe) tr

private theorem NamedClient.checked {id : Identity} {ledger : Ledger id} {tr : ScopedTransport}
    {client : Client} (via : NamedClient ledger tr client) : Checked ledger tr client := by
  cases via; refine ⟨(do ledger.store.authority.lineage.forM (·.verify); ledger.journal.lineage.forM (·.verify)), ?_⟩
  unfold Hydra.Controller.NamedRealizationConsumer.Ledger.client Ledger.verify
  congr 1; funext s; exact congrFun (bind_assoc _ _ _).symm s

private theorem named (id : Identity) (check : IO Unit) (tr : ScopedTransport) (h : DispatchHandle)
    (c : Command) (r : Reply) (s t : World) (call : Sent (checkedClient id check tr) h c r s t) :
    ∃ u, check s = .ok () u ∧ (tr.send id.scope h c).toIO u = .ok (.ok r) t := by
  unfold Sent checkedClient at call; dsimp only at call; rw [BaseIO.toIO_eq_ok, BaseIO.bind_eq] at call
  cases checked : check s with
  | error => simp [EIO.toBaseIO_eq_error.mpr checked, BaseIO.pure_eq] at call
  | ok x u => rw [EIO.toBaseIO_eq_ok.mpr checked] at call; exact ⟨u, by cases x; rfl, BaseIO.toIO_eq_ok.mpr call⟩

private theorem route_ok {id : Identity} {read : IO (String × Option String)} {s u : World}
    (verified : verifyObserved id read s = .ok () u) :
    ReservationScope.valid id.scope ∧ read s = .ok (id.history, some id.scope) u := by
  apply Triple.of_ok verified; unfold verifyObserved; set_option experimental.vcgen true in vcgen <;> simp_all

private theorem checked_scope {id : Identity} (ledger : Ledger id) (tr : ScopedTransport) (h : DispatchHandle)
    (c : Command) (r : Reply) (s t : World) {client : Client} (via : Checked ledger tr client) (call : Sent client h c r s t) :
    Hydra.Agent.ReservationScope.valid id.scope ∧ ∃ v u, ledger.observe v = .ok (id.history, some id.scope) u ∧
      (tr.send id.scope h c).toIO u = .ok (.ok r) t := by
  obtain ⟨_, rfl⟩ := via; obtain ⟨_, checked, called⟩ := named id _ tr h c r s t call
  obtain ⟨_, _, _, post'⟩ := EIO.bind_ok checked; obtain ⟨valid, read⟩ := route_ok post'
  exact ⟨valid, _, _, read, called⟩

/-- A compatible phase and a positive guard on an activated worker route.
The supplied history must refer to the same ledger domain. Phase agreement
alone says nothing about the local reply or which invocation produced it. -/
@[expose] public def Matched {Output Decision : Type}
    (worker : Worker UInt64 UInt64 String Output Decision) (id : Identity)
    (handle : DispatchHandle) (snapshot : Snapshot) (activation : String) (allowed : UInt64)
    (serverStart serverEnd : World) : Prop :=
  ReservationScope.permitsWorker worker.ledgerIdentity (some id.history) (some activation)
    allowed handle.dispatch.claimant id.scope = true ∧
  ∃ seen, worker.observe handle serverStart = .ok (some seen) serverEnd ∧ seen.phase = snapshot.phase

private theorem singleton (verified : Scoped.Origin → Prop) (o : Scoped.Origin) (p : Phase) :
    ∃ finish, Exchange.network.MTr (Exchange.initial verified o o p [.observe])
      (Exchange.labels o p [(.observe, p)]) finish ∧ Exchange.completed o p finish := by
  obtain ⟨_, finish, run, complete, log, commands, rfl, last, _⟩ :=
    Exchange.realizes (o := o) (verified := verified) (.cons (.observed p) (.nil p))
  rcases log with _ | ⟨⟨c, q⟩, _ | _⟩
  · contradiction
  · simp at commands last; subst c q; exact ⟨finish, run, complete⟩
  · simp at commands

/-- The route observation immediately precedes this transport, whose
matched worker cache contains the handle and phase. The final exchange
has a projection at both endpoints. -/
public abbrev Projection {Output Decision : Type} (id : Identity)
    (observe : IO (String × Option String)) (tr : ScopedTransport) (grant : Grant)
    (snapshot : Snapshot) (worker : Worker UInt64 UInt64 String Output Decision)
    (activation : String) (allowed : UInt64) (verified : Scoped.Origin → Prop)
    (linked : World → World → World → World → Prop) : Prop :=
    ReservationScope.valid id.scope ∧ worker.ledgerIdentity = some id.history ∧
    activation = id.scope ∧ allowed = grant.handle.dispatch.claimant ∧
    (∃ x u v a b rows, observe x = .ok (id.history, some id.scope) u ∧
      (tr.send id.scope grant.handle .observe).toIO u = .ok (.ok (.observation (some snapshot))) v ∧
      linked u v a b ∧ Matched worker id grant.handle snapshot activation allowed a b ∧
      worker.CacheRead a rows ∧ (grant.handle, snapshot.phase) ∈ rows) ∧
    let o := (id.history, grant.handle)
    ∃ finish, Exchange.network.MTr (Exchange.initial verified o o snapshot.phase [.observe])
      (Exchange.labels o snapshot.phase [(.observe, snapshot.phase)]) finish ∧ Exchange.completed o snapshot.phase finish

private theorem advance_checked {id : Identity} {ledger : Ledger id} {tr : ScopedTransport}
    {client : Client} {grant : Grant} {accept snapshot started completion} {s t : World}
    {Output Decision : Type} {worker : Worker UInt64 UInt64 String Output Decision}
    {activation : String} {allowed : UInt64}
    (verified : Scoped.Origin → Prop) (linked : World → World → World → World → Prop) (via : Checked ledger tr client)
    (advance : client.advance grant accept s = .ok (.ok (.observed (some snapshot) started completion)) t)
    (paired : ∀ u v, (tr.send id.scope grant.handle .observe).toIO u = .ok (.ok (.observation (some snapshot))) v →
      ∃ a b, linked u v a b ∧ Matched worker id grant.handle snapshot activation allowed a b) :
    Projection id ledger.observe tr grant snapshot worker activation allowed verified linked := by
  obtain ⟨_, _, _, _, _, observed, _⟩ := advance_observed advance
  obtain ⟨valid, _, _, route, sent⟩ := checked_scope _ _ _ _ _ _ _ via observed
  obtain ⟨a, b, pairing, matched⟩ := paired _ _ sent
  obtain ⟨owner, permitted⟩ := ReservationScope.permitsWorker_iff.mp matched.1
  obtain ⟨active, claimant⟩ := ReservationScope.permits_scoped_iff.mp permitted
  obtain ⟨_, read, phase⟩ := matched.2; obtain ⟨rows, cache, mem⟩ := Worker.observe_cache read; rw [phase] at mem
  exact ⟨valid, owner, active, claimant, ⟨_, _, _, a, b, rows, route, sent, pairing, matched, cache, mem⟩, singleton verified _ _⟩

/-- A positive advance using the named client has an exact final observation.
The caller supplies a relation between the two IO boundaries and a matching
worker observation under that relation. The corresponding cache read contains
the handle and phase. Both projected endpoints admit that singleton exchange.
A relation ignoring its arguments allows reuse of a past observation. Neither
causal delivery nor continuity with the other commands is established. -/
public theorem advance_projection {id : Identity} {ledger : Ledger id} {tr : ScopedTransport}
    {client : Client} {grant : Grant} {accept snapshot started completion} {s t : World}
    {Output Decision : Type} {worker : Worker UInt64 UInt64 String Output Decision}
    {activation : String} {allowed : UInt64}
    (verified : Scoped.Origin → Prop) (linked : World → World → World → World → Prop) (via : NamedClient ledger tr client)
    (advance : client.advance grant accept s = .ok (.ok (.observed (some snapshot) started completion)) t)
    (paired : ∀ u v, (tr.send id.scope grant.handle .observe).toIO u = .ok (.ok (.observation (some snapshot))) v →
      ∃ a b, linked u v a b ∧ Matched worker id grant.handle snapshot activation allowed a b) :
    Projection id ledger.observe tr grant snapshot worker activation allowed verified linked :=
  advance_checked verified linked via.checked advance paired

end Hydra.Controller.WorkerDispatch.Projected

/-! ### Grant start-interval and replay laws -/

namespace Hydra.Controller.WorkerDispatch

open Hydra.Completion Hydra.Agent.ExecutionAuthority Hydra.Controller.GrantRecoveryTrace
open Hydra.AuthorityHandoff (State)
open Relation (ReflTransGen)
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP

local notation "Log" => Journal UInt64 UInt64 String
local notation "Authority" => State (Journal.Command UInt64 UInt64 String)

variable {c : GrantProposal.Call UInt64 UInt64 String} {o : Ordered c}
  {before after : Authority} {snapshot : Log} {epoch : Nat}

private theorem issued {n : Nat} (h : o.Covered snapshot) (won : o.receipt = .granted n) :
    (Journal.recover (o.order.map ConcurrentGrants.Invocation.call)).pendingDispatch c.key =
      some ⟨c.operation, c.request.claimant, n, c.request.descriptor⟩ := by
  have pass : (o.before.authority.assign c.key c.request.expected).1 = some n := by
    unfold Ordered.receipt at won; cases eq : (o.before.authority.assign c.key c.request.expected).1 <;> rw [eq] at won <;> cases won; rfl
  rw [Ordered.order, List.map_append, List.map_singleton]
  exact (congrArg (fun s : GrantRecovery.State UInt64 UInt64 String => s.pendingDispatch c.key)
    (congrArg Prod.snd (Journal.commit_refines (o.prior.map ConcurrentGrants.Invocation.call) (.grant c.key c.operation c.request)))).trans
    (o.before.fresh_grant_dispatch c.key c.operation c.request n h.fresh pass)

private theorem interval {start finish : Log} {h : DispatchHandle}
    (prior : start.recover.pendingDispatch h.key = some h.dispatch) (extension : start <+: finish)
    (pending : finish.recover.authority h.key = .pending (some h.dispatch.assignment)) :
    ∀ mid : Log, start <+: mid → mid <+: finish → mid.recover.pendingDispatch h.key = some h.dispatch := by
  obtain ⟨current, latest, expected, record⟩ := GrantRecovery.State.pending_iff_record.mp prior
  have steps := Journal.Failover.steps_of_prefix extension
  have same := CompletionHistory.same_latest steps (k := h.key) (by simp [Authorized.StateOf.assignmentCount, current, pending])
  have exactDispatch := GrantRecovery.State.pending_iff_record.mpr ⟨pending, same.trans latest, expected, GrantRecovery.State.records_survive_steps steps record⟩
  exact fun _ early late => GrantRecovery.State.pending_of_later (Journal.Failover.steps_of_prefix late)
    (GrantRecovery.State.records_survive_steps (Journal.Failover.steps_of_prefix early) record) exactDispatch

open Hydra.Agent.NamedAuthority
open Hydra.Protocol.NamedAuthority (Delivered start_claim served_claim)

end Hydra.Controller.WorkerDispatch
