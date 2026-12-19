module

public import HydraWorker.ExecutionAuthority.Observation
public import HydraQueue.NamedRealizationConsumer
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerSession.Protocol.WorkerControl.Exchange
import HydraFoundationProof.WP
import all HydraQueue.NamedRealizationConsumer
import all HydraWorkerSession.Protocol.WorkerControl.Exchange
public import HydraWorkerLaws.ExecutionAuthority.Observation

/-! A single positive observation, projected at its cache read. The
controller and worker do not share a world token. Matching their calls
requires independent delivery, deployment and history evidence. -/

namespace Hydra.Controller.WorkerDispatch.Projected

open Hydra.Controller.NamedRealizationConsumer (Identity Ledger checkedClient verifyObserved)
open Hydra.Agent
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.Control (DispatchHandle Reply Snapshot)
open Hydra.Protocol.WorkerControl
open Hydra.WorkerExecution (Phase)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem base_bind {α β : Type} (x : BaseIO α) (f : α → BaseIO β) (s : Token) :
    (x >>= f) s = f (x s).val (x s).state := by
  cases hx : x s with
  | mk a t =>
    cases hf : f a t with
    | mk b u =>
      apply Triple.BaseIO_of
      vcgen <;> grind

private theorem io_bind_assoc {α β γ : Type} (x : IO α) (f : α → IO β) (g : β → IO γ) (s : Token) :
    ((x >>= f) >>= g) s = (x >>= fun a => f a >>= g) s := by
  cases hx : x s with
  | error e u =>
    rw [EIO.bind_of_error _ (EIO.bind_of_error _ hx), EIO.bind_of_error _ hx]
  | ok a u =>
    have hxf : (x >>= f) s = f a u := EIO.bind_of_ok _ hx
    rw [EIO.bind_of_ok _ hx]
    cases hf : f a u with
    | error e v =>
      rw [EIO.bind_of_error _ (by rw [hxf, hf]), EIO.bind_of_error _ hf]
    | ok b v =>
      rw [EIO.bind_of_ok _ (by rw [hxf, hf]), EIO.bind_of_ok _ hf]

end

/-- The concrete generic client independently verifies both ledger handles
before observing their shared authority and activation. -/
public def NamedClient {id : Identity} (ledger : Ledger id) (tr : ScopedTransport) (client : Client) :
    Prop := client = ledger.client tr

/-- Each ledger and transport determine a client satisfying the premise. -/
public theorem named_client {id : Identity} (ledger : Ledger id) (tr : ScopedTransport) :
    ∃ client, NamedClient ledger tr client :=
  ⟨ledger.client tr, rfl⟩

-- A setup can perform extra checks. It cannot bypass the route read,
-- comparison with the pinned identity, or the checked transport.
private def Checked {id : Identity} (ledger : Ledger id) (tr : ScopedTransport) (client : Client) :
    Prop := ∃ setup : IO Unit,
      client = checkedClient id (setup >>= fun _ => verifyObserved id ledger.observe) tr

private theorem NamedClient.checked {id : Identity} {ledger : Ledger id} {tr : ScopedTransport}
    {client : Client} (via : NamedClient ledger tr client) : Checked ledger tr client := by
  cases via
  refine ⟨(do ledger.store.authority.lineage.forM (·.verify)
              ledger.journal.lineage.forM (·.verify)), ?_⟩
  unfold Hydra.Controller.NamedRealizationConsumer.Ledger.client Ledger.verify
  congr 1
  funext s
  exact (io_bind_assoc _ _ _ s).symm

private theorem named (id : Identity) (check : IO Unit) (tr : ScopedTransport) (h : DispatchHandle)
    (c : Command) (r : Reply) (s t : Token)
    (call : Sent (checkedClient id check tr) h c r s t) :
    ∃ u, check s = .ok () u ∧ (tr.send id.scope h c).toIO u = .ok (.ok r) t := by
  unfold Sent checkedClient at call
  dsimp only at call
  rw [BaseIO.toIO_eq_ok, base_bind] at call
  cases checked : check s with
  | error cause u =>
    rw [EIO.toBaseIO_eq_error.mpr checked] at call
    dsimp only at call
    have hp : (pure (Except.error (.unobserved cause)) : BaseIO (Except Hydra.Agent.Control.Failure Reply)) u =
        ⟨.error (.unobserved cause), u⟩ := by
      apply Triple.BaseIO_of
      set_option experimental.vcgen true in
      vcgen
    rw [hp] at call
    cases call
  | ok x u =>
    rw [EIO.toBaseIO_eq_ok.mpr checked] at call
    dsimp only at call
    rw [← BaseIO.toIO_eq_ok] at call
    exact ⟨u, by cases x; rfl, call⟩

private theorem route_ok {id : Identity} {read : IO (String × Option String)} {s u : Token}
    (verified : verifyObserved id read s = .ok () u) :
    ReservationScope.valid id.scope ∧ read s = .ok (id.history, some id.scope) u := by
  unfold verifyObserved at verified
  obtain ⟨seen, v, read, done⟩ := bind_ok.mp verified
  split at done
  · rename_i good
    obtain ⟨rfl, valid⟩ := (show seen = (id.history, some id.scope) ∧ _ from by simpa using good)
    rw [pure_apply] at done
    cases done
    exact ⟨valid, read⟩
  · have hthrow : ∀ e, (throw e : IO Unit) v = .error e v := by
      intro e
      apply Triple.error_of
      set_option experimental.vcgen true in
      vcgen
    rw [hthrow] at done
    cases done

private theorem checked_scope {id : Identity} (ledger : Ledger id) (tr : ScopedTransport) (h : DispatchHandle)
    (c : Command) (r : Reply) (s t : Token)
    {client : Client} (via : Checked ledger tr client) (call : Sent client h c r s t) :
    Hydra.Agent.ReservationScope.valid id.scope ∧
    ∃ v u, ledger.observe v = .ok (id.history, some id.scope) u ∧
      (tr.send id.scope h c).toIO u = .ok (.ok r) t := by
  obtain ⟨setup, rfl⟩ := via
  obtain ⟨u, checked, called⟩ := named id _ tr h c r s t call
  obtain ⟨_, _, _, post'⟩ := bind_ok.mp checked
  obtain ⟨valid, read⟩ := route_ok post'
  exact ⟨valid, _, _, read, called⟩

/-- Verification succeeds and the observed route supplies the scope passed
to the transport. This does not identify the remote peer. -/
public theorem observed_scope {id : Identity} (ledger : Ledger id) (tr : ScopedTransport) (h : DispatchHandle)
    (c : Command) (r : Reply) (s t : Token)
    {client : Client} (via : NamedClient ledger tr client) (call : Sent client h c r s t) :
    Hydra.Agent.ReservationScope.valid id.scope ∧
    ∃ v u, ledger.observe v = .ok (id.history, some id.scope) u ∧
      (tr.send id.scope h c).toIO u = .ok (.ok r) t := by
  exact checked_scope ledger tr h c r s t via.checked call

/-- A compatible phase and a positive guard on an activated worker route.
The supplied history must refer to the same ledger domain. Phase agreement
alone says nothing about the local reply or which invocation produced it. -/
@[expose] public def Matched {Output Decision : Type}
    (worker : Worker UInt64 UInt64 String Output Decision) (id : Identity)
    (handle : DispatchHandle) (snapshot : Snapshot) (activation : String) (allowed : UInt64)
    (serverStart serverEnd : Token) : Prop :=
  ReservationScope.permitsWorker worker.ledgerIdentity (some id.history) (some activation)
    allowed handle.dispatch.claimant id.scope = true ∧
  ∃ seen, worker.observe handle serverStart = .ok (some seen) serverEnd ∧
    seen.phase = snapshot.phase

private theorem singleton (verified : Scoped.Origin → Prop) (o : Scoped.Origin) (p : Phase) :
    ∃ finish, Exchange.network.MTr (Exchange.initial verified o o p [.observe])
      (Exchange.labels o p [(.observe, p)]) finish ∧ Exchange.completed o p finish := by
  obtain ⟨events, finish, run, complete, log, commands, rfl, last, _⟩ :=
    Exchange.realizes (o := o) (verified := verified) (.cons (.observed p) (.nil p))
  rcases log with _ | ⟨⟨c,q⟩, _ | _⟩
  · contradiction
  · simp at commands last
    subst c q
    exact ⟨finish, run, complete⟩
  · simp at commands

/-- Independent projected observations do not entail a single session.
Two caches can share a ledger lineage and dispatch. If the first reports
active, no intervening commands at aligned origins can account for a
subsequent pending observation at the same origin, even with verification. -/
public theorem overlapping_observations {accept : Scoped.Route → Prop}
    (aligned : Scoped.Aligned accept) (verified : Scoped.Origin → Prop) (o : Scoped.Origin) :
    (∀ phase : Phase, ∃ finish,
      Exchange.network.MTr (Exchange.initial verified o o phase [.observe])
        (Exchange.labels o phase [(.observe, phase)]) finish ∧
      Exchange.completed o phase finish) ∧
    ¬ ∃ first last : Scoped.Route, ∃ s u v t events,
      first.target = o ∧ last.target = o ∧
      (Scoped.session accept verified).Tr s ⟨first, .observe, .active, .active⟩ u ∧
      (Scoped.session accept verified).MTr u events v ∧
      (Scoped.session accept verified).Tr v ⟨last, .observe, .pending, .pending⟩ t := by
  refine ⟨singleton verified o, ?_⟩
  rintro ⟨first, last, s, u, v, t, events, rfl, same, started, steps, pending⟩
  have active : u first.target = .active := (Scoped.observed_at_target aligned started).2
  have stale : v last.target = .pending := (Scoped.observed_at_target aligned pending).1
  have trace := Scoped.project_trace aligned first.target steps
  rw [same] at stale
  rw [active, stale] at trace
  exact no_second_start trace rfl

/-- The route observation immediately precedes this transport, whose
matched worker cache contains the handle and phase. The final exchange
has a projection at both endpoints. -/
public abbrev Projection {Output Decision : Type} (id : Identity)
    (observe : IO (String × Option String)) (tr : ScopedTransport) (grant : Grant)
    (snapshot : Snapshot) (worker : Worker UInt64 UInt64 String Output Decision)
    (activation : String) (allowed : UInt64) (verified : Scoped.Origin → Prop)
    (linked : Token → Token → Token → Token → Prop) : Prop :=
    ReservationScope.valid id.scope ∧ worker.ledgerIdentity = some id.history ∧
    activation = id.scope ∧ allowed = grant.handle.dispatch.claimant ∧
    (∃ x u v a b rows, observe x = .ok (id.history, some id.scope) u ∧
      (tr.send id.scope grant.handle .observe).toIO u = .ok (.ok (.observation (some snapshot))) v ∧
      linked u v a b ∧ Matched worker id grant.handle snapshot activation allowed a b ∧
      worker.CacheRead a rows ∧ (grant.handle, snapshot.phase) ∈ rows) ∧
    let o := (id.history, grant.handle)
    ∃ finish, Exchange.network.MTr (Exchange.initial verified o o snapshot.phase [.observe])
      (Exchange.labels o snapshot.phase [(.observe, snapshot.phase)]) finish ∧
        Exchange.completed o snapshot.phase finish

private theorem advance_checked {id : Identity} {ledger : Ledger id} {tr : ScopedTransport}
    {client : Client} {grant : Grant} {accept snapshot started completion} {s t : Token}
    {Output Decision : Type} {worker : Worker UInt64 UInt64 String Output Decision}
    {activation : String} {allowed : UInt64}
    (verified : Scoped.Origin → Prop)
    (linked : Token → Token → Token → Token → Prop)
    (via : Checked ledger tr client)
    (advance : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) started completion)) t)
    (paired : ∀ u v, (tr.send id.scope grant.handle .observe).toIO u =
        .ok (.ok (.observation (some snapshot))) v →
      ∃ a b, linked u v a b ∧ Matched worker id grant.handle snapshot activation allowed a b) :
    Projection id ledger.observe tr grant snapshot worker activation allowed verified linked := by
  obtain ⟨_, _, _, _, _, observed, _⟩ := advance_observed advance
  obtain ⟨valid, _, _, route, sent⟩ := checked_scope _ _ _ _ _ _ _ via observed
  obtain ⟨a, b, pairing, matched⟩ := paired _ _ sent
  obtain ⟨owner, permitted⟩ := ReservationScope.permitsWorker_iff.mp matched.1
  obtain ⟨active, claimant⟩ := ReservationScope.permits_scoped_iff.mp permitted
  obtain ⟨seen, read, phase⟩ := matched.2
  obtain ⟨rows, cache, mem⟩ := Worker.observe_cache read
  rw [phase] at mem
  exact ⟨valid, owner, active, claimant,
    ⟨_, _, _, a, b, rows, route, sent, pairing, matched, cache, mem⟩, singleton verified _ _⟩

/-- A positive advance using the named client has an exact final observation.
The caller supplies a relation between the two IO boundaries and a matching
worker observation under that relation. The corresponding cache read contains
the handle and phase. Both projected endpoints admit that singleton exchange.
A relation ignoring its arguments allows reuse of a past observation. Neither
causal delivery nor continuity with the other commands is established. -/
public theorem advance_projection {id : Identity} {ledger : Ledger id} {tr : ScopedTransport}
    {client : Client} {grant : Grant} {accept snapshot started completion} {s t : Token}
    {Output Decision : Type} {worker : Worker UInt64 UInt64 String Output Decision}
    {activation : String} {allowed : UInt64}
    (verified : Scoped.Origin → Prop)
    (linked : Token → Token → Token → Token → Prop)
    (via : NamedClient ledger tr client)
    (advance : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) started completion)) t)
    (paired : ∀ u v, (tr.send id.scope grant.handle .observe).toIO u =
        .ok (.ok (.observation (some snapshot))) v →
      ∃ a b, linked u v a b ∧ Matched worker id grant.handle snapshot activation allowed a b) :
    Projection id ledger.observe tr grant snapshot worker activation allowed verified linked := by
  exact advance_checked verified linked via.checked advance paired

end Hydra.Controller.WorkerDispatch.Projected
