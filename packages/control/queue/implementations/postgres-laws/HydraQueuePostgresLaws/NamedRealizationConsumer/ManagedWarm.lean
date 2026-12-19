module

public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraCompletionApi.ReservedEvidence
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraWorker.WorkerDispatch
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorker.ExecutionAuthority.Observation
public import HydraWorkerSession.Protocol.WorkerControl.Exchange
public import HydraQueuePostgres.HeldRound.Cursor
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundationProof.WP
public import HydraQueue.DurableQueue.RequestRange
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorker.WorkerDispatch
import all HydraWorkerSession.Protocol.WorkerControl.Exchange
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraQueuePostgresLaws.HeldRound
public import HydraQueuePostgresLaws.HeldRound.Cursor
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraCompletionPostgresLaws.ResourceReserved.Decision

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm

open Hydra.Completion Hydra.Agent ResourceReservedPostgres

open Std.Do Hydra.WP

set_option experimental.vcgen true

/-- The last local check preserves every comparison coordinate and the
original named demand. The subsequent worker claim still decides Start. -/
public theorem Owner.checked_winner {owner : Owner} {pin row handle}
    {s t : ST.Internal.Void IO.RealWorld} (ok : owner.check pin row handle s = .ok () t) :
    row.call.request.claimant = owner.claimant ∧
    handle = ⟨row.call.key, row.call.operation, owner.claimant, row.assignment, row.call.request.descriptor⟩ ∧
    ∃ u view, owner.verify row s = .ok () u ∧
      Decision.read owner.writer pin owner.pool owner.limits row.call .managedWarm u = .ok view t ∧
      view.entry = .pending (some row.assignment) ∧ view.winner = some ⟨row, true⟩ ∧
      view.receipt = some (.recorded (.granted row.assignment)) ∧ view.charged = some true := by
  apply Triple.of_ok ok
  unfold check Owner.current Owner.decision
  vcgen
  · subst_vars; grind
  · subst_vars; grind
  · subst_vars
    exact ⟨_, _, by assumption, by assumption, by grind, by grind, by grind, by grind⟩

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {owner : Owner} {pin : LedgerLineage} {row : HeldPage.Row}
  {handle h : Control.DispatchHandle} {client : WorkerDispatch.Client}
  {s t a b : Token} {command : Control.Command}

private theorem connect_send_eq (owner : Owner) (pin : LedgerLineage) (row : HeldPage.Row) :
    ∀ h cmd q,
      ({ send := fun h command => do
          let __do_lift ← EIO.toBaseIO (owner.check pin row h)
          match __do_lift with
          | .error cause => pure (.error (.unobserved cause))
          | _ => owner.transport.send owner.scope h command } : WorkerDispatch.Client).send h cmd q =
      match owner.check pin row h q with
      | .error cause u => ⟨.error (.unobserved cause), u⟩
      | .ok _ u => owner.transport.send owner.scope h cmd u := by
  intro h cmd q
  cases hchk : owner.check pin row h q with
  | error cause u =>
    apply Triple.BaseIO_of
    vcgen <;> grind
  | ok _ u =>
    cases hsend : owner.transport.send owner.scope h cmd u with
    | mk val state =>
      apply Triple.BaseIO_of
      vcgen <;> grind

/-- Each call uses the state returned by its own check, including
transport failures and refused commands. -/
public theorem Owner.connected (ok : owner.connect pin row handle s = .ok client t) :
    (∃ u, owner.check pin row handle s = .ok () u ∧ owner.challenge u = .ok true t) ∧
    ∀ h cmd q, client.send h cmd q =
      match owner.check pin row h q with
      | .error cause u => ⟨.error (.unobserved cause), u⟩
      | .ok _ u => owner.transport.send owner.scope h cmd u := by
  apply Triple.of_ok ok
  unfold Owner.connect
  vcgen
  · subst_vars
    exact ⟨_, by assumption, by assumption⟩
  · subst_vars
    exact connect_send_eq owner pin row _ _ _

/-- A client yielding a reply passed the challenge and used a separate
verification and charged winner read at this command. The two checks
can observe different directory revisions and worker instances. -/
public theorem Owner.command_checked {reply : Control.Reply}
    (ok : owner.connect pin row handle s = .ok client t)
    (sent : (client.send h command).toIO a = .ok (.ok reply) b) :
    (∃ u, owner.check pin row handle s = .ok () u ∧ owner.challenge u = .ok true t) ∧
    h = handle ∧ row.call.request.claimant = owner.claimant ∧
    h = ⟨row.call.key, row.call.operation, owner.claimant, row.assignment, row.call.request.descriptor⟩ ∧
    ∃ u v view, owner.verify row a = .ok () u ∧
      Decision.read owner.writer pin owner.pool owner.limits row.call .managedWarm u = .ok view v ∧
      view.entry = .pending (some row.assignment) ∧ view.winner = some ⟨row, true⟩ ∧
      view.receipt = some (.recorded (.granted row.assignment)) ∧ view.charged = some true ∧
      (owner.transport.send owner.scope handle command).toIO v = .ok (.ok reply) b := by
  obtain ⟨⟨x, checked, challenge⟩, run⟩ := connected ok
  rw [BaseIO.toIO_eq_ok] at sent
  rw [run] at sent
  cases again : owner.check pin row h a with
  | error => rw [again] at sent; cases sent
  | ok result v =>
    cases result
    obtain ⟨same, exactHandle, u, view, verified, read, pending, winner, receipt, charged⟩ :=
      Owner.checked_winner again
    have equal := exactHandle.trans (Owner.checked_winner checked).2.1.symm
    refine ⟨⟨x, checked, challenge⟩, equal, same, exactHandle, u, v, view,
      verified, read, pending, winner, receipt, charged, ?_⟩
    rw [again] at sent
    rw [BaseIO.toIO_eq_ok, ← equal]
    exact sent

/-- If route verification now fails for the challenged dispatch, the
command ends at that verification, before the winner read or transport. -/
public theorem Owner.command_refused {cause : IO.Error}
    (ok : owner.connect pin row handle s = .ok client t)
    (failed : owner.verify row a = .error cause b) :
    client.send handle command a = ⟨.error (.unobserved cause), b⟩ := by
  obtain ⟨⟨_, checked, _⟩, run⟩ := connected ok
  obtain ⟨same, exactHandle, _⟩ := Owner.checked_winner checked
  have stop : owner.check pin row handle a = .error cause b := by
    unfold Owner.check
    simp only [same, exactHandle, and_self, ↓reduceIte]
    rw [EIO.bind_of_error _ failed]
  rw [run, stop]

open Hydra.Protocol.WorkerControl

open ExecutionAuthority (Worker)

variable {grant : WorkerDispatch.Grant} {c : Token}

/-- With a pending reply, a route failure at Start returns the verifier's
own failure and final world, independently of the evidence policy. -/
public theorem Owner.start_refused {cause : IO.Error}
    (ok : owner.connect pin row grant.handle s = .ok client t)
    (bound : WorkerDispatch.Sent client grant.handle .bind (.binding .bound) t a)
    (seen : WorkerDispatch.Sent client grant.handle .observe
      (.observation (some ⟨.pending, none⟩)) a b)
    (failed : owner.verify row b = .error cause c) (accept : Control.Evidence → IO Bool) :
    client.advance grant accept t = .ok (.error (.command .start (.unobserved cause))) c := by
  have stop := Owner.command_refused (command := .start) ok failed
  unfold WorkerDispatch.Client.advance
  rw [WorkerDispatch.continue_ok (WorkerDispatch.bind_of_sent bound)]
  simp only [↓reduceIte]
  rw [WorkerDispatch.continue_ok (WorkerDispatch.observe_of_sent seen rfl)]
  simp only [Option.any_some, beq_self_eq_true, ↓reduceIte]
  have refused : (WorkerDispatch.Client.call client grant .start).run b =
      .ok (.error (.command .start (.unobserved cause))) c := by
    apply Triple.ok_of
    unfold WorkerDispatch.Client.call
    dsimp only [ExceptT.run, ExceptT.mk]
    vcgen <;> simp_all [Except.mapError]
  rw [ExceptT.run_bind, EIO.bind_of_ok _ refused]
  apply Triple.ok_of
  vcgen

/-- Label each round by its own origin. -/
public def PendingExchange (verified : Scoped.Origin → Prop) (first second : Scoped.Origin) : Prop :=
  ∃ finish, Exchange.network.MTr
    (Exchange.initial verified first first .pending [.bind, .observe])
    (Exchange.labels first .pending [(.bind, .pending)] ++
      Exchange.labels second .pending [(.observe, .pending)]) finish ∧
    Exchange.completed first .pending finish

/-- The last controller reply must still name the first origin. -/
public theorem pending_exchange_iff (verified : Scoped.Origin → Prop) (first second : Scoped.Origin) :
    PendingExchange verified first second ↔ first = second := by
  constructor
  · rintro ⟨finish, run, done⟩
    obtain ⟨front, before, cmd, after, eq, _⟩ := Exchange.last_observation run done.1
    have last := congrArg List.getLast? eq
    simp [Exchange.labels] at last
    exact last.1.symm
  · rintro rfl
    obtain ⟨events, finish, run, done, log, cmds, rfl, _, chain⟩ :=
      Exchange.realizes (verified := verified) (o := first)
        (.cons (.rebound .pending (by decide)) (.cons (.observed .pending) (.nil .pending)))
    rcases log with _ | ⟨⟨x,p⟩, _ | ⟨⟨y,q⟩, _ | _⟩⟩ <;> simp at cmds
    obtain ⟨rfl, rfl⟩ := cmds
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨next, _⟩ := List.isChain_cons_cons.mp tail
    cases step
    cases next
    exact ⟨finish, run, done⟩

/-- Pair the two actual checked transports with independently witnessed
worker calls. Bind must be a rebind at pending. Attribution of these
calls and protection of their order are deployment premises. -/
public theorem Owner.pending_rebind {Output Decision : Type}
    {first second : Worker UInt64 UInt64 String Output Decision}
    {x y : String} {prior priorEnd i j k l : Token}
    (ok : owner.connect pin row grant.handle s = .ok client t)
    (bound : WorkerDispatch.Sent client grant.handle .bind (.binding .bound) t a)
    (seen : WorkerDispatch.Sent client grant.handle .observe
      (.observation (some ⟨.pending, none⟩)) a b)
    (binding : ∀ v, (owner.transport.send owner.scope grant.handle .bind).toIO v =
        .ok (.ok (.binding .bound)) a →
      first.ledgerIdentity = some x ∧ first.bind grant.handle i = .ok .bound j ∧
      ∃ value, first.observe grant.handle prior = .ok (some value) priorEnd ∧ value.phase = .pending)
    (observing : ∀ v, (owner.transport.send owner.scope grant.handle .observe).toIO v =
        .ok (.ok (.observation (some ⟨.pending, none⟩))) b →
      second.ledgerIdentity = some y ∧
      ∃ value, second.observe grant.handle k = .ok (some value) l ∧ value.phase = .pending)
    (verified : Scoped.Origin → Prop) :
    first.bind grant.handle i = .ok .bound j ∧
    (∃ rows, first.CacheRead prior rows ∧ (grant.handle, .pending) ∈ rows) ∧
    (∃ rows, second.CacheRead k rows ∧ (grant.handle, .pending) ∈ rows) ∧
    (PendingExchange verified (x, grant.handle) (y, grant.handle) ↔
      first.ledgerIdentity = second.ledgerIdentity) := by
  obtain ⟨_, _, _, _, _, v, _, _, _, _, _, _, _, sent⟩ := Owner.command_checked ok bound
  obtain ⟨_, _, _, _, _, w, _, _, _, _, _, _, _, replied⟩ := Owner.command_checked ok seen
  obtain ⟨left, rebound, _, earlier, pending⟩ := binding v sent
  obtain ⟨right, value, read, phase⟩ := observing w replied
  obtain ⟨old, cached, held⟩ := Worker.observe_cache earlier
  rw [pending] at held
  obtain ⟨rows, cache, entry⟩ := Worker.observe_cache read
  rw [phase] at entry
  refine ⟨rebound, ⟨old, cached, held⟩, ⟨rows, cache, entry⟩, ?_⟩
  simp [pending_exchange_iff, left, right]

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm
