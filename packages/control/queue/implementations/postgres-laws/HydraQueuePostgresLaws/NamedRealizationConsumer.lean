module

public import HydraQueuePostgres.NamedRealizationConsumer
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraCompletionPostgres.Evidence.Activation
public import HydraCompletionApi.ReservedEvidence
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorker.WorkerDispatch
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorker.ExecutionAuthority.Observation
public import HydraWorkerSession.Protocol.WorkerControl.Exchange
public import HydraQueuePostgres.HeldRound.Cursor
public import HydraQueue.NamedRealizationConsumer
public import HydraQueue.DurableQueue.RequestRange
public import HydraFoundationProof.WP
import all HydraCompletionPostgres.Evidence.Activation
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraCompletionPostgres.ResourceReserved
import all HydraQueuePostgres.NamedRealizationConsumer
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorker.WorkerDispatch
import all HydraWorkerSession.Protocol.WorkerControl.Exchange
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.HeldRound
public import HydraCompletionPostgresLaws.ResourceReserved.Decision
public import HydraWorkerLaws.WorkerDispatch.Grant
public import HydraWorkerLaws.ExecutionAuthority.Observation

namespace Hydra.Controller.NamedRealizationConsumer.Postgres

set_option experimental.vcgen true

open Hydra.WP Std.WP

section Top

open Hydra.Completion Hydra.Agent DurableQueue ResourceReservedPostgres

open Hydra.Completion.Postgres.Evidence (Activation ManagedPool)

local notation "Config" => PostgresAdmission.Identity.Config

local notation "Scope" => PostgresRegistration.Cursor.Scope

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

variable {source writer : Tx} {c : Config} {t : Target} {pool : ManagedPool}
  {call dst : Call} {item : PostgresAdmission.Expected}
  {a b : World}

/-- Translation changes the claimant and removes the charge wrapper.
It preserves the complete inner launch, key and comparison operation. -/
public theorem projected (ok : project t call = .ok dst) :
    firstRealization ≤ call.key.request ∧ call.key.generation = 0 ∧
    call.request.expected = none ∧ call.request.claimant = t.claimant ∧
    ∃ inner work, LaunchDescriptor.NamedCapacity.interpret call.request.descriptor = .ok (inner, work) ∧
      dst = ⟨call.key, call.operation, ⟨0, none, inner⟩⟩ ∧ work.storeDir = some "/nix/store" ∧
      work.originStore = some "local" ∧ work.targetStore = some "local" := by
  unfold project at ok
  split at ok <;> try contradiction
  rename_i h
  cases parsed : LaunchDescriptor.NamedCapacity.interpret call.request.descriptor with
  | error _ => simp [parsed, Bind.bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨inner, work⟩ := pair
    simp only [parsed, bind, Except.bind] at ok
    split at ok <;> try contradiction
    cases ok; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, inner, work, rfl, rfl, by assumption⟩

/-- The pending original comparison owns the charge at the guarded
read. Registration agreement is checked separately before this cut. -/
public theorem checked (ok : check source writer c t call item a = .ok () b) :
    let s := PostgresAdmission.Identity.scope source writer c
    ∃ intent u v view, item.entry = .realization intent ∧ item.worker = t.worker ∧
      PostgresAdmission.Identity.recover source writer c call a = .ok (some item) u ∧
      PostgresEnrollment.check (PostgresAdmission.atKey (PostgresAdmission.Identity.read source c) call)
        s.binding c.limits item.entry item.id t.worker call none u = .ok true v ∧
      decision source writer c t call v = .ok view b ∧
      view.entry = .pending (some 0) ∧ view.receipt = some (.recorded (.granted 0)) ∧
      view.charged = some true := by
  apply Triple.of_ok ok
  unfold check enrollment
  vcgen
  · cases h : item.entry <;> grind

/-- The returned worker handle comes from an exact first-slot receipt,
after retention and two successful checks on the named authority. -/
public theorem reserved {grant}
    (ok : reserve source writer c t pool call item a = .ok grant b) :
    let s := PostgresAdmission.Identity.scope source writer c
    ∃ dst u bound v w x answer y z,
      project t call = .ok dst ∧ check source writer c t call item a = .ok () u ∧
      (t.activation s).retain pool dst (input s call item) u = .ok bound v ∧
      bound.reserve v = .ok () w ∧ check source writer c t call item w = .ok () x ∧
      bound.grant x = .ok answer y ∧
      bound.receipt y =
        .ok (some (.recorded (.granted 0))) z ∧
      grant.handle = ⟨dst.key, ⟨dst.operation, dst.request.claimant, 0, dst.request.descriptor⟩⟩ ∧
      bound.dispatch z = .ok (some grant.handle.dispatch) b := by
  apply Triple.of_ok ok
  unfold reserve
  vcgen
  subst_vars
  obtain ⟨assignment, receipt, handle⟩ :=
    (WorkerDispatch.recover_iff _ _ _).mp (by assumption)
  have h0 : assignment = 0 := by grind
  subst h0
  exact ⟨_, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, receipt, handle, by grind⟩

/-- A successful observation is paired with this exact Bind and Observe,
followed by another check of the two authorities. -/
public theorem bound {transport : WorkerDispatch.ScopedTransport} {snapshot}
    (ok : bindWorker source writer c t pool transport call item a = .ok snapshot b) :
    ∃ grant u v w x, reserve source writer c t pool call item a = .ok grant u ∧
      check source writer c t call item u = .ok () v ∧
      (transport.send t.token grant.handle .bind).toIO v = .ok (.ok (.binding .bound)) w ∧
      (transport.send t.token grant.handle .observe).toIO w =
        .ok (.ok (.observation (some snapshot))) x ∧ snapshot.replyFitsPhase ∧
      recheck source writer c t pool call item grant x = .ok () b := by
  apply Triple.of_ok ok
  unfold bindWorker
  vcgen
  subst_vars
  exact ⟨_, _, _, _, _, by assumption, by assumption,
    BaseIO.toIO_eq_ok.mpr (by assumption), BaseIO.toIO_eq_ok.mpr (by assumption),
    by assumption, by assumption⟩

/-- The final slot observation reuses the exact input without creating
another reservation or advancing the worker. -/
public theorem rechecked {grant}
    (ok : recheck source writer c t pool call item grant a = .ok () b) :
    let s := PostgresAdmission.Identity.scope source writer c
    ∃ dst u bound v, project t call = .ok dst ∧
      check source writer c t call item a = .ok () u ∧
      (t.activation s).reopen pool dst (input s call item) u = .ok bound v ∧
      grant.handle.key = dst.key ∧ bound.dispatch v = .ok (some grant.handle.dispatch) b := by
  apply Triple.of_ok ok
  unfold recheck
  vcgen
  exact ⟨_, _, _, _, by assumption, by assumption, by assumption, by grind, by grind⟩

end Top

namespace ManagedWarm

open Hydra.Completion Hydra.Agent ResourceReservedPostgres

/-- The last local check preserves every comparison coordinate and the
original named demand. The subsequent worker claim still decides Start. -/
public theorem Owner.checked_winner {owner : Owner} {pin row handle}
    {s t : World} (ok : owner.check pin row handle s = .ok () t) :
    row.call.request.claimant = owner.claimant ∧
    handle = ⟨row.call.key, row.call.operation, owner.claimant, row.assignment, row.call.request.descriptor⟩ ∧
    ∃ u view, owner.verify row s = .ok () u ∧
      Decision.read owner.writer pin owner.pool owner.limits row.call .managedWarm u = .ok view t ∧
      view.entry = .pending (some row.assignment) ∧ view.winner = some ⟨row, true⟩ ∧
      view.receipt = some (.recorded (.granted row.assignment)) ∧ view.charged = some true := by
  apply Triple.of_ok ok; unfold check Owner.current Owner.decision; vcgen
  · subst_vars; grind
  · subst_vars; grind
  · subst_vars; exact ⟨_, _, by assumption, by assumption, by grind, by grind, by grind, by grind⟩

variable {owner : Owner} {pin : LedgerLineage} {row : HeldPage.Row}
  {handle h : Control.DispatchHandle} {client : WorkerDispatch.Client}
  {s t a b : World} {command : Control.Command}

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
  | error => apply Triple.BaseIO_of; vcgen <;> grind
  | ok _ u => cases owner.transport.send owner.scope h cmd u; apply Triple.BaseIO_of; vcgen <;> grind

/-- Each call uses the state returned by its own check, including
transport failures and refused commands. -/
public theorem Owner.connected (ok : owner.connect pin row handle s = .ok client t) :
    (∃ u, owner.check pin row handle s = .ok () u ∧ owner.challenge u = .ok true t) ∧
    ∀ h cmd q, client.send h cmd q =
      match owner.check pin row h q with
      | .error cause u => ⟨.error (.unobserved cause), u⟩
      | .ok _ u => owner.transport.send owner.scope h cmd u := by
  apply Triple.of_ok ok; unfold Owner.connect; vcgen <;> subst_vars
  · exact ⟨_, by assumption, by assumption⟩
  · exact connect_send_eq owner pin row _ _ _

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
  rw [BaseIO.toIO_eq_ok, run] at sent
  cases again : owner.check pin row h a with
  | error => rw [again] at sent; cases sent
  | ok result v =>
    cases result
    obtain ⟨same, exactHandle, u, view, verified, read, pending, winner, receipt, charged⟩ := Owner.checked_winner again
    have equal := exactHandle.trans (Owner.checked_winner checked).2.1.symm
    rw [again] at sent; dsimp only at sent; rw [equal, ← BaseIO.toIO_eq_ok] at sent
    exact ⟨⟨x, checked, challenge⟩, equal, same, exactHandle, u, v, view,
      verified, read, pending, winner, receipt, charged, sent⟩

/-- If route verification now fails for the challenged dispatch, the
command ends at that verification, before the winner read or transport. -/
public theorem Owner.command_refused {cause : IO.Error}
    (ok : owner.connect pin row handle s = .ok client t)
    (failed : owner.verify row a = .error cause b) :
    client.send handle command a = ⟨.error (.unobserved cause), b⟩ := by
  obtain ⟨⟨_, checked, _⟩, run⟩ := connected ok
  obtain ⟨same, exactHandle, _⟩ := Owner.checked_winner checked
  rw [run]; unfold Owner.check; simp only [same, exactHandle, and_self, ↓reduceIte, EIO.bind_of_error _ failed]

open Hydra.Protocol.WorkerControl

open ExecutionAuthority (Worker)

variable {grant : WorkerDispatch.Grant} {c : World}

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
    apply Triple.ok_of; unfold WorkerDispatch.Client.call; dsimp only [ExceptT.run, ExceptT.mk]
    vcgen <;> simp_all [Except.mapError]
  rw [ExceptT.run_bind, EIO.bind_of_ok _ refused]; apply Triple.ok_of; vcgen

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
    have last := congrArg List.getLast? eq; simp [Exchange.labels] at last; exact last.1.symm
  · rintro rfl
    obtain ⟨events, finish, run, done, log, cmds, rfl, _, chain⟩ :=
      Exchange.realizes (verified := verified) (o := first)
        (.cons (.rebound .pending (by decide)) (.cons (.observed .pending) (.nil .pending)))
    rcases log with _ | ⟨⟨x,p⟩, _ | ⟨⟨y,q⟩, _ | _⟩⟩ <;> simp at cmds
    obtain ⟨rfl, rfl⟩ := cmds
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨next, _⟩ := List.isChain_cons_cons.mp tail
    cases step; cases next; exact ⟨finish, run, done⟩

/-- Pair the two actual checked transports with independently witnessed
worker calls. Bind must be a rebind at pending. Attribution of these
calls and protection of their order are deployment premises. -/
public theorem Owner.pending_rebind {Output Decision : Type}
    {first second : Worker UInt64 UInt64 String Output Decision}
    {x y : String} {prior priorEnd i j k l : World}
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
  obtain ⟨old, cached, held⟩ := Worker.observe_cache earlier; rw [pending] at held
  obtain ⟨rows, cache, entry⟩ := Worker.observe_cache read; rw [phase] at entry
  refine ⟨rebound, ⟨old, cached, held⟩, ⟨rows, cache, entry⟩, ?_⟩
  simp [pending_exchange_iff, left, right]

end ManagedWarm

end Hydra.Controller.NamedRealizationConsumer.Postgres
