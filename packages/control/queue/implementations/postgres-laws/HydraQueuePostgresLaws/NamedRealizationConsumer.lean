module

public import HydraQueuePostgres.NamedRealizationConsumer
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgres.NamedRealizationConsumer.Execution
public import HydraQueuePostgres.NamedRealizationConsumer.Round
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraQueuePostgres.RegistrationAdmission.PlacementSet
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraCompletionPostgres.Evidence.Activation
public import HydraCompletionApi.ReservedEvidence
public import HydraWorker.Control
public import HydraWorker.ReservationScope.Core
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
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionPostgres.ResourceReserved.Decision
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionPostgres.Evidence
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.RegistrationAdmission.PlacementSet
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.NamedRealizationConsumer
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import all HydraQueuePostgres.NamedRealizationConsumer.Execution
import all HydraQueuePostgres.NamedRealizationConsumer.Round
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorker.WorkerDispatch
import all HydraWorkerSession.Protocol.WorkerControl.Exchange
import all HydraQueue.NamedRealizationConsumer
public import HydraQueuePostgresLaws.JointRealizationConsumer
public import HydraCompletionPostgresLaws.Store
public import HydraWorkerLaws.WorkerDispatch.Grant
public import HydraWorkerLaws.ExecutionAuthority.Observation

namespace Hydra.Controller.NamedRealizationConsumer.Postgres

set_option experimental.vcgen true

open Hydra.WP Std.WP Hydra.Completion Hydra.Agent DurableQueue ResourceReservedPostgres

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

section Top

open Hydra.Completion.Postgres.Evidence (Activation ManagedPool)

local notation "Config" => PostgresAdmission.Identity.Config
local notation "Scope" => PostgresRegistration.Cursor.Scope

variable {source writer : Tx} {c : Config} {t : Target} {pool : ManagedPool}
  {call dst : Call} {item : PostgresAdmission.Expected} {a b : World}

/-- Translation changes the claimant and removes the charge wrapper.
It preserves the complete inner launch, key and comparison operation. -/
public theorem projected (ok : project t call = .ok dst) :
    firstRealization ≤ call.key.request ∧ call.key.generation = 0 ∧
    call.request.expected = none ∧ call.request.claimant = t.claimant ∧
    ∃ inner work, LaunchDescriptor.NamedCapacity.interpret call.request.descriptor = .ok (inner, work) ∧
      dst = ⟨call.key, call.operation, ⟨0, none, inner⟩⟩ ∧ work.storeDir = some "/nix/store" ∧
      work.originStore = some "local" ∧ work.targetStore = some "local" := by
  unfold project at ok; split at ok <;> try contradiction
  rename_i h
  cases parsed : LaunchDescriptor.NamedCapacity.interpret call.request.descriptor with
  | error => simp [parsed, Bind.bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨inner, work⟩ := pair; simp only [parsed, bind, Except.bind] at ok
    split at ok <;> [cases ok; contradiction]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, inner, work, rfl, rfl, by assumption⟩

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
  apply Triple.of_ok ok; unfold check enrollment; vcgen; cases h : item.entry <;> grind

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
  apply Triple.of_ok ok; unfold reserve; vcgen; subst_vars
  obtain ⟨assignment, receipt, handle⟩ := (WorkerDispatch.recover_iff _ _ _).mp (by assumption)
  obtain rfl : assignment = 0 := by grind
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
  apply Triple.of_ok ok; unfold bindWorker; vcgen; subst_vars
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
  apply Triple.of_ok ok; unfold recheck; vcgen
  exact ⟨_, _, _, _, by assumption, by assumption, by assumption, by grind, by grind⟩

end Top

namespace ManagedWarm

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
  apply Triple.of_ok ok; unfold check Owner.current Owner.decision; vcgen <;> grind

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
  intro h cmd q; cases hchk : owner.check pin row h q with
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
  obtain ⟨⟨x, checked, challenge⟩, run⟩ := connected ok; rw [BaseIO.toIO_eq_ok, run] at sent
  cases again : owner.check pin row h a with
  | error => rw [again] at sent; cases sent
  | ok result v =>
    cases result
    obtain ⟨same, exactHandle, u, view, verified, read, pending, winner, receipt, charged⟩ := Owner.checked_winner again
    have equal := exactHandle.trans (Owner.checked_winner checked).2.1.symm
    rw [again] at sent; dsimp only at sent; rw [equal, ← BaseIO.toIO_eq_ok] at sent
    exact ⟨⟨x, checked, challenge⟩, equal, same, exactHandle, u, v, view, verified, read, pending, winner, receipt, charged, sent⟩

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
  rw [WorkerDispatch.continue_ok (WorkerDispatch.bind_of_sent bound)]; simp only [↓reduceIte]
  rw [WorkerDispatch.continue_ok (WorkerDispatch.observe_of_sent seen rfl)]; simp only [Option.any_some, beq_self_eq_true, ↓reduceIte]
  have refused : (WorkerDispatch.Client.call client grant .start).run b = .ok (.error (.command .start (.unobserved cause))) c := by
    apply Triple.ok_of; unfold WorkerDispatch.Client.call; dsimp only [ExceptT.run, ExceptT.mk]; vcgen <;> simp_all [Except.mapError]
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
    obtain ⟨_, _, _, _, eq, _⟩ := Exchange.last_observation run done.1
    have last := congrArg List.getLast? eq; simp [Exchange.labels] at last; exact last.1.symm
  · rintro rfl
    obtain ⟨_, finish, run, done, log, cmds, rfl, _, chain⟩ :=
      Exchange.realizes (verified := verified) (o := first) (.cons (.rebound .pending (by decide)) (.cons (.observed .pending) (.nil .pending)))
    rcases log with _ | ⟨⟨x,p⟩, _ | ⟨⟨y,q⟩, _ | _⟩⟩ <;> simp at cmds; obtain ⟨rfl, rfl⟩ := cmds
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp chain; obtain ⟨next, _⟩ := List.isChain_cons_cons.mp tail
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
  obtain ⟨left, rebound, _, earlier, pending⟩ := binding v sent; obtain ⟨right, value, read, phase⟩ := observing w replied
  obtain ⟨old, cached, held⟩ := Worker.observe_cache earlier; rw [pending] at held
  obtain ⟨rows, cache, entry⟩ := Worker.observe_cache read; rw [phase] at entry
  refine ⟨rebound, ⟨old, cached, held⟩, ⟨rows, cache, entry⟩, ?_⟩; simp [pending_exchange_iff, left, right]

end ManagedWarm

section Execution

namespace Execution

open Hydra.Completion.Postgres.Evidence (ManagedPool Input)

/-- No command result by itself is sufficient to begin checking closure. -/
public theorem retirement_ready {held reply} :
    retirement held reply = .ok true ↔ held = false := by
  cases held <;> [exact iff_of_true rfl rfl; (simp only [retirement, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split <;> simp)]

/-- Waiting for a held slot requires an observed phase or a busy reply. -/
public theorem retirement_wait {held reply} (wait : retirement held reply = .ok false) :
    held = true ∧ ((∃ phase, reply = .ok (.unconfirmed (some phase)) ∧
      phase ≠ .quiescent ∧ phase ≠ .settled) ∨
      reply = .ok (.settlement .busy)) := by
  unfold retirement at wait; split at wait <;> [cases wait; refine ⟨by grind, ?_⟩]
  split at wait <;> first | contradiction | exact .inl ⟨_, rfl, by decide, by decide⟩ | exact .inr rfl

/-- Even a positive worker reply cannot override a retained charge. -/
public theorem afterRetire_ready {dst : Call} {i : Input dst} {reply a b}
    (ok : afterRetire i reply a = .ok true b) : i.held 0 a = .ok false b := by
  apply Triple.of_ok ok; unfold afterRetire; vcgen; grind [retirement_ready]

variable {a b : World} {j : Job} {policy : Policy} {result : Closed}

/-- Recovery yields an exact winning comparison at assignment zero. -/
public theorem recovered {dst : Call} {i : Input dst} {grant}
    (ok : recover j dst i a = .ok grant b) :
    i.receipt a = .ok (some (.recorded (.granted 0))) b ∧
      grant.handle = ⟨dst.key, ⟨dst.operation, dst.request.claimant, 0, dst.request.descriptor⟩⟩ := by
  apply Triple.of_ok ok; unfold recover; vcgen <;>
    (subst_vars; obtain ⟨n, receipt, handle⟩ := (WorkerDispatch.recover_iff i.store dst _).mp (by assumption)
     cases (by grind : n = 0); first | exact receipt | exact handle)

/-- The managed authority identifies the occurrence and the positive
drain observation for this retired claim. -/
public theorem quiet {h evidence}
    (ok : drained j h a = .ok evidence b) :
    ∃ u managed claim,
      j.pool.journal.read h.key h.dispatch a = .ok .retiredClaimed u ∧
      j.pool.journal.managed = some managed ∧
      managed.read h.key h.dispatch u = .ok (some claim) b ∧
      claim.identity = evidence.identity ∧ claim.quiescence = some evidence.evidence := by
  apply Triple.of_ok ok; unfold drained; vcgen; subst_vars
  exact ⟨_, _, _, by assumption, by assumption, by assumption, rfl, by assumption⟩

/-- One chain of destination observations suffices even after a crash
has destroyed all local worker state. The actual receipt validator and
the managed provider's quiescence evidence remain explicit. -/
public theorem closure (ok : closed j policy a = .ok result b) :
    ∃ dst, ∃ i : Input dst, ∃ u grant v w x y,
      project j.target j.call = .ok dst ∧ j.openInput dst a = .ok i u ∧
      recover j dst i u = .ok grant v ∧ result.handle = grant.handle ∧
      i.authority v = .ok (.terminal 0 .succeeded) w ∧
      i.read w = .ok (.terminal (.succeeded result.receipt)) x ∧
      policy.accepts result.handle result.receipt ∧
      drained j result.handle x = .ok result.quiet y ∧ i.held 0 y = .ok false b := by
  apply Triple.of_ok ok; unfold closed completed; vcgen; subst_vars
  exact ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, rfl,
    by assumption, by assumption, by assumption, by assumption, by grind⟩

/-- Successful guarded reopening of the original named store. -/
public def Opened (j : Job) (store : ResourceReservation.Store) (a b : World) : Prop :=
  j.store a = .ok store b

/-- The destination receipt, quiescence and release precede the
original decision. A second terminal read precedes source release,
and the final read confirms both success and absence of the charge. -/
public theorem settled (ok : settle j policy a = .ok result b) :
    ∃ u before v, ∃ store : ResourceReservation.Store, ∃ w answer x terminal y released z after,
      closed j policy a = .ok result u ∧ original j u = .ok before v ∧ Opened j store v w ∧
      store.authority.resolve j.call.key j.target.claimant 0 .succeeded w = .ok answer x ∧
      (answer = .committed ∨ answer = .alreadyCommitted) ∧
      original j x = .ok terminal y ∧ terminal.entry = .terminal 0 .succeeded ∧
      store.authority.release j.call.key 0 y = .ok released z ∧ original j z = .ok after b ∧
      after.entry = .terminal 0 .succeeded ∧ after.charged = some false := by
  apply Triple.of_ok ok; unfold settle; vcgen; subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
    by assumption, by grind, by assumption, by grind, by assumption, by assumption, by grind, by grind⟩

/-- The controller's exact Start exchange at the last local check. -/
public def Started (j : Job) (grant : WorkerDispatch.Grant) (tr : WorkerDispatch.ScopedTransport)
    (reply : Control.Reply) (a b : World) : Prop :=
  ((worker j grant tr).send grant.handle .start).toIO a = .ok (.ok reply) b

/-- An observed successful Start reply requires a fresh verification on
the command path, after Bind and Observe, before the scoped transport. -/
public theorem started {grant tr reply} (ok : Started j grant tr reply a b) :
    ∃ u, recheck j.source j.writer j.config j.target j.pool j.call j.item grant a = .ok () u ∧
      (tr.send j.target.token grant.handle .start).toIO u = .ok (.ok reply) b := by
  apply Triple.of_ok ok; unfold worker active; vcgen <;> [ (subst_vars; exact ⟨_, by assumption, BaseIO.toIO_eq_ok.mpr (by assumption)⟩) ; (exfalso; grind) ]

private theorem failedStep {x : ExceptT WorkerDispatch.Error IO α}
    {f : α → ExceptT WorkerDispatch.Error IO β} {why} {s t : World}
    (failed : x.run s = .ok (.error why) t) :
    (x >>= f).run s = .ok (.error why) t := by
  rw [ExceptT.run_bind, EIO.bind_of_ok _ failed]; apply Triple.ok_of; vcgen

private theorem call_error {client : WorkerDispatch.Client} {grant : WorkerDispatch.Grant}
    {cmd : Control.Command} {why : Control.Failure} {s t : World}
    (lost : (client.send grant.handle cmd).toIO s = .ok (.error why) t) :
    (WorkerDispatch.Client.call client grant cmd).run s = .ok (.error (.command cmd why)) t := by
  apply Triple.ok_of; unfold WorkerDispatch.Client.call; dsimp only [ExceptT.run, ExceptT.mk]
  rw [BaseIO.toIO_eq_ok] at lost; vcgen <;> simp_all [Except.mapError]

private theorem visit_of_advance {dst : Call} {i : Input dst} {grant : WorkerDispatch.Grant}
    {tr : WorkerDispatch.ScopedTransport} {u v w x y z : World} {inner work}
    (choice : project j.target j.call = .ok dst) (opened : j.openInput dst a = .ok i u)
    (saved : recover j dst i u = .ok grant v) (pending : i.authority v = .ok (.pending (some 0)) w)
    (parsed : LaunchDescriptor.NamedCapacity.interpret j.call.request.descriptor = .ok (inner, work))
    (before : recheck j.source j.writer j.config j.target j.pool j.call j.item grant w = .ok () x)
    (prepared : policy.prepare grant.handle x = .ok () y)
    (after : recheck j.source j.writer j.config j.target j.pool j.call j.item grant y = .ok () z) :
    (∀ why r, (∀ accept, (worker j grant tr).advance grant accept z = .ok (.error why) r) →
      visit j policy tr a = .error (IO.userError (unavailable why)) r) ∧
    (∀ st r t, st = none ∨ st = some .started →
      (∀ accept, (worker j grant tr).advance grant accept z =
        .ok (.ok (.observed (some ⟨.active, none⟩) st none)) r) →
      IO.eprintln s!"managed request {j.call.key.request} awaiting result ({repr Hydra.WorkerExecution.Phase.active})" r = .ok () t →
      visit j policy tr a = .ok none t) := by
  have go : ∀ {res : EST.Out IO.Error IO.RealWorld Unit},
      advance j policy (worker j grant tr) grant w = res →
      visit j policy tr a = match res with | .ok () endW => .ok none endW | .error e endW => .error e endW := by
    intro res hadv; cases res with
    | ok _ endW => apply Triple.ok_of; unfold visit drive; rw [choice]; vcgen <;> grind
    | error e endW => apply Triple.error_of; unfold visit drive; rw [choice]; vcgen <;> grind
  refine ⟨fun why r h => go (res := .error (IO.userError (unavailable why)) r) ?_,
      fun st r t hst h logged => go (res := .ok () t) ?_⟩
  · apply Triple.error_of; unfold advance active; rw [parsed]; vcgen <;> grind
  · apply Triple.ok_of; unfold advance active; rw [parsed]; rcases hst with rfl | rfl <;> vcgen <;> grind

/-- Reconstruct the exact first Bind from a pending destination after a
controller restart. Preparation separates two authorization checks. If
the scoped transport fails at Bind, this visit ends at its returned state.
This says nothing about the effect at the receiver or a later page advance. -/
public theorem pending_bind {dst : Call} {i : Input dst} {grant : WorkerDispatch.Grant}
    {u v w x y z : World} (tr : WorkerDispatch.ScopedTransport)
    (choice : project j.target j.call = .ok dst)
    (opened : j.openInput dst a = .ok i u)
    (saved : recover j dst i u = .ok grant v)
    (pending : i.authority v = .ok (.pending (some 0)) w)
    (before : recheck j.source j.writer j.config j.target j.pool j.call j.item grant w = .ok () x)
    (prepared : policy.prepare grant.handle x = .ok () y)
    (after : recheck j.source j.writer j.config j.target j.pool j.call j.item grant y = .ok () z) :
    i.receipt u = .ok (some (.recorded (.granted 0))) v ∧
    ∃ inner work, LaunchDescriptor.NamedCapacity.interpret j.call.request.descriptor = .ok (inner, work) ∧
      grant.handle = ⟨j.call.key, ⟨j.call.operation, 0, 0, inner⟩⟩ ∧
      ∀ why t, (tr.send j.target.token grant.handle .bind).toIO z = .ok (.error why) t →
        ∃ cause, visit j policy tr a = .error cause t := by
  obtain ⟨receipt, handle⟩ := recovered saved
  obtain ⟨_, _, _, _, inner, work, parsed, same, _⟩ := projected choice
  exact ⟨receipt, inner, work, parsed, by rw [handle, same], fun why t lost =>
    ⟨_, (visit_of_advance choice opened saved pending parsed before prepared after).1 _ t (fun _ => by
      unfold WorkerDispatch.Client.advance; apply failedStep; unfold WorkerDispatch.Client.bind
      apply failedStep; exact call_error lost)⟩⟩

private theorem guardedStart {answer} {grant : WorkerDispatch.Grant} {tr : WorkerDispatch.ScopedTransport}
    {s t u : World}
    (guard : recheck j.source j.writer j.config j.target j.pool j.call j.item grant s = .ok () t)
    (sent : (tr.send j.target.token grant.handle .start).toIO t = .ok answer u) :
    ((worker j grant tr).send grant.handle .start).toIO s = .ok answer u := by
  rw [BaseIO.toIO_eq_ok] at sent; apply Triple.ok_of; unfold worker active; vcgen <;> grind

/-- One successful bounded pending visit. The transport answers on this
activation and handle, including the final check just before Start. An
active worker with no result leaves settlement to another visit. -/
public theorem pending_started {dst : Call} {i : Input dst} {grant : WorkerDispatch.Grant}
    {u v w x y z bound seen checked issued reported : World} (tr : WorkerDispatch.ScopedTransport)
    (choice : project j.target j.call = .ok dst)
    (opened : j.openInput dst a = .ok i u)
    (saved : recover j dst i u = .ok grant v)
    (pending : i.authority v = .ok (.pending (some 0)) w)
    (before : recheck j.source j.writer j.config j.target j.pool j.call j.item grant w = .ok () x)
    (prepared : policy.prepare grant.handle x = .ok () y)
    (after : recheck j.source j.writer j.config j.target j.pool j.call j.item grant y = .ok () z)
    (binding : (tr.send j.target.token grant.handle .bind).toIO z = .ok (.ok (.binding .bound)) bound)
    (read : (tr.send j.target.token grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.pending, none⟩))) seen)
    (guard : recheck j.source j.writer j.config j.target j.pool j.call j.item grant seen = .ok () checked)
    (sent : (tr.send j.target.token grant.handle .start).toIO checked = .ok (.ok (.start .started)) issued)
    (running : (tr.send j.target.token grant.handle .observe).toIO issued =
      .ok (.ok (.observation (some ⟨.active, none⟩))) reported)
    (logged : IO.eprintln s!"managed request {j.call.key.request} awaiting result ({repr Hydra.WorkerExecution.Phase.active})"
      reported = .ok () b) :
    i.receipt u = .ok (some (.recorded (.granted 0))) v ∧
    (∃ inner work, LaunchDescriptor.NamedCapacity.interpret j.call.request.descriptor = .ok (inner, work) ∧
      grant.handle = ⟨j.call.key, ⟨j.call.operation, 0, 0, inner⟩⟩) ∧
    Started j grant tr (.start .started) seen issued ∧
    visit j policy tr a = .ok none b := by
  have start : Started j grant tr (.start .started) seen issued := guardedStart guard sent
  obtain ⟨_, _, _, _, inner, work, parsed, same, _⟩ := projected choice
  refine ⟨(recovered saved).1, ⟨inner, work, parsed, by rw [(recovered saved).2, same]⟩, start, ?_⟩
  refine (visit_of_advance choice opened saved pending parsed before prepared after).2
    (some .started) _ _ (.inr rfl) (fun _ => ?_) logged
  exact WorkerDispatch.advance_observed_iff.mpr
    ⟨rfl, bound, issued, reported, binding, ⟨⟨.pending, none⟩, seen, rfl, rfl, read, start⟩, running, rfl, rfl⟩

/-- A later successful visit for the same job must settle the recovered
handle. Its own reads witness an accepted receipt, drain of that handle,
slot release and the final uncharged named success. This does not assume
that charge observations alone imply a continuous hold. -/
public theorem recovered_settlement {dst : Call} {i : Input dst} {grant : WorkerDispatch.Grant}
    {u v : World} {tr : WorkerDispatch.ScopedTransport}
    (choice : project j.target j.call = .ok dst)
    (saved : recover j dst i u = .ok grant v)
    (done : visit j policy tr a = .ok (some result) b) :
    result.handle = grant.handle ∧ policy.accepts grant.handle result.receipt ∧
    ∃ issued retired observed finished view,
      settle j policy issued = .ok result b ∧
      drained j grant.handle retired = .ok result.quiet observed ∧
      original j finished = .ok view b ∧ view.entry = .terminal 0 .succeeded ∧
      view.charged = some false := by
  apply Triple.of_ok done; unfold visit; vcgen; all_goals try (exfalso; grind)
  all_goals
    subst_vars; rename_i issued r _ hsettle hr _; cases hr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, closed, _, _, _, _, _, _, _, final, success, free⟩ := settled hsettle
    obtain ⟨dst', _, _, _, _, _, _, _, same, _, again, handle, _, _, accepted, drain, _⟩ := closure closed
    rw [choice] at same; cases same
    have exactHandle := handle.trans ((recovered again).2.trans (recovered saved).2.symm)
    rw [exactHandle] at accepted drain
    first | exact exactHandle | exact accepted | exact ⟨_, _, _, _, _, hsettle, drain, final, success, free⟩

/-- A visit's own retained input, successful preparation and authorization
checks through a positive Bind. Different visits can use different clients
and world states, including while an earlier command is outstanding. -/
public def Bound (j : Job) (policy : Policy) (tr : WorkerDispatch.ScopedTransport)
    (grant : WorkerDispatch.Grant) (a z b : World) : Prop :=
  ∃ dst, ∃ i : Input dst, ∃ u v w x y,
    project j.target j.call = .ok dst ∧
    j.openInput dst a = .ok i u ∧
    recover j dst i u = .ok grant v ∧
    i.authority v = .ok (.pending (some 0)) w ∧
    recheck j.source j.writer j.config j.target j.pool j.call j.item grant w = .ok () x ∧
    policy.prepare grant.handle x = .ok () y ∧
    recheck j.source j.writer j.config j.target j.pool j.call j.item grant y = .ok () z ∧
    (tr.send j.target.token grant.handle .bind).toIO z = .ok (.ok (.binding .bound)) b

variable {grant : WorkerDispatch.Grant} {tr : WorkerDispatch.ScopedTransport} {z bound : World}

private theorem failedStart {client : WorkerDispatch.Client}
    {accept : Control.Evidence → IO Bool} {why : Control.Failure} {seen : World}
    (binding : (client.send grant.handle .bind).toIO z = .ok (.ok (.binding .bound)) bound)
    (read : (client.send grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.pending, none⟩))) seen)
    (lost : (client.send grant.handle .start).toIO seen = .ok (.error why) b) :
    client.advance grant accept z = .ok (.error (.command .start why)) b := by
  unfold WorkerDispatch.Client.advance
  rw [WorkerDispatch.continue_ok (WorkerDispatch.bind_of_sent binding)]; simp only [↓reduceIte]
  rw [WorkerDispatch.continue_ok (WorkerDispatch.observe_of_sent read rfl)]
  simp only [Option.any_some, beq_self_eq_true, ↓reduceIte]; exact failedStep (call_error lost)

/-- A successful last recheck followed by a lost response from the
actual scoped transport. The visit ends at the state of that send. -/
public theorem Bound.lost_start {seen checked : World} {cause : IO.Error}
    (prior : Bound j policy tr grant a z bound)
    (read : (tr.send j.target.token grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.pending, none⟩))) seen)
    (guard : recheck j.source j.writer j.config j.target j.pool j.call j.item grant seen = .ok () checked)
    (lost : (tr.send j.target.token grant.handle .start).toIO checked =
      .ok (.error (.unobserved cause)) b) :
    ∃ failure, visit j policy tr a = .error failure b := by
  obtain ⟨dst, i, u, v, w, x, y, choice, opened, saved, pending, before, prepared, after, binding⟩ := prior
  obtain ⟨_, _, _, _, inner, work, parsed, _⟩ := projected choice
  exact ⟨_, (visit_of_advance choice opened saved pending parsed before prepared after).1 _ b
    fun _ => failedStart binding read (guardedStart guard lost)⟩

/-- The peer has its own observations through Bind. It sees an active
worker with no output on its first Observe, and logs the resulting wait. -/
public def Watching (j : Job) (policy : Policy) (tr : WorkerDispatch.ScopedTransport)
    (grant : WorkerDispatch.Grant) (a b : World) : Prop :=
  ∃ z bound seen, Bound j policy tr grant a z bound ∧
    (tr.send j.target.token grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.active, none⟩))) seen ∧
    IO.eprintln s!"managed request {j.call.key.request} awaiting result ({repr Hydra.WorkerExecution.Phase.active})"
      seen = .ok () b

/-- The actual advance between the authorization and the active
observation. No control request for launch or completion is needed. -/
public def ObservedActive (j : Job) (policy : Policy) (tr : WorkerDispatch.ScopedTransport)
    (grant : WorkerDispatch.Grant) (a : World) : Prop :=
  ∃ z bound seen, Bound j policy tr grant a z bound ∧
    (tr.send j.target.token grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.active, none⟩))) seen ∧
    ∀ accept, (worker j grant tr).advance grant accept z =
      .ok (.ok (.observed (some ⟨.active, none⟩) none none)) seen

/-- Every such peer recovers the same slot-zero handle as the original
visit. Its control advance stops at Observe without Start or Complete.
The visit returns without settling. No order between peers is required. -/
public theorem Bound.watching {t : World} (prior : Bound j policy tr grant a z bound)
    {peerPolicy peerTransport peerGrant s}
    (peer : Watching j peerPolicy peerTransport peerGrant s t) :
    peerGrant.handle = grant.handle ∧
    ObservedActive j peerPolicy peerTransport peerGrant s ∧
    visit j peerPolicy peerTransport s = .ok none t := by
  obtain ⟨dst, _, _, _, _, _, _, choice, _, saved, _⟩ := prior
  obtain ⟨start, bound', seen, ready, observed, logged⟩ := peer
  obtain ⟨dst', i, u, v, w, x, y, chosen, opened, retained, pending, before, prepared, after, binding⟩ := ready
  have ready' : Bound j peerPolicy peerTransport peerGrant s start bound' :=
    ⟨dst', i, u, v, w, x, y, chosen, opened, retained, pending, before, prepared, after, binding⟩
  rw [choice] at chosen; cases chosen
  have step (accept : Control.Evidence → IO Bool) :
      (worker j peerGrant peerTransport).advance peerGrant accept start =
        .ok (.ok (.observed (some ⟨.active, none⟩) none none)) seen :=
    WorkerDispatch.advance_observed_iff.mpr ⟨rfl, bound', bound', seen, binding, ⟨by decide, rfl⟩, observed, rfl, rfl⟩
  obtain ⟨_, _, _, _, inner, work, parsed, _⟩ := projected choice
  exact ⟨(recovered retained).2.trans (recovered saved).2.symm, ⟨_, _, _, ready', observed, step⟩,
    (visit_of_advance choice opened retained pending parsed before prepared after).2 none _ _ (.inl rfl) step logged⟩

/-- A delayed Start may overlap any number of independently scheduled
peers. All peers that see an active attempt wait on the original handle.
A separate successful close must accept the same handle and read both
its drain evidence and uncharged named success. No token from a peer
is required to follow the state of the delayed transport. -/
public theorem Bound.interrupted {seen checked : World} {cause : IO.Error}
    (prior : Bound j policy tr grant a z bound)
    (read : (tr.send j.target.token grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.pending, none⟩))) seen)
    (guard : recheck j.source j.writer j.config j.target j.pool j.call j.item grant seen = .ok () checked)
    (lost : (tr.send j.target.token grant.handle .start).toIO checked =
      .ok (.error (.unobserved cause)) b) :
    (∃ failure, visit j policy tr a = .error failure b) ∧
    (∀ p transport g s t, Watching j p transport g s t →
      g.handle = grant.handle ∧ ObservedActive j p transport g s ∧
      visit j p transport s = .ok none t) ∧
    ∀ p transport s t closed, visit j p transport s = .ok (some closed) t →
      closed.handle = grant.handle ∧ p.accepts grant.handle closed.receipt ∧
      ∃ retired observed finished view,
        drained j grant.handle retired = .ok closed.quiet observed ∧
        original j finished = .ok view t ∧ view.entry = .terminal 0 .succeeded ∧
        view.charged = some false := by
  refine ⟨prior.lost_start read guard lost, fun _ _ _ _ _ peer => prior.watching peer,
    fun p transport s t closed done => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, choice, _, saved, _⟩ := prior
  obtain ⟨handle, accepted, _, _, _, _, _, _, quiet, final⟩ := recovered_settlement choice saved done
  exact ⟨handle, accepted, _, _, _, _, quiet, final⟩

end Execution

end Execution

section Round

open Hydra.Completion.Postgres.Evidence (ManagedPool)

namespace Round

variable (r : Round)

/-- The first slot was recovered from retained evidence, or an absent
comparison was followed by a successful exact reservation. -/
public def Prepared (j : Execution.Job) (dst : Call) (a b : World) : Prop :=
  let s := PostgresAdmission.Identity.scope j.source j.writer j.config
  ∃ i u, (j.target.activation s).retain j.pool dst (input s j.call j.item) a = .ok i u ∧
    (i.receipt u = .ok (some (.recorded (.granted 0))) b ∨
      ∃ v grant, i.receipt u = .ok none v ∧
        reserve j.source j.writer j.config j.target j.pool j.call j.item v = .ok grant b)

private theorem ensured {j dst a b} (ok : ensure j dst a = .ok () b) : Prepared j dst a b := by
  apply Triple.of_ok ok; unfold ensure; vcgen <;> subst_vars <;>
    first | exact ⟨_, _, by assumption, .inr ⟨_, _, by assumption, by assumption⟩⟩ | exact ⟨_, _, by assumption, .inl (by assumption)⟩

/-- The source and reverse binding were checked before reading the exact
activation on the configured slot history. These are separate observations. -/
public theorem verified {a b : World} (ok : r.verify a = .ok () b) :
    ∃ u pin, (PostgresAdmission.Identity.scope r.source r.writer r.config).binding.verify a = .ok () u ∧
      r.pool.pool.store.lineage = some pin ∧ pin.identity = r.target.history ∧
      r.pool.readActivation u = .ok r.target.token b := by
  apply Triple.of_ok ok; unfold verify; cases hp : r.pool.pool.store.lineage with
  | none => vcgen
  | some pin => vcgen; simp only [hp] at *; exact ⟨_, pin, by assumption, rfl, by grind, by grind⟩

private theorem original_decision {j view a b} (ok : Execution.original j a = .ok view b) :
    view.receipt = some (.recorded (.granted 0)) ∧
    (view.entry = .pending (some 0) ∨ view.entry = .terminal 0 .succeeded) := by
  apply Triple.of_ok ok; unfold Execution.original; vcgen <;> grind

/-- An individual successful visit uses the retained owner, original
charge and exact projected work, even when the worker has released its slot. -/
public theorem visited {row : r.Wake} {a b : World} (ok : r.visit row a = .ok () b) :
    row.assignment = 0 ∧ row.call.request.claimant = r.target.claimant ∧
    ∃ dst item u view v,
      project r.target row.call = .ok dst ∧
      PostgresAdmission.Identity.recover r.source r.writer r.config row.call a = .ok (some item) u ∧
      item.worker = r.target.worker ∧
      Execution.original (r.job row item) u = .ok view v ∧ view.charged = some true ∧
      view.receipt = some (.recorded (.granted 0)) ∧
      ((view.entry = .pending (some 0) ∧ ∃ w result, Prepared (r.job row item) dst v w ∧
        Execution.visit (r.job row item) r.policy r.transport w = .ok result b) ∨
       (view.entry = .terminal 0 .succeeded ∧ ∃ result,
        Execution.settle (r.job row item) r.policy v = .ok result b)) := by
  apply Triple.of_ok ok; unfold visit; vcgen
  · grind
  · exact (projected (by assumption)).2.2.2.1
  · subst_vars; exact ⟨_, _, _, _, _, by assumption, by assumption, by grind, by assumption, by assumption,
      (original_decision (by assumption)).1, .inl ⟨by grind, _, _, ensured (by assumption), by assumption⟩⟩
  · grind
  · exact (projected (by assumption)).2.2.2.1
  · subst_vars; exact ⟨_, _, _, _, _, by assumption, by assumption, by grind, by assumption, by assumption,
      (original_decision (by assumption)).1, .inr ⟨(original_decision (by assumption)).2.resolve_left (by grind), _, by assumption⟩⟩

/-- The installed reader and common round use the same owner and verify
the same endpoints before opening and after joining all visits. -/
public theorem reopened {batch a b} (ok : r.runOnce batch a = .ok () b) :
    ∃ u held v tx, r.verify a = .ok () u ∧
      r.openSource batch u = .ok held v ∧
      HeldRound.Postgres.Cursor.openSource tx
        ⟨role r.target, r.config.pin, r.config.pool, r.config.limits, .ordinary⟩ batch u = .ok held v ∧
      HeldRound.run held r.visit r.verify true v = .ok () b := by
  apply Triple.of_ok ok; unfold runOnce; vcgen; subst_vars
  exact ⟨_, _, _, guarded r.writer r.scope r.target, by assumption, by assumption, by assumption, by assumption⟩

end Round

end Round

namespace ManagedObservation

open Hydra.Agent.Control PostgresAdmission Std.Do
open RealizationHandoff (SelectedIntent)

section Base

/-- A successful observation uses the exact retained selection and checked
placement, then reads the managed decision under that same roster. -/
public def Confirmed (r : Reader) (item : SelectedIntent) (call : Decision.Call)
    (s : World) (view : Decision.View) (t : World) : Prop :=
    let orig := originalCall call
    (∃ original u v, r.enrollment orig s = .ok (some original) u ∧
      original.entry = .realization item ∧
      PostgresEnrollment.check (r.registration orig) r.scope.binding r.config.limits
        (.realization item) original.id original.worker orig none u = .ok true v ∧
      Decision.read r.tx r.config.pin r.config.pool r.config.limits call .managedWarm v = .ok view t) ∧
    (view.winner = none ∨
      (view.winner.map (·.row.call) = some call ∧
       view.receipt = some (.recorded (.granted (expectedAssignment call)))))

/-- The progress reader confirms the original selection and comparison. -/
public theorem observed {r : Reader} {item call s view t}
    (ok : progress r item call s = .ok view t) :
    Confirmed r item call s view t := by
  apply Triple.of_ok ok; unfold progress; vcgen; subst_vars
  exact ⟨⟨_, _, _, by assumption, by assumption, by assumption, by assumption⟩, by assumption⟩

/-- Successful authority belongs to the exact first call. Its charge
reports the hold at the decision read, independently of logical success. -/
public theorem winner {r : Reader} {item call s view t assignment}
    (ok : progress r item call s = .ok view t)
    (success : view.entry = .terminal assignment .succeeded) :
    ∃ grant, view.winner = some grant ∧ grant.row.call = call ∧
      grant.row.assignment = assignment ∧ assignment = expectedAssignment call ∧
      view.charged = some grant.held := by
  obtain ⟨⟨_, _, _, _, _, _, read⟩, matched⟩ := observed ok
  have valid := Decision.read_consistent read
  rcases matched with absent | ⟨same, receipt⟩
  · simp [Decision.consistent, absent, success, Authorized.Entry.assignment] at valid
  obtain ⟨g, found, assigned, exact | previous⟩ := Decision.granted valid receipt
  · rw [success] at assigned; have eq : assignment = g.row.assignment := Option.some.inj assigned
    exact ⟨g, found, exact.1, eq.symm, eq.trans exact.2.1.symm, exact.2.2⟩
  · rw [found] at same; exact False.elim (previous.1 (congrArg (·.operation) (Option.some.inj same)))

/-- Every returned result came from the successful assignment and
the supplied decoder on the exact receipt read after that decision. -/
public def Recorded {Evidence : DispatchHandle → Type}
    (decode : ∀ h, ByteArray → Option (Evidence h)) (r : Reader) (item : SelectedIntent)
    (call : Decision.Call) (assignment : Authorized.Assignment)
    (s : World) (result : Evidence (dispatch call assignment)) (t : World) : Prop :=
    ∃ view u bytes, progress r item call s = .ok view u ∧
      view.entry = .terminal assignment .succeeded ∧
      receipt r call.key u = .ok (.terminal (.succeeded bytes)) t ∧
      decode (dispatch call assignment) bytes = some result

/-- A decoded receipt requires both ordered observations. -/
public theorem recorded {Evidence : DispatchHandle → Type}
    {decode : ∀ h, ByteArray → Option (Evidence h)} {r item call assignment s result t}
    (ok : readResult decode r item call assignment s = .ok (some result) t) :
    Recorded decode r item call assignment s result t := by
  apply Triple.of_ok ok; unfold readResult; vcgen
  · subst_vars; refine ⟨_, _, _, by assumption, by assumption, by assumption, ?_⟩; grind
  · grind

end Base

section PlacementSet

open NamedEvaluationMaterialization

local notation "Input" => PlacementSet.Discovery.Input
local notation "Scope" => PostgresRegistration.Cursor.Scope

variable {r : Rule} {limits : Array ResourceReservation.Limit} {item : SelectedIntent} {key : Key}

/-- A returned winner occupies exactly one registered index at its exact
assignment. No competing alternative can have the same operation, even after
retirement and replanning. -/
public theorem Observation.unique (o : Observation r limits item key) {i grant}
    (chosen : o.winner = some (i, grant)) :
    grant.row.call = callAt (o.inputs i).call grant.row.assignment ∧
    grant.row.call.key = key ∧
    (o.inputs i).intent = item ∧
    grant.row.call.operation = (o.inputs i).call.operation ∧
    grant.row.call.request.claimant = (o.inputs i).call.request.claimant ∧
    (grant.row.assignment = 0 → (o.views i).charged = some grant.held) ∧
    ∀ j, (o.inputs j).call.operation = grant.row.call.operation ↔ j = i := by
  have selected := o.selected; rw [chosen] at selected
  obtain ⟨_, ⟨same, atZero⟩, _⟩ := selected
  obtain ⟨_, _, exact, _, _, atKey, _⟩ := o.discovery.enrolled o.original i
  have keyEq : grant.row.call.key = key := by rw [same]; cases grant.row.assignment <;> simp [callAt, atKey]
  have opEq : grant.row.call.operation = (o.inputs i).call.operation := by rw [same]; cases grant.row.assignment <;> simp [callAt]
  have clEq : grant.row.call.request.claimant = (o.inputs i).call.request.claimant := by rw [same]; cases grant.row.assignment <;> simp [callAt]
  refine ⟨same, keyEq, exact, opEq, clEq, fun h0 => (atZero h0).2, fun j =>
    ⟨fun equal => Classical.byContradiction fun different => (o.discovery.separate o.original different).2.1 (opEq ▸ equal),
      fun e => by rw [e, opEq]⟩⟩

/-- No stored grant means no assigned worker, even with refused operations. -/
public theorem Observation.waiting (o : Observation r limits item key) (noneYet : o.winner = none) :
    (o.entry = .unknown ∨ o.entry = .pending none) ∧ ∀ i, Unchosen (o.views i) := by
  have selected := o.selected; rw [noneYet] at selected
  obtain ⟨unassigned, rest⟩ := selected
  refine ⟨?_, rest⟩; cases e : o.entry <;> simp [e, Authorized.Entry.assignment] at unassigned ⊢; exact unassigned

/-- The initial authenticated lookup and the final grouped decision reply.
The SQL semantics of the protected reader remain an adapter obligation. -/
public def Observed (read : String → IO String) (c : Identity.Config) (history scope : String)
    (rule : Rule) (expected : SelectedIntent) (k : Key)
    (o : Observation rule c.limits expected k) (u v : World) : Prop :=
  let tx : Sql.Postgres.Transaction := fun sql _ => read sql
  let s := Identity.scope tx tx c .managedWarm
  let w := HeldPage.window c.pin c.pool c.limits k.request k.request .managedWarm
  ∃ d : PlacementSet.Discovery rule c.limits expected expected,
  ∃ inputs, ∃ formed : d.inputs k = .ok inputs, ∃ a sql b text z views,
    PostgresEnrollment.lookup (Identity.read tx c) k none u = .ok (some (.realization expected)) a ∧
    PlacementSet.discover rule c.limits expected expected = .ok d ∧
    statement c s w history scope expected k (Array.ofFn inputs) a = .ok sql b ∧
    read sql b = .ok text z ∧ parse (r := rule) w inputs text z = .ok views v ∧
    classify d inputs formed views = .ok o

/-- Successful observation checked the supplied intent at the original
key and classified one response containing all comparison indices. -/
public theorem observedGroup {read c history scope rule expected k o u v}
    (ok : observe read c history scope rule expected k u = .ok o v) :
    Observed read c history scope rule expected k o u v := by
  unfold Observed; apply Triple.of_ok ok; unfold observe; vcgen; subst_vars
  rename_i d1 hdisc hin _ _ _ _ _ _ _ _ _ _ _ _ _; cases d1.exact
  exact ⟨_, hin.1, hin.2, _, _, _, _, _, _, by assumption, hdisc ▸ rfl,
    by assumption, by assumption, by assumption, by assumption⟩

end PlacementSet

section Result

open NamedEvaluationMaterialization

variable {Evidence : DispatchHandle → Type} {rule : Rule} {limits : Array ResourceReservation.Limit}
  {item : SelectedIntent} {key : Key}

/-- A returned result joins the original grouped observation to a later
successful receipt read. Withheld responses ended at the grouped read. -/
public theorem placementResult_read {decode : ∀ h, ByteArray → Option (Evidence h)}
    {read c history scope s t}
    {o : Observation rule c.limits item key} {result : Option (PlacementResult Evidence o)}
    (ok : readPlacementResult decode read c history scope rule item key s = .ok ⟨o, result⟩ t) :
    ∃ u : World, Observed read c history scope rule item key o s u ∧
      match (generalizing := false) result with
      | none => (∀ i g, o.winner = some (i, g) → o.entry ≠ .terminal g.row.assignment .succeeded) ∧ u = t
      | some r =>
        r.grant.row.call = callAt (o.inputs r.index).call r.grant.row.assignment ∧
        r.grant.row.call.key = key ∧
        r.grant.row.call.operation = (o.inputs r.index).call.operation ∧
        r.grant.row.call.request.claimant = (o.inputs r.index).call.request.claimant ∧
        Recorded decode (resultReader read c) item r.grant.row.call r.grant.row.assignment u r.evidence t := by
  apply Triple.of_ok ok; unfold readPlacementResult; vcgen
  · rename_i u hobs hwin hsig htok
    have noneWin : o.winner = none := by cases h : o.winner <;> simp [h] at hwin; rfl
    cases hsig; exact ⟨u, observedGroup hobs, (fun _ _ h => by rw [noneWin] at h; cases h), htok⟩
  · rename_i u hobs i grant chosen hwin hsucc u' hread res hres hsig htok
    obtain ⟨same, address, _, opEq, clEq, _, _⟩ := o.unique chosen
    subst hres htok; cases hsig; exact ⟨u, observedGroup hobs, same, address, opEq, clEq, recorded hread⟩
  · rename_i u hobs i grant chosen hwin hnot hsig htok
    cases hsig; exact ⟨u, observedGroup hobs, (fun i' g' h => by rw [chosen] at h; cases h; exact hnot), htok⟩

end Result

end ManagedObservation

end Hydra.Controller.NamedRealizationConsumer.Postgres
