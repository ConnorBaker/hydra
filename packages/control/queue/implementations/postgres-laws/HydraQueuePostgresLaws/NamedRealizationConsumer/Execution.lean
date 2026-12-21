module

public import HydraQueuePostgres.NamedRealizationConsumer.Execution
public import HydraQueuePostgres.NamedRealizationConsumer.Round
public import HydraQueuePostgres.NamedRealizationConsumer
public import HydraQueuePostgres.HeldRound.Cursor
import all HydraQueuePostgres.NamedRealizationConsumer
import all HydraCompletionPostgres.Evidence.Activation
import all HydraQueue.NamedRealizationConsumer
public import HydraFoundationProof.WP
import all HydraWorker.WorkerDispatch
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraQueuePostgres.NamedRealizationConsumer.Execution
import all HydraQueuePostgres.NamedRealizationConsumer.Round
public import HydraQueuePostgresLaws.HeldRound
public import HydraQueuePostgresLaws.NamedRealizationConsumer

namespace Hydra.Controller.NamedRealizationConsumer.Postgres

open Hydra.WP Std.WP

set_option experimental.vcgen true

section Execution

namespace Execution

open Hydra.Completion Hydra.Agent DurableQueue ResourceReservedPostgres
open Hydra.Completion.Postgres.Evidence (ManagedPool Input)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- No command result by itself is sufficient to begin checking closure. -/
public theorem retirement_ready {held reply} :
    retirement held reply = .ok true ↔ held = false := by
  cases held
  · exact iff_of_true rfl rfl
  · simp only [retirement, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> simp

/-- Waiting for a held slot requires an observed phase or a busy reply. -/
public theorem retirement_wait {held reply} (wait : retirement held reply = .ok false) :
    held = true ∧ ((∃ phase, reply = .ok (.unconfirmed (some phase)) ∧
      phase ≠ .quiescent ∧ phase ≠ .settled) ∨
      reply = .ok (.settlement .busy)) := by
  unfold retirement at wait
  split at wait
  · cases wait
  · refine ⟨by grind, ?_⟩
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
    by assumption, by grind, by assumption, by grind, by assumption, by assumption, by grind,
    by grind⟩

/-- The controller's exact Start exchange at the last local check. -/
public def Started (j : Job) (grant : WorkerDispatch.Grant) (tr : WorkerDispatch.ScopedTransport)
    (reply : Control.Reply) (a b : World) : Prop :=
  ((worker j grant tr).send grant.handle .start).toIO a = .ok (.ok reply) b

/-- An observed successful Start reply requires a fresh verification on
the command path, after Bind and Observe, before the scoped transport. -/
public theorem started {grant tr reply} (ok : Started j grant tr reply a b) :
    ∃ u, recheck j.source j.writer j.config j.target j.pool j.call j.item grant a = .ok () u ∧
      (tr.send j.target.token grant.handle .start).toIO u = .ok (.ok reply) b := by
  apply Triple.of_ok ok; unfold worker active; vcgen
  · subst_vars; exact ⟨_, by assumption, BaseIO.toIO_eq_ok.mpr (by assumption)⟩
  · exfalso; grind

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
  · apply Triple.ok_of; unfold advance active; rw [parsed]
    rcases hst with rfl | rfl <;> vcgen <;> grind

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
  refine ⟨receipt, inner, work, parsed, by rw [handle, same], fun why t lost => ?_⟩
  exact ⟨_, (visit_of_advance choice opened saved pending parsed before prepared after).1 _ t (fun _ =>
    by unfold WorkerDispatch.Client.advance; apply failedStep; unfold WorkerDispatch.Client.bind
       apply failedStep; exact call_error lost)⟩

private theorem guardedStart {answer} {grant : WorkerDispatch.Grant} {tr : WorkerDispatch.ScopedTransport}
    {s t u : World}
    (guard : recheck j.source j.writer j.config j.target j.pool j.call j.item grant s = .ok () t)
    (sent : (tr.send j.target.token grant.handle .start).toIO t = .ok answer u) :
    ((worker j grant tr).send grant.handle .start).toIO s = .ok answer u := by
  rw [BaseIO.toIO_eq_ok] at sent
  apply Triple.ok_of; unfold worker active; vcgen <;> grind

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
  apply Triple.of_ok done; unfold visit; vcgen
  all_goals try (exfalso; grind)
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

variable {grant : WorkerDispatch.Grant} {tr : WorkerDispatch.ScopedTransport}
  {z bound : World}

private theorem failedStart {client : WorkerDispatch.Client}
    {accept : Control.Evidence → IO Bool} {why : Control.Failure} {seen : World}
    (binding : (client.send grant.handle .bind).toIO z = .ok (.ok (.binding .bound)) bound)
    (read : (client.send grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.pending, none⟩))) seen)
    (lost : (client.send grant.handle .start).toIO seen = .ok (.error why) b) :
    client.advance grant accept z = .ok (.error (.command .start why)) b := by
  unfold WorkerDispatch.Client.advance
  rw [WorkerDispatch.continue_ok (WorkerDispatch.bind_of_sent binding)]
  simp only [↓reduceIte]
  rw [WorkerDispatch.continue_ok (WorkerDispatch.observe_of_sent read rfl)]
  simp only [Option.any_some, beq_self_eq_true, ↓reduceIte]
  exact failedStep (call_error lost)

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
  refine ⟨(recovered retained).2.trans (recovered saved).2.symm, ⟨_, _, _, ready', observed, step⟩, ?_⟩
  exact (visit_of_advance choice opened retained pending parsed before prepared after).2
    none _ _ (.inl rfl) step logged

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

open Hydra.Completion DurableQueue
open Hydra.Completion.Postgres.Evidence (ManagedPool)

namespace Round

variable (r : Round)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- The first slot was recovered from retained evidence, or an absent
comparison was followed by a successful exact reservation. -/
public def Prepared (j : Execution.Job) (dst : Call) (a b : World) : Prop :=
  let s := PostgresAdmission.Identity.scope j.source j.writer j.config
  ∃ i u, (j.target.activation s).retain j.pool dst (input s j.call j.item) a = .ok i u ∧
    (i.receipt u = .ok (some (.recorded (.granted 0))) b ∨
      ∃ v grant, i.receipt u = .ok none v ∧
        reserve j.source j.writer j.config j.target j.pool j.call j.item v = .ok grant b)

private theorem ensured {j dst a b} (ok : ensure j dst a = .ok () b) : Prepared j dst a b := by
  apply Triple.of_ok ok; unfold ensure; vcgen <;> subst_vars
  · exact ⟨_, _, by assumption, .inr ⟨_, _, by assumption, by assumption⟩⟩
  · exact ⟨_, _, by assumption, .inl (by assumption)⟩

/-- The source and reverse binding were checked before reading the exact
activation on the configured slot history. These are separate observations. -/
public theorem verified {a b : World} (ok : r.verify a = .ok () b) :
    ∃ u pin, (PostgresAdmission.Identity.scope r.source r.writer r.config).binding.verify a = .ok () u ∧
      r.pool.pool.store.lineage = some pin ∧ pin.identity = r.target.history ∧
      r.pool.readActivation u = .ok r.target.token b := by
  apply Triple.of_ok ok; unfold verify
  cases hp : r.pool.pool.store.lineage with
  | none => vcgen
  | some pin => vcgen; simp only [hp] at *; exact ⟨_, pin, by assumption, rfl, by grind, by grind⟩

private theorem original_decision {j view a b} (ok : Execution.original j a = .ok view b) :
    view.receipt = some (.recorded (.granted 0)) ∧
    (view.entry = .pending (some 0) ∨ view.entry = .terminal 0 .succeeded) := by
  apply Triple.of_ok ok
  unfold Execution.original
  vcgen
  all_goals grind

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
  apply Triple.of_ok ok
  unfold runOnce
  vcgen
  · subst_vars
    exact ⟨_, _, _, guarded r.writer r.scope r.target, by assumption, by assumption, by assumption,
      by assumption⟩

end Round

end Round

end Hydra.Controller.NamedRealizationConsumer.Postgres
