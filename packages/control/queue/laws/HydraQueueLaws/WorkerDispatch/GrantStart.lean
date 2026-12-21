module

public import HydraAuthorityLaws.AuthorityHandoff
public import HydraRegistryLaws.GrantRecoveryTrace
public import HydraWorker.WorkerDispatch.Grant
public import HydraWorkerLaws.Protocol.NamedAuthority
public import HydraAuthorityLaws.Execution.ExecutionSettlement
import all HydraWorker.WorkerDispatch.Grant
import all HydraWorkerLaws.WorkerDispatch.RecoveredReport
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraAuthorityLaws.AuthorityHandoff
import all HydraAuthority.AuthorityPromotion
import all HydraRegistryLaws.GrantRecoveryTrace
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthorityLaws.Execution.InvocationHistory
import all HydraCompletionApi.Completion
import all HydraAuthorityLaws.CompletionFailover
import all HydraAuthority.CompletionJournal
import HydraAuthorityLaws.CompletionJournal
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
public import HydraFoundationProof.WP
public import HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorkerLaws.WorkerDispatch.Observation

namespace Hydra.Controller.WorkerDispatch

open Hydra.Completion Hydra.Agent.ExecutionAuthority
open Hydra.Controller.GrantRecoveryTrace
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
    unfold Ordered.receipt at won
    cases eq : (o.before.authority.assign c.key c.request.expected).1 <;>
      rw [eq] at won <;> cases won
    rfl
  rw [Ordered.order, List.map_append, List.map_singleton]
  exact (congrArg (fun s : GrantRecovery.State UInt64 UInt64 String => s.pendingDispatch c.key)
    (congrArg Prod.snd (Journal.commit_refines (o.prior.map ConcurrentGrants.Invocation.call)
      (.grant c.key c.operation c.request)))).trans
    (o.before.fresh_grant_dispatch c.key c.operation c.request n h.fresh pass)

private theorem interval {start finish : Log} {h : DispatchHandle}
    (prior : start.recover.pendingDispatch h.key = some h.dispatch)
    (extension : start <+: finish)
    (pending : finish.recover.authority h.key = .pending (some h.dispatch.assignment)) :
    ∀ mid : Log, start <+: mid → mid <+: finish →
      mid.recover.pendingDispatch h.key = some h.dispatch := by
  obtain ⟨current, latest, expected, record⟩ := GrantRecovery.State.pending_iff_record.mp prior
  have steps := Journal.Failover.steps_of_prefix extension
  have same := CompletionHistory.same_latest steps (k := h.key) (by
    simp [Authorized.State.assignmentCount, current, pending])
  have exactDispatch : finish.recover.pendingDispatch h.key = some h.dispatch :=
    GrantRecovery.State.pending_iff_record.mpr
      ⟨pending, same.trans latest, expected, GrantRecovery.State.records_survive_steps steps record⟩
  intro mid early late
  exact GrantRecovery.State.pending_of_later (Journal.Failover.steps_of_prefix late)
    (GrantRecovery.State.records_survive_steps (Journal.Failover.steps_of_prefix early) record)
    exactDispatch

/-- Retry the interrupted exchange through the original wrapper. Recover
the handle separately, possibly through a different store or writer. Each
getter must reflect its own authorized snapshot. The covered order must
explain these same occurrences, including the unanswered comparison. -/
public theorem retry_then_recover
    {j : GrantProposalJournal.Journal UInt64 UInt64 String} {a b : ReservedStore}
    {first : ReservationGrantTrace.Run c} {e : IO.Error}
    {s t x y z i k : World} {answer : ReservedGrant.Result}
    {retryAt : Authority} {replay : Log} {replayEpoch : Nat}
    (sent : PreparedGrant.run j (reserving a) c s = ⟨.submitted first none, t⟩)
    (cut : first.result = .error e)
    (confirmed : ∀ u, j.prepare c s = .ok .pending u → ∃ v, a.reserve c.key u = .ok () v)
    (covered : o.Covered before.authority.protectedLog)
    (handoff : ReflTransGen State.Step before retryAt)
    (allowed : retryAt.CanAuthorize replayEpoch replay)
    (reserved : a.reserve c.key x = .ok () y)
    (heard : a.grant c.key c.operation c.request y = .ok answer z)
    (interpreted : observes replay c answer)
    (later : ReflTransGen State.Step (retryAt.authorize replayEpoch replay allowed) after)
    (served : after.CanAuthorize epoch snapshot)
    (lookup : b.lookupGrantReceipt c.key c.operation c.request i =
      .ok (snapshot.recover.lookupGrantReceipt c.key c.operation c.request) k) :
    ∃ second, first.retry x = ⟨some second, z⟩ ∧
      second.result = .ok (.grant (.recorded o.receipt)) ∧
      second.events = [.call c, .transportCut c, .call c, .response c (.grant (.recorded o.receipt))] ∧
      replay.recover.grant c.key c.operation c.request = (.recorded o.receipt, replay.recover) ∧
      o.Covered snapshot ∧
      match o.receipt with
      | .rejected => recover b c i = .ok (.refused (.recorded .rejected)) k
      | .granted n => ∃ g, recover b c i = .ok (.granted g) k ∧
          g.handle = ⟨c.key, ⟨c.operation, c.request.claimant, n, c.request.descriptor⟩⟩ ∧
          (Journal.recover (o.order.map ConcurrentGrants.Invocation.call)).pendingDispatch g.handle.key =
            some g.handle.dispatch := by
  obtain ⟨u, prepared, interruptedCall⟩ := (uncertain_iff (a := a) (c := c)).mp ⟨first, sent, cut⟩
  obtain ⟨v, initial⟩ := confirmed u prepared
  have lost : a.grant c.key c.operation c.request v = .error e t := by
    rcases cut_iff.mp interruptedCall with bad | ⟨w, ok, lost⟩
    · cases initial.symm.trans bad
    · cases initial.symm.trans ok
      exact lost
  have same := (interrupted prepared interruptedCall).1.symm.trans sent
  cases same
  have retained := covered.retained.trans
    (AuthorityPromotion.State.served_prefix_of_steps (State.refines handoff) allowed.2)
  have prior : o.Covered replay := { covered with retained }
  obtain ⟨second, ran, events, reply, _, _, unchanged, _⟩ :=
    GrantRecoveryTrace.retry initial lost prior reserved heard interpreted
  have kept : o.Covered snapshot :=
    { covered with retained := retained.trans (State.authorized_reply_survives allowed later served) }
  obtain ⟨_, _, _, found, _⟩ := kept.historical
  rw [found] at lookup
  refine ⟨second, ran, reply, events, unchanged, kept, ?_⟩
  cases result : o.receipt with
  | rejected =>
    rw [result] at lookup; unfold recover; rw [EIO.bind_of_ok _ lookup]
    apply Triple.ok_of; set_option experimental.vcgen true in vcgen
  | granted n =>
    rw [result] at lookup
    let h : DispatchHandle := ⟨c.key, ⟨c.operation, c.request.claimant, n, c.request.descriptor⟩⟩
    have handle : (observed h).handle = h := (observed_eq _ _).mp rfl
    refine ⟨observed h, (recover_iff ..).mpr ⟨n, lookup, handle⟩, handle, ?_⟩
    rw [handle]; exact issued kept result

open Hydra.Agent.NamedAuthority
open Hydra.Protocol.NamedAuthority (Delivered start_claim served_claim)

/-- For a recovered dispatch, pair the successful named claim made by
Start with its actual handler. Interpret acquisition at an admitted writer,
checking the pending assignment number and hold at the same transaction.
The full dispatch stays current at every intervening log prefix. In the
separate execution history the assignment stays held throughout. -/
public theorem start_interval
    {Output : Type} {worker : Worker UInt64 UInt64 String Output}
    {submitted route : Route} {source : ClaimSource} {call : Call}
    {observe : IO (String × Option String)} {ledger : ReservedStore}
    {direct : Agent.Recovery.DirectJournal}
    {Context Principal Machine Work Resource : Type*}
    {p : ExecutionAuthority.Policy Context Principal Machine Work Resource}
    {issuedState : ExecutionAuthority.State Context}
    {g : Grant} {issue : Log} {s t : World}
    (initial : issue.recover.pendingDispatch g.handle.key = some g.handle.dispatch)
    (protectedIssue : issue <+: snapshot)
    (served : after.CanAuthorize epoch snapshot)
    (aligned : issuedState.authority g.handle.key = issue.recover.authority g.handle.key)
    (uses : UsesJournal worker submitted call source)
    (started : worker.start g.handle s = .ok .started t)
    (linked : World → World → World → World → Prop)
    (paired : ∀ u v, worker.Handoff g.handle s u v t →
      Delivered call u v (submitted, source.command g.handle) (.claim .acquired) →
      ∃ a b, linked u v a b ∧ Delivered (serve route observe ledger direct) a b
        (submitted, source.command g.handle) (.claim .acquired))
    (atClaim : World → World → ExecutionAuthority.State Context)
    (guarded : ∀ u v a b i, worker.Handoff g.handle s u v t → linked u v a b →
      observe a = .ok (route.history, some route.scope) i →
      (match source with
       | .direct => direct.journal.claim g.handle.key g.handle.dispatch
       | .bound instanceId => direct.claimAt instanceId g.handle.key g.handle.dispatch) i =
         .ok .acquired b →
      ∃ (writer : Authority) (f : Nat),
        ReflTransGen State.Step (after.authorize epoch snapshot served) writer ∧ writer.CanUse f ∧
        ReflTransGen (ExecutionAuthority.Step p) issuedState (atClaim i b) ∧
        (Journal.recover writer.authority.writer.observation).authority g.handle.key =
          (atClaim i b).authority g.handle.key ∧
        (atClaim i b).authority g.handle.key = .pending (some g.handle.dispatch.assignment) ∧
        (g.handle.key, g.handle.dispatch.assignment) ∈ (atClaim i b).reservation.held) :
    submitted = route ∧ direct.scope = route.scope ∧ g.handle.dispatch.claimant = route.claimant ∧
    ∃ (u v a b i : World) (writer : Authority) (f : Nat),
      worker.Handoff g.handle s u v t ∧ linked u v a b ∧
      observe a = .ok (route.history, some route.scope) i ∧
      (match source with
       | .direct => direct.journal.claim g.handle.key g.handle.dispatch
       | .bound instanceId => direct.claimAt instanceId g.handle.key g.handle.dispatch) i =
         .ok .acquired b ∧
      ReflTransGen State.Step (after.authorize epoch snapshot served) writer ∧ writer.CanUse f ∧
      snapshot <+: writer.authority.writer.observation ∧
      snapshot.recover.pendingDispatch g.handle.key = some g.handle.dispatch ∧
      (∀ mid : Log, issue <+: mid → mid <+: writer.authority.writer.observation →
        mid.recover.pendingDispatch g.handle.key = some g.handle.dispatch) ∧
      ReflTransGen (ExecutionAuthority.Step p) issuedState (atClaim i b) ∧
      ∀ mid, ReflTransGen (ExecutionAuthority.Step p) issuedState mid →
        ReflTransGen (ExecutionAuthority.Step p) mid (atClaim i b) →
        (g.handle.key, g.handle.dispatch.assignment) ∈ mid.reservation.held := by
  obtain ⟨u, v, delivered, posted⟩ := start_claim uses started
  obtain ⟨a, b, paired, called⟩ := paired u v posted delivered
  obtain ⟨matched, rightScope, who, i, pinned, acquired⟩ := served_claim source called
  obtain ⟨writer, f, path, admitted, execution, same, pending, paid⟩ :=
    guarded u v a b i posted paired pinned acquired
  have active : writer.CanAuthorize f writer.authority.writer.observation :=
    ⟨admitted, admitted.2, writer.authority.covers, List.prefix_rfl⟩
  have extendsLog := State.authorized_reply_survives served path active
  have throughout := interval initial (protectedIssue.trans extendsLog) (same.trans pending)
  refine ⟨matched, rightScope, who, u, v, a, b, i, writer, f, posted, paired, pinned, acquired,
    path, admitted, extendsLog, throughout snapshot protectedIssue extendsLog, throughout, execution, ?_⟩
  intro mid early late
  by_contra gone
  apply ExecutionAuthority.no_regrant p (g.handle.key, g.handle.dispatch.assignment) _ early gone late paid
  exact congrArg Authorized.Entry.assignment (aligned.trans
    (issue.recover.pending_dispatch_authority g.handle.key initial))

/-- After a protected grant with no reply, another comparison replaces it
on the promoted history. Even the same claimant and descriptor can recover
the old receipt while only the new assignment is current. -/
public theorem replay_after_takeover :
    let c : GrantProposal.Call UInt64 UInt64 String := ⟨⟨9, 1⟩, 14, ⟨4, none, "A"⟩⟩
    let o : Ordered c :=
      ⟨[⟨0, .reserve c.key, some (1, .reserved)⟩, ⟨2, .grant c.key c.operation c.request, none⟩],
        [], 0, 1, [], 2, by decide⟩
    let first : Log := o.order.map ConcurrentGrants.Invocation.call
    let old : Authority := ⟨⟨⟨7, first⟩, first, List.prefix_rfl⟩, .fenced⟩
    let replace : Visit UInt64 UInt64 String := ⟨3, .grant c.key 15 ⟨4, some 0, "A"⟩, none⟩
    let next : Log := first ++ [replace.call]
    let promoted : Authority := ⟨⟨⟨8, next⟩, first, List.prefix_append _ _⟩, .serving⟩
    o.Covered old.authority.protectedLog ∧
      State.Step old promoted ∧ promoted.CanAuthorize 8 next ∧
      InvocationHistory.Explains InvocationHistory.completion .empty (o.calls ++ [replace]) next ∧
      next.recover.lookupGrantReceipt c.key c.operation c.request = some (.recorded (.granted 0)) ∧
      next.recover.grant c.key c.operation c.request = (.recorded (.granted 0), next.recover) ∧
      first.recover.pendingDispatch c.key = some ⟨14, 4, 0, "A"⟩ ∧
      next.recover.pendingDispatch c.key = some ⟨15, 4, 1, "A"⟩ ∧
      (next.recover.resolve c.key 4 0 .succeeded).1 = .stale := by
  intro c o first old replace next promoted
  refine ⟨⟨?_, ?_, rfl, List.prefix_rfl⟩,
    .publish old rfl ⟨8, next⟩ ⟨(by decide : 7 < 8), List.prefix_append _ _⟩,
    ⟨⟨by decide, rfl⟩, rfl, List.prefix_append _ _, List.prefix_rfl⟩,
    ⟨o.calls ++ [replace], ?_, ?_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  all_goals first
    | refine ⟨by decide, ?_, ⟨fun _ => true, List.Perm.refl _⟩, ?_⟩ <;>
        simp [o, replace, Ordered.order, Ordered.prior]
    | simp [o, replace, Ordered.order, Ordered.prior, ConcurrentGrants.Agrees,
        InvocationHistory.completion, Journal.Command.run]

end Hydra.Controller.WorkerDispatch
