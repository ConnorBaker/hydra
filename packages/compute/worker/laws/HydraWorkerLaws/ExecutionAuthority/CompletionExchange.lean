module

public import HydraWorkerLaws.WorkerDispatch.RecoveredReport
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerLaws.Protocol.NamedAuthority
public import HydraCompletionLaws.Execution.Persistence
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraFoundationProof.WP
import all HydraWorkerLaws.WorkerDispatch.RecoveredReport
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorkerLaws.ExecutionAuthority.Observation
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorker.WorkerDispatch.Grant
import all HydraWorker.WorkerDispatch
import all HydraWorker.NamedAuthority
import all HydraWorker.NamedAuthority.Completion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraCompletionApi.Reserved
import all HydraCompletionLaws.Execution.Persistence

/-! The worker's direct named guard, original dispatch recovery and
public reads through one protected authority. The transport pairs the
client call with the server invocation. The provider supplies its order
of effects, including committed operations with no delivered receipt. -/

namespace Hydra.Agent.ExecutionAuthority.CompletionExchange
open Hydra.Completion Hydra.Controller.WorkerDispatch Hydra.Agent.NamedAuthority
open Hydra.Protocol.NamedAuthority Relation
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Steps" => ReflTransGen GrantRecovery.State.Step
local notation "GrantCall" => GrantProposal.Call UInt64 UInt64 String

variable {Output : Type} {worker : Worker UInt64 UInt64 String Output}
  {route : Route} {call : Call} {observe : IO (String × Option String)}
  {direct : Hydra.Agent.Recovery.DirectJournal} {store server : ReservedStore}
  {proposal : GrantCall} {g : Grant} {decision : Outcome} {receipt : Authorized.ResolveResult}
  {lookup before after : Ledger} {a b c d x y : World}

/-- The full request at the named authority. Neither the caller's IO
tokens nor the route string alone identify the effect in the ledger.
The provider places this particular server invocation and its successor
state in the protected order, after the original receipt lookup. -/
public theorem paired {policy : Except IO.Error Output → IO (Option Outcome)}
    (recovered : recover store proposal a = .ok (.granted g) b)
    (reflects : ∀ answer, store.lookupGrantReceipt proposal.key proposal.operation proposal.request a =
      .ok answer b → lookup.lookupGrantReceipt proposal.key proposal.operation proposal.request = answer)
    (reachable : Steps .empty lookup) (later : Steps lookup before)
    (uses : worker.UsesExecutionAt g.handle (route.execution call g.handle))
    (completed : worker.complete g.handle policy c = .ok (.proposed decision (.ok receipt)) d)
    (transport : ∀ u, call route (.resolve g.handle decision) u = .ok (.resolve receipt) d →
      Delivered (serve route observe server direct) x y (route, .resolve g.handle decision) (.resolve receipt))
    (effect : ∀ u v p, observe x = .ok (route.history, some route.scope) u →
      direct.journal.read g.handle.key g.handle.dispatch u = .ok p v → (p = .claimed ∨ p = .retiredClaimed) →
      server.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment decision v = .ok receipt y →
      before.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment decision = (receipt, after)) :
    let h := g.handle
    h = ⟨proposal.key, ⟨proposal.operation, proposal.request.claimant, h.dispatch.assignment, proposal.request.descriptor⟩⟩ ∧
    h.dispatch.claimant = route.claimant ∧ direct.scope = route.scope ∧
    (∃ i v p, observe x = .ok (route.history, some route.scope) i ∧
      direct.journal.read h.key h.dispatch i = .ok p v ∧ (p = .claimed ∨ p = .retiredClaimed) ∧
      server.resolve h.key h.dispatch.claimant h.dispatch.assignment decision v = .ok receipt y) ∧
    worker.Report h decision receipt before ∧ before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision = (receipt, after) ∧
    (receipt = .committed ↔ before.pendingDispatch h.key = some h.dispatch) ∧
    (receipt = .stale ↔ ∃ n, (before.authority h.key).assignment = some n ∧ h.dispatch.assignment < n) ∧
    (receipt = .stale ∨ receipt = .committed ∨ ∃ old, before.authority h.key = .terminal h.dispatch.assignment old ∧
        receipt = if decision = old then .alreadyCommitted else .conflict) ∧
    ∀ t, Steps after t → t.lookupGrantReceipt proposal.key proposal.operation proposal.request =
        some (.recorded (.granted h.dispatch.assignment)) ∧
      t.grant proposal.key proposal.operation proposal.request = (.recorded (.granted h.dispatch.assignment), t) := by
  obtain ⟨u, client⟩ := complete_resolve uses completed
  obtain ⟨_, scope, who, i, v, p, pinned, read, held, applied⟩ := served_resolve (transport u client)
  have exactEffect := effect i v p pinned read held applied
  have report : worker.Report g.handle decision receipt before := ⟨policy, c, d, _, completed, uses, fun _ _ => congrArg Prod.fst exactEffect⟩
  obtain ⟨_, found, named⟩ := (recover_iff ..).mp recovered
  obtain ⟨⟨_, _, _, issued, path⟩, replay⟩ := recovered_issue recovered reflects reachable
  obtain ⟨_, commits, stale⟩ := recovered_report recovered reflects reachable later report
  refine ⟨by rw [named], who, scope, ⟨i, v, p, pinned, read, held, applied⟩, report, exactEffect, commits, stale, ?_, ?_⟩
  · rcases Worker.Report.after_dispatch issued (path.trans later) report with old | first | last
    · exact .inl old.1
    · exact .inr (.inl first.1)
    · exact .inr (.inr last)
  · intro t suffix
    have path : Steps lookup t := later.trans (Relation.ReflTransGen.trans
      (Eq.mp (congrArg (Steps before) (congrArg Prod.snd exactEffect)) (.single (.resolve ..))) suffix)
    exact ⟨named ▸ GrantRecovery.State.lookupGrantReceipt_survives_steps path _ _ _ (reflects _ found), replay t path⟩

variable {h : DispatchHandle} {cut : Ledger}

/-- Any committed guard, including one whose response was lost, fixes
the assignment and decision. Its pre-state must exhibit the matching
pending assignment. -/
public theorem committed
    (effect : before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision = (.committed, after)) :
    before.authority h.key = .pending (some h.dispatch.assignment) ∧
      after.authority h.key = .terminal h.dispatch.assignment decision := by
  unfold GrantRecovery.State.resolve at effect
  split at effect; · cases effect
  split at effect; case isFalse => cases effect
  have active := (Authorized.State.resolve_commits_iff before.authority h.key
    h.dispatch.assignment decision).mp (congrArg Prod.fst effect)
  have eq := congrArg (·.2.authority h.key) effect; simp [Authorized.State.resolve, active] at eq
  exact ⟨active, eq.symm⟩

/-- Interpret a server-side return even if transport drops its receipt.
A claimed journal entry and the guard effect must belong to this route's
history at the transaction. The caller need never receive the answer. -/
public theorem hidden_commit
    (served : serve route observe server direct route (.resolve h decision) x = .ok (.resolve .committed) y)
    (effect : ∀ u v p, observe x = .ok (route.history, some route.scope) u →
      direct.journal.read h.key h.dispatch u = .ok p v → (p = .claimed ∨ p = .retiredClaimed) →
      server.resolve h.key h.dispatch.claimant h.dispatch.assignment decision v = .ok .committed y →
      before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision = (.committed, after))
    (reachable : Steps .empty before)
    (stored : before.records (proposal.key, proposal.operation) = some ⟨proposal.request, .granted h.dispatch.assignment⟩)
    (identity : h = ⟨proposal.key, ⟨proposal.operation, proposal.request.claimant,
        h.dispatch.assignment, proposal.request.descriptor⟩⟩)
    (later : Steps after cut) :
    h.dispatch.claimant = route.claimant ∧ direct.scope = route.scope ∧ before.pendingDispatch h.key = some h.dispatch ∧
    cut.lookupGrantReceipt proposal.key proposal.operation proposal.request = some (.recorded (.granted h.dispatch.assignment)) ∧
    cut.authority h.key = .terminal h.dispatch.assignment decision ∧ cut.pendingDispatch h.key = none ∧
    ∀ other, cut.resolve h.key h.dispatch.claimant h.dispatch.assignment other =
      (if other = decision then .alreadyCommitted else .conflict, cut) := by
  obtain ⟨_, scope, who, i, v, p, pinned, read, held, applied⟩ := served_resolve (exchange_iff.mpr ⟨served, rfl⟩)
  have installed := effect i v p pinned read held applied
  have facts := committed (h := h) installed
  obtain ⟨s, _, _, original, path⟩ := GrantRecovery.State.issued_of_record reachable stored
  have exactHandle : s.pendingDispatch h.key = some h.dispatch := identity ▸ original
  have update : Steps before after := Eq.mp (congrArg (Steps before) (congrArg Prod.snd installed)) (.single (.resolve ..))
  have final := (Worker.Report.keep facts.2 later).1
  have winner := Worker.Report.original exactHandle (path.trans (update.trans later)) (by simp [final, Authorized.Entry.assignment])
  obtain ⟨pending, latest, expected, record⟩ := GrantRecovery.State.pending_iff_record.mp exactHandle
  have same := CompletionHistory.same_latest path (k := h.key) (by simp [Authorized.State.assignmentCount, pending, facts.1])
  refine ⟨who, scope, GrantRecovery.State.pending_iff_record.mpr ⟨facts.1, same.trans latest, expected,
    GrantRecovery.State.records_survive_steps path record⟩, cut.lookupGrantReceipt_recorded _ _ _ _
    (GrantRecovery.State.records_survive_steps (update.trans later) stored), final,
    by simp [GrantRecovery.State.pendingDispatch, final], fun other => ?_⟩
  unfold Worker.Report.winner at winner; simp [GrantRecovery.State.resolve, final, winner, Authorized.State.resolve]

open Hydra.Protocol.CompletionRecovery

/-- Recover the exact original handle and the public answer through
actual store calls at ordered cuts. The projections include the optional
wake exchange, even after replacement or a dropped guard response. -/
public theorem recover_after_cut {first last : Ledger} {winner : Authorized.Assignment}
    {grantReply : Option GrantRecovery.Result} {answer : Hydra.Completion.Observation}
    (identity : h = ⟨proposal.key, ⟨proposal.operation, proposal.request.claimant,
        h.dispatch.assignment, proposal.request.descriptor⟩⟩)
    (grant : cut.lookupGrantReceipt proposal.key proposal.operation proposal.request = some (.recorded (.granted h.dispatch.assignment)))
    (terminal : cut.authority h.key = .terminal winner decision) (earlier : Steps cut first) (later : Steps first last)
    (found : store.lookupGrantReceipt proposal.key proposal.operation proposal.request a = .ok grantReply b)
    (reflects : first.lookupGrantReceipt proposal.key proposal.operation proposal.request = grantReply)
    (received : server.read h.key x = .ok answer y) (observed : last.authority.read h.key = answer) :
    (∃ recovered, recover store proposal a = .ok (.granted recovered) b ∧ recovered.handle = h) ∧
    server.read h.key x = .ok (.terminal decision) y ∧
    ∀ wake, ∃ final, endpointLts.MTr (initial last.authority.history wake h.key) (readLabels wake h.key answer) final ∧
      final.store .caller .answer = .observation (.terminal decision) ∧ ∀ role, final.net role = .nil := by
  have retained := GrantRecovery.State.lookupGrantReceipt_survives_steps earlier _ _ _ grant
  have atRead := (Worker.Report.keep terminal (earlier.trans later)).1
  have equal : last.authority.history.read h.key = .terminal decision := by
    simp [History.read, Authorized.State.history, atRead, Authorized.Entry.observe]
  have value : answer = .terminal decision := observed.symm.trans equal
  refine ⟨⟨Hydra.Controller.WorkerDispatch.observed h, (recover_iff ..).mpr ⟨h.dispatch.assignment,
    by rwa [← retained, reflects], ((observed_eq ..).mp rfl).trans identity⟩, (observed_eq ..).mp rfl⟩,
    by rwa [← value], fun wake => ?_⟩
  obtain ⟨final, trace, cell, done⟩ := readTrace last.authority.history h.key wake
  rw [equal] at trace cell; rw [value]; exact ⟨final, trace, cell, done⟩

/-- A shared order of observations, allowing arbitrarily many intervening
ledger steps and cuts at which the decision projection does not change. -/
public structure Timeline where
  /-- Grant and decision state at each observation point. -/
  state : Nat → Ledger
  /-- The protected order continues through writer changes. -/
  ordered : ∀ i j, i ≤ j → Steps (state i) (state j)

variable {timeline : Timeline}

/-- Each definitive poll reads one state of the same protected history
during its own time interval. The server may change between polls. -/
public def ReadsFrom (w : Waiter) (time : Nat) (timeline : Timeline) (key : Key) : Prop :=
  ∀ start finish answer, time < start → w.issued start → w.reply start = some (finish, answer) →
    ∃ (reader : ReservedStore) (s t : World) (i : Nat) (observation : Hydra.Completion.Observation),
      start ≤ i ∧ i ≤ finish ∧ reader.read key s = .ok observation t ∧
      (timeline.state i).authority.read key = observation ∧ answer = .observed observation

/-- A live controller observes the authority and then advances any grant
through the supplied client. The adapter must authenticate its route.
The service may refuse attachment or report an already active worker. -/
public def ResponsiveVisit (store : ReservedStore) (client : Client) (key : Key)
    (accept : Control.Evidence → IO Bool) (start : World) : Prop :=
  ∃ answer mid, store.dispatch key start = .ok answer mid ∧
    ∀ grant, current store key start = .ok (some grant) mid →
      ∃ progress finish, client.advance grant accept mid = .ok (.ok progress) finish

end Hydra.Agent.ExecutionAuthority.CompletionExchange
