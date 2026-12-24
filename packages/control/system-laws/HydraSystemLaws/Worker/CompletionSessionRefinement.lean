module

public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
public import HydraWorkerLaws.ExecutionAuthority.CompletionExchange
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession

/-!
# Completion session refinement

Composes authenticated worker completion route pairing (`CompletionExchange.paired`
and `WorkerDispatch.Grpc.Completion.Paired`) with the protected grant/decision
history, session projection, and post-cut recovery (`CompletionExchange.recover_after_cut`
and `CompletionRecovery.readTrace`).
-/

namespace Hydra.Protocol.CompletionSession

open Hydra.Completion Hydra.Agent.ExecutionAuthority Hydra.Controller.WorkerDispatch
open Hydra.Agent.NamedAuthority Hydra.Protocol.NamedAuthority Relation Hydra.WP
open Hydra.Agent.Control (DispatchHandle)

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Steps" => ReflTransGen GrantRecovery.State.Step
local notation "GrantCall" => GrantProposal.Call UInt64 UInt64 String

/-- Authenticated route pairing over a single protected grant and decision
history (`eFirst.authority = lookup`, `eNow.authority = before`,
`decision = (Evidenced.Decision.succeeded bytes).status`): every completion
exchange preserves the original grant receipt across all subsequent steps,
commits only when the exact pending dispatch holds, reports `.stale` when
superseded, and after a committed evidenced success fixes the terminal
`CompletionSession.Phase.completed` projection so retries return
`.alreadyCommitted` without mutation. -/
public theorem route_history_refines
    {Output : Type} {worker : Worker UInt64 UInt64 String Output}
    {route : Route} {call : Call} {observe : IO (String × Option String)}
    {direct : Hydra.Agent.Recovery.DirectJournal} {store server : ReservedStore}
    {proposal : GrantCall} {g : Grant} {decision : Outcome} {receipt : Authorized.ResolveResult}
    {lookup before after : Ledger} {a b c d x y : World}
    {policy : Except IO.Error Output → IO (Option Outcome)}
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
      before.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment decision = (receipt, after))
    {eFirst eNow eLater : CompletionHistory.Ledger} {bytes : ByteArray}
    (eFirstAuth : eFirst.authority = lookup)
    (eNowAuth : eNow.authority = before)
    (decisionEq : decision = (Evidenced.Decision.succeeded bytes).status)
    (ePending : eFirst.authority.pendingDispatch g.handle.key = some g.handle.dispatch)
    (ePrefix : ReflTransGen CompletionHistory.Step eFirst eNow)
    (ePositive : (eNow.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded bytes)).1 = .committed ∨
      (eNow.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded bytes)).1 = .alreadyCommitted)
    (eSuffix : ReflTransGen CompletionHistory.Step
      (eNow.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded bytes)).2 eLater) :
    (let h := g.handle;
      h.dispatch.claimant = route.claimant ∧
      direct.scope = route.scope ∧
      (receipt = .committed ↔ before.pendingDispatch h.key = some h.dispatch) ∧
      (receipt = .stale ↔ ∃ n, (before.authority h.key).assignment = some n ∧ h.dispatch.assignment < n) ∧
      ∀ t, Steps after t →
        t.lookupGrantReceipt proposal.key proposal.operation proposal.request =
          some (.recorded (.granted h.dispatch.assignment)) ∧
        t.grant proposal.key proposal.operation proposal.request =
          (.recorded (.granted h.dispatch.assignment), t)) ∧
    eFirst.authority = lookup ∧ eNow.authority = before ∧
    decision = (Evidenced.Decision.succeeded bytes).status ∧
    CompletionHistory.completed eLater g.handle.key = some (.completed g.handle (.succeeded bytes)) ∧
    eLater.read g.handle.key = .terminal (.succeeded bytes) ∧
    eLater.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded bytes) =
      (.alreadyCommitted, eLater) := by
  have p := CompletionExchange.paired recovered reflects reachable later uses completed transport effect
  have c := CompletionHistory.confirmed ePending ePrefix ePositive eSuffix
  exact ⟨⟨p.2.1, p.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2⟩,
    eFirstAuth, eNowAuth, decisionEq, c⟩

/-- Eventual completion response after a hidden or answered commit: across any
subsequent ledger cuts, grant recovery reconstructs the exact original handle,
authoritative reads return the committed terminal decision, and the synchronous
`CompletionRecovery` endpoint exchange delivers that terminal observation to the
caller both with and without an advisory wake-up. -/
public theorem eventual_response
    {store server : ReservedStore} {proposal : GrantCall} {h : DispatchHandle}
    {decision : Outcome} {cut first last : Ledger} {winner : Authorized.Assignment}
    {grantReply : Option GrantRecovery.Result} {answer : Hydra.Completion.Observation}
    {a b x y : World}
    (identity : h = ⟨proposal.key, ⟨proposal.operation, proposal.request.claimant,
        h.dispatch.assignment, proposal.request.descriptor⟩⟩)
    (grant : cut.lookupGrantReceipt proposal.key proposal.operation proposal.request =
      some (.recorded (.granted h.dispatch.assignment)))
    (terminal : cut.authority h.key = .terminal winner decision)
    (earlier : Steps cut first) (later : Steps first last)
    (found : store.lookupGrantReceipt proposal.key proposal.operation proposal.request a = .ok grantReply b)
    (reflects : first.lookupGrantReceipt proposal.key proposal.operation proposal.request = grantReply)
    (received : server.read h.key x = .ok answer y)
    (observed : last.authority.read h.key = answer) :
    (∃ recovered, recover store proposal a = .ok (.granted recovered) b ∧ recovered.handle = h) ∧
    server.read h.key x = .ok (.terminal decision) y ∧
    ∀ wake, ∃ final,
      CompletionRecovery.endpointLts.MTr (CompletionRecovery.initial last.authority.history wake h.key)
        (CompletionRecovery.readLabels wake h.key answer) final ∧
      final.store .caller .answer = .observation (.terminal decision) ∧
      ∀ role, final.net role = .nil :=
  CompletionExchange.recover_after_cut identity grant terminal earlier later found reflects received observed

end Hydra.Protocol.CompletionSession
