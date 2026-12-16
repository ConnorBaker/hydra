import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraWorkerLaws.WorkerDispatch.RecoveredReport
import HydraWorkerLaws.ExecutionAuthority.CompletionSession
import Batteries.Tactic.OpenPrivate

/-! Recover the original proposal across a missing response and a listener
replacement. A common reservation pin cannot substitute for the order
of effects in the protected grant and decision history. -/

namespace Hydra.Controller.WorkerDispatch.Client.Completion

open Hydra.Agent Hydra.Completion
open Hydra.Protocol.AuthorityCall (Answered Value answered_iff)
open Hydra.Agent.Control (DispatchHandle Evidence Reply)
open Hydra.Agent.Grpc (Request)
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open private Hydra.Agent.Grpc.encodeRequest from HydraWorkerRpc.Grpc
open Hydra.Agent.Grpc (encodeRequest)
open private Hydra.Agent.ExecutionAuthority.CompletionHistory.grants
  Hydra.Agent.ExecutionAuthority.CompletionHistory.confirmed_from_grant
  from HydraWorkerLaws.ExecutionAuthority.CompletionSession
open Hydra.Agent.ExecutionAuthority.CompletionHistory (grants confirmed_from_grant)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult
local notation "Authority" => ReservedEvidenceStore UInt64 UInt64 String ByteArray

variable {mode later : NativeResult.DescriptorMode} {l retry : Listener}
  {h other : DispatchHandle} {e submitted : Evidence} {scope : String}
  {s t a b x y : Token} {call : Call} {reply : Reply}

/-- If the original encoding reads back, even another descriptor policy
can only recognize the original handle and evidence. Failure to recognize
the receipt is distinct from recognizing it and disputing the echo. -/
theorem classify_retry {receipt : NativeResult.Receipt h mode}
    (codec : NativeResult.read h receipt.encode mode = some receipt)
    (echo : receipt.result.evidence = e) :
    terminalReply other submitted receipt.encode later =
      (if (NativeResult.read other receipt.encode later).isSome then
        .decided (if e = submitted then .alreadyCommitted else .conflict)
      else .unknown) ∧
    (other ≠ h → terminalReply other submitted receipt.encode later = .unknown) := by
  unfold terminalReply
  cases read : NativeResult.read other receipt.encode later with
  | none => exact ⟨rfl, fun _ => rfl⟩
  | some checked =>
    obtain ⟨same, result⟩ := Agent.Grpc.Completion.read_unique read codec
    exact ⟨by simp [result, echo], fun different => (different same).elim⟩

/-- A recovered dispatch submitted a commit at the installed listener.
No delivery of that emission is required. Place the grant lookup, the
actual guard and the replacement listener's read in one reachable
history. Every paired, delivered retry for the generation then finishes
at that read and reports the classification of the original guard bytes. -/
theorem Paired.recovered_retry {store : Authority} {g : Grant}
    {proposal : GrantProposal.Call UInt64 UInt64 String} {i j : Token}
    {lookup cut : Ledger}
    (recovered : recover store proposal i = .ok (.granted g) j)
    (reachable : Relation.ReflTransGen Step Evidenced.State.empty lookup)
    (reflects : ∀ answer, store.lookupGrantReceipt proposal.key proposal.operation proposal.request i =
      .ok answer j → lookup.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request = answer)
    (uses : l.worker.UsesExecutionAt g.handle store.execution)
    (codec : Refusal.RoundTrip ⟨g.handle, .complete e⟩ scope)
    (first : ∃ body status, l.runIn mode (encodeRequest ⟨g.handle, .complete e⟩ scope) s =
      .ok (body, status) t ∧ status.code = .ok ∧
      Accepts scope (.completion (.decided .committed)) ⟨g.handle, .complete e⟩ body)
    (nonempty : scope.isEmpty = false)
    (pinnedStore : store.lineage.map (·.identity) = l.worker.ledgerIdentity)
    (samePin : l.worker.ledgerIdentity = retry.worker.ledgerIdentity)
    (sameKey : other.key = g.handle.key)
    (paired : Paired retry call ⟨other, .complete submitted⟩ scope a b x y later)
    (received : (viaGrpc call scope).send other (.complete submitted) a = ⟨.ok reply, b⟩)
    (aligned : ∀ (receipt : NativeResult.Receipt g.handle mode) v u,
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment
        (.succeeded receipt.encode) v = .ok .committed t →
      Permitted retry scope other x u →
      ∃ before : Ledger,
        let guard := before.resolve g.handle.key g.handle.dispatch.claimant
          g.handle.dispatch.assignment (.succeeded receipt.encode)
        Relation.ReflTransGen Step lookup before ∧ guard.1 = .committed ∧
        Relation.ReflTransGen Step guard.2 cut ∧
        ∃ z, retry.read g.handle.key u = .ok (cut.read g.handle.key) z) :
    ∃ receipt : NativeResult.Receipt g.handle mode, ∃ id p v u,
      store.lineage.map (·.identity) = some id ∧
      l.route.read s = .ok (id, some scope) p ∧ retry.route.read x = .ok (id, some scope) u ∧
      (∃ history w, l.read g.handle.key p = .ok history w ∧
        Agent.Grpc.Completion.Fresh l.worker l.nix g.handle e receipt .committed w t) ∧
      receipt.result.evidence = e ∧
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment
        (.succeeded receipt.encode) v = .ok .committed t ∧
      cut.authority.grant proposal.key proposal.operation proposal.request =
        (.recorded (.granted g.handle.dispatch.assignment), cut.authority) ∧
      (∀ (replacement : Authority) m n,
        replacement.lookupGrantReceipt proposal.key proposal.operation proposal.request m =
          .ok (cut.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request) n →
        recover replacement proposal m = .ok (.granted g) n) ∧
      completed cut g.handle.key = some (.completed g.handle (.succeeded receipt.encode)) ∧
      cut.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment
        (.succeeded receipt.encode) = (.alreadyCommitted, cut) ∧
      retry.read other.key u = .ok (.terminal (.succeeded receipt.encode)) y ∧
      ∀ old : Value Request Reply,
        Answered (fun request response => request = ⟨other, .complete submitted⟩ ∧
          response = .completion (terminalReply other submitted receipt.encode later))
          ⟨other, .complete submitted⟩ old [reply] reply := by
  obtain ⟨⟨_, _, record, pending, prior⟩, replay⟩ := recovered_issue recovered reflects (grants reachable)
  obtain ⟨_, _, ran, ok, checked⟩ := first
  obtain ⟨p, actual, ⟨id, original, pin, _⟩, command, encoded⟩ := invoked nonempty codec ran ok
  have decoded := (checked_reply encoded).2
  unfold Accepts at checked decoded
  cases Except.ok.inj (checked.symm.trans decoded)
  obtain ⟨receipt, echo, historical | fresh⟩ :=
    Agent.Grpc.interpreted_completion command (.inl rfl)
  · cases historical.1
  obtain ⟨initial, w, seen, _, captured⟩ := fresh
  have capture := captured
  obtain ⟨_, _, _, v, _, _, _, _, guard⟩ := captured
  have resolved := guard.call_at uses
  obtain ⟨u, permitted, interpreted⟩ := paired.interpreted received nonempty
  obtain ⟨before, path, decision, suffix, z, read⟩ := aligned receipt v u resolved permitted
  obtain ⟨phase, terminal, unchanged⟩ :=
    confirmed_from_grant pending (prior.trans (grants path)) (.inl decision) suffix
  have history := (path.tail (.resolve before g.handle.key g.handle.dispatch.claimant
    g.handle.dispatch.assignment (.succeeded receipt.encode))).trans suffix
  rw [terminal, ← sameKey] at read
  obtain ⟨answer, rfl⟩ := (interpreted_terminal read).mp interpreted
  obtain ⟨second, replacement, pinned, _⟩ := permitted
  have same := Option.some.inj (pin.symm.trans (samePin.trans pinned))
  subst second
  have retainedGrant := GrantRecovery.State.records_survive_steps (prior.trans (grants history)) record
  have laterLookup := cut.authority.lookupGrantReceipt_recorded _ _ _ _ retainedGrant
  refine ⟨receipt, id, p, v, u, pinnedStore.trans pin, original, replacement,
    ⟨initial, w, seen, capture⟩, echo, resolved,
    replay _ (grants history), ?_,
    phase, unchanged, read, fun _ => answered_iff.mpr ⟨rfl, rfl, answer⟩⟩
  intro replacementStore m n observed
  rw [laterLookup] at observed
  obtain ⟨assignment, _, handle⟩ := (recover_iff ..).mp recovered
  exact (recover_iff ..).mpr ⟨_, observed, by rw [handle]⟩

end Hydra.Controller.WorkerDispatch.Client.Completion
