import HydraNixExecution.NativeResult
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraWorkerLaws.ExecutionAuthority.Caches
import HydraWorkerLaws.ExecutionAuthority.CompletionExchange
import HydraWorkerLaws.ExecutionAuthority.Origin
import Batteries.Tactic.OpenPrivate

/-! Recover a grant and advance it after a controller replacement. The
earlier launch and the replacement's commands run on one evidenced worker.
A terminal readback alone need not supply a live observation. -/

namespace Hydra.Controller.WorkerDispatch.Client.Replacement

open Hydra.Agent Hydra.Completion
open Hydra.Agent.Control (DispatchHandle Evidence Reply Command Snapshot)
open Hydra.Controller.WorkerDispatch.Client.Completion (Listener Paired Permitted)
open private Hydra.Agent.Grpc.encodeRequest from HydraWorkerRpc.Grpc
open Hydra.Agent.Grpc (encodeRequest)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

variable {l : Listener} {h : DispatchHandle} {scope : String} {call : Call}
  {s t a b : Token} {snap : Snapshot} {accept : Evidence → IO Bool}
  {e : Evidence} {result : Authorized.ResolveResult}

/-- A checked response at the first listener. No delivery of this Start
reply to either controller is required. -/
def Started (l : Listener) (h : DispatchHandle) (scope : String) (s t : Token) : Prop :=
  Refusal.RoundTrip ⟨h, .start⟩ scope ∧
  ∃ body status, l.run (encodeRequest ⟨h, .start⟩ scope) s = .ok (body, status) t ∧
    status.code = .ok ∧ Accepts scope (.start .started) ⟨h, .start⟩ body

private theorem started (first : Started l h scope s t) (live : scope.isEmpty = false) :
    ∃ u, Permitted l scope h s u ∧ l.worker.start h u = .ok .started t := by
  obtain ⟨codec, _, _, ran, ok, checked⟩ := first
  obtain ⟨u, actual, allowed, command, encoded⟩ := Completion.invoked live codec ran ok
  have decoded := (Completion.checked_reply encoded).2
  unfold Accepts at decoded checked
  cases Except.ok.inj (checked.symm.trans decoded)
  exact ⟨u, allowed, command.start⟩

/-- Recovery controller's adjacent calls and acceptance of the exact output. -/
def Calls (client : Client) (h : DispatchHandle) (accept : Evidence → IO Bool)
    (snap : Snapshot) (e : Evidence) (result : Authorized.ResolveResult)
    (s b o r t : Token) : Prop :=
  snap.localReply = some (.ok e) ∧
  Sent client h .bind (.binding .bound) s b ∧
  Sent client h .observe (.observation (some snap)) b o ∧
  accept e o = .ok true r ∧
  Sent client h (.complete e) (.completion (.decided result)) r t

private theorem calls {client : Client} {grant : Grant}
    (ok : client.advance grant accept s =
      .ok (.ok (.observed (some snap) none (some (.decided result)))) t) :
    ∃ e b o r, Calls client grant.handle accept snap e result s b o r t := by
  obtain ⟨b, u, o, bound, prior, seen, proposed⟩ := advance_observed ok
  obtain ⟨_, rfl⟩ := prior
  unfold Proposal at proposed
  split at proposed
  · rename_i e same
    obtain ⟨r, accepted, sent⟩ := proposed
    exact ⟨e, b, o, r, same, bound, seen, accepted, sent⟩
  · cases proposed.1

private theorem received {cmd : Command} {reply : Reply}
    (sent : Sent (viaGrpc call scope) h cmd reply a b) :
    (viaGrpc call scope).send h cmd a = ⟨.ok reply, b⟩ := by
  let checked := (viaGrpc call scope).send h cmd
  change EST.Out.ok (checked a).val (checked a).state = EST.Out.ok (.ok reply) b at sent
  cases run : checked a with
  | mk result after =>
    rw [run] at sent
    cases sent
    exact run

/-- Attribute each exchange to its actual invocation in order after Start.
The adapter supplies this order and cache continuity at the cuts, including
any unmodeled activity. The terminal read concerns the last invocation only. -/
def Linked (l : Listener) (call : Call) (h : DispatchHandle) (scope : String)
    (e : Evidence) (bytes : ByteArray) (x y s b o r t : Token) : Prop :=
  ∃ i j k m n z,
    Paired l call ⟨h, .bind⟩ scope s b i j ∧
    Paired l call ⟨h, .observe⟩ scope b o k m ∧
    Paired l call ⟨h, .complete e⟩ scope r t n z ∧
    ∀ u v w q, Permitted l scope h x u → Permitted l scope h i v →
      Permitted l scope h k w → Permitted l scope h n q →
      l.worker.Carries h u y w true ∧
      (∀ inserted phase seen, l.worker.Attachment h v j inserted phase →
        l.worker.observe h w = .ok (some seen) m → phase = seen.phase) ∧
      ∃ endRead, l.read h.key q = .ok (.terminal (.succeeded bytes)) endRead

open Hydra.Protocol.WorkerControl hiding Command Evidence

variable {history : String} {bytes : ByteArray}

private theorem route (pin : l.worker.ledgerIdentity = some history)
    (checked : Permitted l scope h a b) :
    l.route.read a = .ok (history, some scope) b := by
  obtain ⟨id, read, same, _⟩ := checked
  cases pin.symm.trans same
  exact read

private theorem replay {reply : Authorized.ResolveResult}
    (positive : reply = .committed ∨ reply = .alreadyCommitted)
    (terminal : Completion.terminalReply h e bytes = .decided reply) :
    reply = .alreadyCommitted ∧
    ∃ receipt, NativeResult.read h bytes = some receipt ∧ receipt.result.evidence = e ∧
      receipt.encode = bytes := by
  rcases positive with fresh | historical
  · subst reply
    unfold Completion.terminalReply at terminal
    split at terminal
    · cases terminal
    · split at terminal <;> cases terminal
  · subst reply
    obtain ⟨receipt, decoded, same⟩ := Completion.terminal_replay_iff.mp terminal
    exact ⟨rfl, receipt, decoded, same, Agent.Grpc.Completion.read_encode decoded⟩

/-- Work selected by the original proposal, including both the required
store namespace and the target that supplied the historical receipt. -/
def Selected (descriptor : String) (e : Evidence) (result : NativeResult.Result) : Prop :=
  ∃ expected, LaunchDescriptor.decode descriptor = .ok (.exact expected) ∧
    expected.derivationPath = e.derivationPath ∧ expected.outputName = e.outputName ∧
    expected.targetStore = some result.targetStore ∧ expected.storeDir = some result.storeDir ∧
    expected.originStore.isSome ∧ ∀ path, expected.outputPath = some path → path = e.outputPath

private theorem selected {receipt : NativeResult.Receipt h} {descriptor : String}
    (same : h.dispatch.descriptor = descriptor) (echo : receipt.result.evidence = e) :
    Selected descriptor e receipt.result := by
  subst descriptor e
  have valid := receipt.accepted
  unfold NativeResult.accepts at valid
  cases decoded : LaunchDescriptor.decode h.dispatch.descriptor with
  | error cause => simp [decoded, Except.toOption] at valid
  | ok value =>
    cases value with
    | legacy profile => simp [decoded, Except.toOption] at valid
    | exact expected =>
      simp only [decoded, Except.toOption, Bool.and_eq_true, beq_iff_eq] at valid
      obtain ⟨⟨⟨⟨⟨⟨⟨drv, name⟩, target⟩, dir⟩, origin⟩, agrees⟩, _⟩, _⟩ := valid
      refine ⟨expected, decoded, drv, name, target, dir, origin, ?_⟩
      intro path known
      rw [known, Option.all_some, beq_iff_eq] at agrees
      exact agrees

/-- A replacement that recovers an evidenced grant and accepts a local
result without another Start can only replay the exact stored success at
this terminal cut. The earlier Start and all three subsequent invocations
check the same route. The active sample has launch or recovery provenance.
The session ends at the modeled phase, without a post-completion read. -/
theorem after_recovery {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {proposal : GrantProposal.Call UInt64 UInt64 String} {grant : Grant}
    {lineage : LedgerLineage} {x y : Token}
    (pinned : store.lineage = some lineage)
    (same : l.worker.ledgerIdentity = some lineage.identity)
    (live : scope.isEmpty = false) (journal : l.worker.Journaled)
    (first : Started l grant.handle scope x y)
    (won : recover store proposal a = .ok (.granted grant) s)
    (ok : (viaGrpc call scope).advance grant accept s =
      .ok (.ok (.observed (some snap) none (some (.decided result)))) t)
    (positive : result = .committed ∨ result = .alreadyCommitted)
    (linked : ∀ e b o r, Calls (viaGrpc call scope) grant.handle accept snap e result s b o r t →
      Linked l call grant.handle scope e bytes x y s b o r t)
    (verified : Scoped.Origin → Prop) :
    let h := grant.handle
    let origin := (lineage.identity, h)
    l.worker.ledgerIdentity = store.lineage.map (·.identity) ∧
    store.lookupGrantReceipt proposal.key proposal.operation proposal.request a =
      .ok (some (.recorded (.granted h.dispatch.assignment))) s ∧
    h = ⟨proposal.key, ⟨proposal.operation, proposal.request.claimant,
      h.dispatch.assignment, proposal.request.descriptor⟩⟩ ∧
    l.route.claimant = proposal.request.claimant ∧ l.allowed proposal.request.descriptor = true ∧
    snap.phase = .active ∧ result = .alreadyCommitted ∧
    ∃ e b o r i j k m n z u v w q inserted bundle, ∃ (receipt : NativeResult.Receipt h),
      Calls (viaGrpc call scope) h accept snap e result s b o r t ∧
      Paired l call ⟨h, .bind⟩ scope s b i j ∧ Paired l call ⟨h, .observe⟩ scope b o k m ∧
      Paired l call ⟨h, .complete e⟩ scope r t n z ∧
      l.route.read x = .ok (lineage.identity, some scope) u ∧
      l.route.read i = .ok (lineage.identity, some scope) v ∧
      l.route.read k = .ok (lineage.identity, some scope) w ∧
      l.route.read n = .ok (lineage.identity, some scope) q ∧
      l.worker.start h u = .ok .started y ∧ l.worker.StartRead h u .pending ∧
      l.worker.bind h v = .ok .bound j ∧ l.worker.Attachment h v j inserted .active ∧
      l.worker.observe h w = .ok (some ⟨.active, some (.ok bundle)⟩) m ∧
      l.worker.Origin h bundle u y w m ∧
      bundle.derivationPath = e.derivationPath ∧ bundle.outputs.toList = [(e.outputName, e.outputPath)] ∧
      l.read h.key q = .ok (.terminal (.succeeded bytes)) z ∧
      NativeResult.read h bytes = some receipt ∧ receipt.result.evidence = e ∧ receipt.encode = bytes ∧
      Selected proposal.request.descriptor e receipt.result ∧
      let commands : List Command := [.start, .bind, .observe, .complete e]
      Trace (verified origin) .pending commands .active ∧
      ∃ events finish,
        (Exchange.network verified).MTr (Exchange.initial origin origin .pending commands) events finish ∧
        Exchange.completed origin .active finish ∧
        Exchange.reports verified origin .pending commands events .active := by
  obtain ⟨assignment, lookup, handle⟩ := (recover_iff ..).mp won
  obtain ⟨u, initial, launched⟩ := started first live
  obtain ⟨_, _, _, handed⟩ := ExecutionAuthority.Worker.start_handoff launched journal
  obtain ⟨e, b, o, r, clientCalls⟩ := calls ok
  obtain ⟨i, j, k, m, n, z, bindPair, observePair, completePair, continuity⟩ := linked e b o r clientCalls
  have trace := clientCalls
  obtain ⟨localReply, bound, observed, _, sent⟩ := trace
  obtain ⟨v, bindRoute, bind⟩ := bindPair.interpreted (received bound) live
  obtain ⟨w, observeRoute, observe⟩ := observePair.interpreted (received observed) live
  obtain ⟨q, completeRoute, complete⟩ := completePair.interpreted (received sent) live
  obtain ⟨keep, agree, endRead, terminal⟩ := continuity u v w q initial bindRoute observeRoute completeRoute
  obtain ⟨reply, rfl⟩ := (Completion.interpreted_terminal terminal).mp complete
  obtain ⟨already, receipt, decoded, exactReply, encoded⟩ :=
    replay positive (Control.Reply.completion.inj reply.symm)
  obtain ⟨inserted, attached, attachment⟩ := ExecutionAuthority.Worker.bind_attachment bind.bind
  obtain ⟨⟨phase, action⟩, read, samePhase, evidence⟩ := Agent.Grpc.interpreted_observation observe.observation
  have aligned := agree _ _ _ attachment read
  change attached = phase at aligned
  subst attached
  cases action with
  | none => simp [localReply] at evidence
  | some action =>
    cases action with
    | error => simp [localReply] at evidence
    | ok bundle =>
      obtain ⟨echo, named, echoed⟩ := evidence
      rw [localReply] at echoed
      cases echoed
      obtain ⟨active, origin⟩ := ExecutionAuthority.Worker.start_origin launched journal keep read
      have activePhase := active rfl
      subst phase
      obtain ⟨drv, outputs⟩ := NativeResult.evidenceOf_exact named
      have checked := initial
      obtain ⟨_, _, _, claimant, descriptor⟩ := checked
      rw [handle] at claimant descriptor
      refine ⟨by rw [pinned]; exact same, by rw [handle]; exact lookup, by rw [handle], claimant,
        descriptor, samePhase.symm, already, e, b, o, r, i, j, k, m, n, _, u, v, w, q, inserted,
        bundle, receipt, clientCalls, bindPair, observePair, completePair, route same initial,
        route same bindRoute, route same observeRoute, route same completeRoute, launched,
        handed.pending, bind.bind, attachment, read, origin, drv, outputs, terminal, decoded,
        exactReply, encoded, selected (by rw [handle]) exactReply, ?_⟩
      have trace : Trace (verified (lineage.identity, grant.handle)) .pending
          [.start, .bind, .observe, .complete e] .active :=
        .cons (.started .pending) (.cons (.rebound .active (by decide))
          (.cons (.observed _) (.cons (.completed .active e) (.nil .active))))
      exact ⟨trace, Exchange.realizes trace⟩

end Hydra.Controller.WorkerDispatch.Client.Replacement
