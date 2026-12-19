module

public import HydraNixExecution.NativeResult
public import HydraNixExecutionLaws.NativeResult
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
public import HydraWorkerLaws.ExecutionAuthority.Caches
public import HydraWorkerLaws.ExecutionAuthority.CompletionExchange
public import HydraWorkerLaws.ExecutionAuthority.Origin
import HydraFoundationProof.WP
import all HydraAuthority.WorkerExecution
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.WorkerDispatch.Grpc
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Reply
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import all HydraNixExecution.NativeResult

/-! Recover a grant and advance it after a controller replacement. The
earlier launch and the replacement's commands run on one evidenced worker.
A terminal readback alone need not supply a live observation. -/

namespace Hydra.Controller.WorkerDispatch.Client.Replacement

open Hydra.Agent Hydra.Completion
open Hydra.Agent.Control (DispatchHandle Evidence Reply Command Snapshot)
open Hydra.Controller.WorkerDispatch.Client.Completion (Listener Paired Permitted)
open Hydra.Agent.Grpc (encodeRequest)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

variable {l : Listener} {h : DispatchHandle} {scope : String} {call : Call}
  {s t a b : Token} {snap : Snapshot} {accept : Evidence → IO Bool}
  {e : Evidence} {result : Authorized.ResolveResult}

/-- A checked response at the first listener. No delivery of this Start
reply to either controller is required. -/
public def Started (l : Listener) (h : DispatchHandle) (scope : String) (s t : Token) : Prop :=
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
public def Calls (client : Client) (h : DispatchHandle) (accept : Evidence → IO Bool)
    (snap : Snapshot) (e : Evidence) (result : Authorized.ResolveResult)
    (s b o r t : Token) : Prop :=
  snap.localReply = some (.ok e) ∧
  Sent client h .bind (.binding .bound) s b ∧
  Sent client h .observe (.observation (some snap)) b o ∧
  accept e o = .ok true r ∧
  Sent client h (.complete e) (.completion (.decided result)) r t

/-- Recover the adjacent call suffix from the replacement controller return. -/
public theorem calls {client : Client} {grant : Grant}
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
    (viaGrpc call scope).send h cmd a = ⟨.ok reply, b⟩ :=
  Hydra.WP.BaseIO.toIO_eq_ok.mp sent

/-- Attribute each exchange to its actual invocation in order after Start.
The adapter supplies this order and cache continuity at the cuts, including
any unmodeled activity. The terminal read concerns the last invocation only. -/
public def Linked (l : Listener) (call : Call) (h : DispatchHandle) (scope : String)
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
public def Selected (descriptor : String) (e : Evidence) (result : NativeResult.Result) : Prop :=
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
public theorem after_recovery {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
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
        Exchange.network.MTr (Exchange.initial verified origin origin .pending commands) events finish ∧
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

open Hydra.Agent.ExecutionAuthority
open Hydra.Agent.ExecutionAuthority.CompletionHistory (Ledger retained positive_read)
local notation "Image" => ExecutionAuthority.Worker.CacheImage Store.Realization.Bundle

/-- One occurrence in the provider's ordered log of a single listener,
dispatch and activation. Positions distinguish identical attempts. The
delivery bit is a transport observation, separate from the handler return. -/
public structure Invocation where
  /-- Operation submitted for this dispatch. -/
  command : Command
  /-- Checked response emitted by the listener. -/
  reply : Reply
  /-- Listener state at entry to the handler. -/
  input : Token
  /-- Listener state when the handler returns. -/
  output : Token
  /-- Whether the controller received this response. -/
  delivered : Bool

/-- Only responses heard by a controller. An unanswered invocation remains
in the cache order even if its checked response was discarded. -/
public def Invocation.heard (visit : Invocation) : Option Reply :=
  if visit.delivered then some visit.reply else none

/-- An intervening positive Bind or Observe, with a checked server emission.
Interpret the locked read against the supplied image, without assuming a
phase or the presence of a local action. -/
public def Probe (l : Listener) (scope : String) (h : DispatchHandle) (image : Image)
    (visit : Invocation) : Prop :=
  let request : Agent.Grpc.Request := ⟨h, visit.command⟩
  Refusal.RoundTrip request scope ∧
  (∃ body status, l.run (encodeRequest request scope) visit.input = .ok (body, status) visit.output ∧
    status.code = .ok ∧ Accepts scope visit.reply request body) ∧
  ((visit.command = .bind ∧ visit.reply = .binding .bound ∧
      ∀ u, Permitted l scope h visit.input u → l.worker.BindInput u image) ∨
    (visit.command = .observe ∧ (∃ snap, visit.reply = .observation (some snap)) ∧
      ∀ u, Permitted l scope h visit.input u → l.worker.ObserveInput u image))

/-- The adapter supplies its ordered slice from the emitted Start to the
replacement's terminal read. Each sampled lock sees the entire image
written by Start. This allows writes that restore the same image before
the next read. Decision writes are independent.
A covered commit may have been made by a different caller. -/
public def Ordered (l : Listener) (call : Call) (h : DispatchHandle) (scope : String)
    (snap : Snapshot) (e : Evidence) (result : Authorized.ResolveResult)
    (receipt : NativeResult.Receipt h) (cut : Ledger) (log : List Invocation)
    (x y s b o r t : Token) : Prop :=
  Completion.Committed h receipt cut ∧
  ∃ image retries heard i j k m n z,
    log = ⟨.start, .start .started, x, y, heard⟩ :: retries ++
      [⟨.bind, .binding .bound, i, j, true⟩, ⟨.observe, .observation (some snap), k, m, true⟩,
       ⟨.complete e, .completion (.decided result), n, z, true⟩] ∧
    (∀ visit ∈ retries, Probe l scope h image visit) ∧
    Paired l call ⟨h, .bind⟩ scope s b i j ∧
    Paired l call ⟨h, .observe⟩ scope b o k m ∧
    Paired l call ⟨h, .complete e⟩ scope r t n z ∧
    (∀ u, Permitted l scope h x u → l.worker.Posted h u y image) ∧
    (∀ v, Permitted l scope h i v → l.worker.BindInput v image) ∧
    (∀ w, Permitted l scope h k w → l.worker.ObserveInput w image) ∧
    (∀ q, Permitted l scope h n q → ∃ endRead, l.read h.key q = .ok (cut.read h.key) endRead)

variable {x y o r : Token} {receipt : NativeResult.Receipt h} {cut : Ledger}
    {log : List Invocation}

/-- The raw read and write images discharge both continuity premises of
replacement recovery. The protected decision suffix supplies the bytes. -/
public theorem Ordered.linked
    (ordered : Ordered l call h scope snap e result receipt cut log x y s b o r t)
    (first : Started l h scope x y) (live : scope.isEmpty = false)
    (journal : l.worker.Journaled) :
    Linked l call h scope e receipt.encode x y s b o r t := by
  obtain ⟨⟨_, _, committed, suffix⟩, image, _, _, i, j, k, m, n, z, _, _, bind, observe, complete,
    post, bindAt, observeAt, decision⟩ := ordered
  refine ⟨i, j, k, m, n, z, bind, observe, complete, ?_⟩
  intro u v w q startRoute bindRoute observeRoute completeRoute
  obtain ⟨a, startPin, start⟩ := started first live
  obtain ⟨_, read, _⟩ := startPin
  have ⟨_, other, _⟩ := startRoute
  cases (EST.Out.ok.inj (read.symm.trans other)).2
  have write := post u startRoute
  have sample := observeAt w observeRoute
  obtain ⟨endRead, answer⟩ := decision q completeRoute
  rw [retained suffix (positive_read (.inl committed))] at answer
  exact ⟨write.carries sample, fun _ _ _ attached seen =>
    (write.rebound start journal (bindAt v bindRoute) attached).2.trans
      (write.observed start journal sample seen).symm, endRead, answer⟩

private theorem Probe.step {visit : Invocation} {image : Image} {u : Token}
    (probe : Probe l scope h image visit) (live : scope.isEmpty = false)
    (journal : l.worker.Journaled) (pin : l.worker.ledgerIdentity = some history)
    (write : l.worker.Posted h u y image) (start : l.worker.start h u = .ok .started y)
    (verified : Prop) :
    (∃ v, l.route.read visit.input = .ok (history, some scope) v) ∧
    Step verified .active visit.command .active ∧
    ∀ snapshot, visit.reply = .observation (some snapshot) → snapshot.phase = .active := by
  obtain ⟨command, reply, a, b, heard⟩ := visit
  obtain ⟨codec, ⟨_, _, run, ok, checked⟩, kind⟩ := probe
  obtain ⟨v, _, auth, actual, encoded⟩ := Completion.invoked live codec run ok
  have decoded := (Completion.checked_reply encoded).2
  unfold Accepts at checked decoded
  cases Except.ok.inj (checked.symm.trans decoded)
  refine ⟨⟨v, route pin auth⟩, ?_⟩
  dsimp only at kind ⊢
  rcases kind with ⟨rfl, rfl, input⟩ | ⟨rfl, ⟨seen, rfl⟩, input⟩
  · obtain ⟨_, _, attached⟩ := ExecutionAuthority.Worker.bind_attachment actual.bind
    obtain ⟨rfl, rfl⟩ := write.rebound start journal (input v auth) attached
    have ran : Caches.Event.Ran l.worker (history, h) ⟨.bind false .active, heard, v, b⟩ :=
      ⟨pin, journal, actual.bind, attached, by decide⟩
    exact ⟨Caches.Event.step ran _, by simp⟩
  · obtain ⟨localRow, read, eq, _⟩ := Agent.Grpc.interpreted_observation actual.observation
    have active := write.observed start journal (input v auth) read
    have ran : Caches.Event.Ran l.worker (history, h) ⟨.observe .active, heard, v, b⟩ :=
      ⟨pin, journal, localRow, read, active⟩
    exact ⟨Caches.Event.step ran _, by simpa using eq.symm.trans active⟩

private theorem checked {cmd : Command} {reply : Reply} {i j : Token}
    (pair : Paired l call ⟨h, cmd⟩ scope a b i j)
    (sent : Sent (viaGrpc call scope) h cmd reply a b) :
    Refusal.RoundTrip ⟨h, cmd⟩ scope ∧
    ∃ body status, l.run (encodeRequest ⟨h, cmd⟩ scope) i = .ok (body, status) j ∧
      status.code = .ok ∧ Accepts scope reply ⟨h, cmd⟩ body := by
  obtain ⟨response, called, good, decoded, _⟩ := viaGrpc_answered (received sent)
  obtain ⟨status, ran, same⟩ := pair response called
  exact ⟨viaGrpc_request (received sent), _, _, ran, same.trans good, decoded⟩

/-- Guarded routes whose effects remain in the authorized history. -/
public def stable (path : Scoped.Route) : Prop := path.permitted ∧ path.observed = path.destination

/-- Map handler occurrences to worker deliveries, including any that lost
their reply. Only the initial Start changes the modeled phase. -/
public def deliveries (path : Scoped.Route) : List Invocation → List Scoped.Delivery
  | [] => []
  | launch :: rest => ⟨path, launch.command, .pending, .active⟩ ::
      rest.map fun v => ⟨path, v.command, .active, .active⟩

/-- The heard replies alone cannot distinguish a dropped invocation
from its omission, whereas the worker deliveries differ even in length. -/
public theorem lost_reply (path : Scoped.Route) (v : Invocation) (rest : List Invocation)
    (lost : v.delivered = false) :
    (v :: rest).filterMap Invocation.heard = rest.filterMap Invocation.heard ∧
    (deliveries path (v :: rest)).length ≠ (deliveries path rest).length := by
  cases rest <;> simp [Invocation.heard, lost, deliveries]

private theorem liftSteps {path : Scoped.Route} {state : Scoped.State}
    {launch : Invocation} {rest : List Invocation} {verified : Scoped.Origin → Prop}
    (guard : stable path) (pending : state path.cache = .pending)
    (start : Step (verified path.cache) .pending launch.command .active)
    (later : ∀ v ∈ rest, Step (verified path.cache) .active v.command .active) :
    (∃ final, (Scoped.session stable verified).MTr state (deliveries path (launch :: rest)) final ∧
      final path.target = .active) ∧
    Trace (verified path.target) .pending ((launch :: rest).map Invocation.command) .active := by
  have aligned : Scoped.Aligned stable :=
    (Scoped.aligned_iff_stable (accept := stable) (fun _ ok => ok.1)).mpr (fun _ ok => ok.2)
  have same := aligned path guard
  let first : Scoped.Delivery := ⟨path, launch.command, .pending, .active⟩
  let visit := fun v : Invocation => (⟨path, v.command, .active, .active⟩ : Scoped.Delivery)
  have loop (current : Scoped.State) (atCache : current path.cache = .active) :
      (Scoped.session stable verified).MTr current (rest.map visit) current := by
    induction rest with
    | nil => exact .refl
    | cons v vs ih =>
      refine .stepL ⟨guard, atCache, later v (by simp), ?_⟩ (ih (fun w hw => later w (by simp [hw])))
      funext origin
      simp only [visit, Scoped.Delivery.apply]
      split
      · subst origin
        exact atCache
      · rfl
  have active : first.apply state path.cache = .active := by simp [first, Scoped.Delivery.apply]
  have run : (Scoped.session stable verified).MTr state (deliveries path (launch :: rest))
      (first.apply state) :=
    .stepL ⟨guard, pending, start, rfl⟩ (loop _ active)
  have last : first.apply state path.target = .active := by rw [← same]; exact active
  refine ⟨⟨_, run, last⟩, ?_⟩
  have trace := Scoped.project_trace aligned path.target run
  have beginAt : state path.target = .pending := by rw [← same]; exact pending
  rw [beginAt, last] at trace
  simpa [deliveries, Scoped.Delivery.commandFor, List.filterMap_map, Function.comp_def] using trace

/-- The handler order, including all intermediate probes, projects to a
single destination session. Assume a stable destination separately from
the worker's route read. The modeled Complete stutters at the last local
sample. It does not attest the physical state after the decision read. -/
public theorem Ordered.scoped
    (ordered : Ordered l call h scope snap e result receipt cut log x y s b o r t)
    (first : Started l h scope x y) (live : scope.isEmpty = false)
    (journal : l.worker.Journaled) (pin : l.worker.ledgerIdentity = some history)
    (client : Calls (viaGrpc call scope) h accept snap e result s b o r t)
    (positive : result = .committed ∨ result = .alreadyCommitted)
    {destination : String} (unchanged : history = destination)
    (verified : Scoped.Origin → Prop) (state : Scoped.State)
    (pending : state (history, h) = .pending) :
    let path : Scoped.Route := ⟨h, history, history, destination, some scope, l.route.claimant, scope⟩
    result = .alreadyCommitted ∧
    (∀ visit ∈ log, (∃ v, l.route.read visit.input = .ok (history, some scope) v) ∧
      ∀ sample, visit.reply = .observation (some sample) → sample.phase = .active) ∧
    (∃ final, (Scoped.session stable verified).MTr state (deliveries path log) final ∧
      final path.target = .active) ∧
    Trace (verified path.target) .pending (log.map Invocation.command) .active := by
  intro path
  obtain ⟨⟨_, _, committed, suffix⟩, image, retries, heard, i, j, k, m, n, z, hlog, probes,
    bind, observe, complete, post, bindAt, observeAt, decision⟩ := ordered
  obtain ⟨_, bound, observed, _, sent⟩ := client
  obtain ⟨u, auth, start⟩ := started first live
  have guard : stable path :=
    ⟨ReservationScope.permitsWorker_iff.mpr
      ⟨rfl, ReservationScope.permits_scoped_iff.mpr ⟨rfl, auth.choose_spec.2.2.1⟩⟩, unchanged⟩
  obtain ⟨q, allowed, actual⟩ := complete.interpreted (received sent) live
  obtain ⟨endRead, answer⟩ := decision q allowed
  rw [retained suffix (positive_read (.inl committed))] at answer
  obtain ⟨reply, _⟩ := (Completion.interpreted_terminal answer).mp actual
  have already := (replay positive (Control.Reply.completion.inj reply.symm)).1
  let launch : Invocation := ⟨.start, .start .started, x, y, heard⟩
  let attach : Invocation := ⟨.bind, .binding .bound, i, j, true⟩
  let sample : Invocation := ⟨.observe, .observation (some snap), k, m, true⟩
  let last : Invocation := ⟨.complete e, .completion (.decided result), n, z, true⟩
  let middle := retries ++ [attach, sample]
  have events : log = launch :: (middle ++ [last]) :=
    hlog.trans (by simp [middle, launch, attach, sample, last])
  have all (visit) (mem : visit ∈ middle) : Probe l scope h image visit := by
    rcases List.mem_append.mp mem with earlier | final
    · exact probes _ earlier
    simp only [List.mem_cons, List.not_mem_nil, or_false] at final
    rcases final with rfl | rfl
    · have checkedBind := checked bind bound
      exact ⟨checkedBind.1, checkedBind.2, .inl ⟨rfl, rfl, bindAt⟩⟩
    · have checkedObserve := checked observe observed
      exact ⟨checkedObserve.1, checkedObserve.2, .inr ⟨rfl, ⟨snap, rfl⟩, observeAt⟩⟩
  have steps (v) (mem : v ∈ middle) :=
    (all v mem).step live journal pin (post u auth) start (verified path.cache)
  obtain ⟨_, _, _, handoff⟩ := ExecutionAuthority.Worker.start_handoff start journal
  have ran : Caches.Event.Ran l.worker (history, h) ⟨.start .pending .started, heard, u, y⟩ :=
    ⟨pin, journal, start, handoff.pending⟩
  rw [events]
  refine ⟨already, ?_, liftSteps guard pending (Caches.Event.step ran _) ?_⟩
  · intro v mem
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | mid | rfl
    · exact ⟨⟨u, route pin auth⟩, by simp [launch]⟩
    · exact ⟨(steps v mid).1, (steps v mid).2.2⟩
    · exact ⟨⟨q, route pin allowed⟩, by simp [last]⟩
  · intro v mem
    rcases List.mem_append.mp mem with mid | final
    · exact (steps v mid).2.1
    have : v = last := List.mem_singleton.mp final
    subst v
    exact .completed .active e

end Hydra.Controller.WorkerDispatch.Client.Replacement
