module

public import HydraFoundationProof.WP

public import HydraWorkerServer.Grpc
public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraQueueLaws.WorkerDispatch.Projected
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerServerLaws.Grpc
import all HydraWorkerServerLaws.Grpc
import all HydraAuthority.WorkerExecution

/-! A controller advance through a fresh launch and guarded commit.
The controller and worker have separate IO boundaries. Delivery relates
the two sequences. No wire, process or persistence law is implicit. -/

namespace Hydra.Controller.WorkerDispatch.GrpcHistory

open Hydra.Agent
open Hydra.Agent.Control (DispatchHandle Snapshot Evidence)
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Completion

open Hydra.WP
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

variable {h : DispatchHandle} {client : Client} {grant : Grant} {worker : Native}
    {s t : World} {accept : Evidence → IO Bool} {snap : Snapshot}
    {read : Key → IO (Evidenced.Observation ByteArray)} {nix : System.FilePath}

/-- The exact five client calls and policy decision with adjacent IO boundaries. -/
public def Accepted (client : Client) (h : DispatchHandle) (accept : Evidence → IO Bool)
    (p snap : Snapshot) (e : Evidence) (s t : World) : Prop :=
  ∃ b i l o r, p.phase = .pending ∧ snap.localReply = some (.ok e) ∧
    Sent client h .bind (.binding .bound) s b ∧
    Sent client h .observe (.observation (some p)) b i ∧
    Sent client h .start (.start .started) i l ∧
    Sent client h .observe (.observation (some snap)) l o ∧
    accept e o = .ok true r ∧
    Sent client h (.complete e) (.completion (.decided .committed)) r t

/-- The evidence accepted by the caller comes from its second snapshot.
The client returns the commit only after sending that exact evidence. -/
public theorem advance_accepted
    (ok : client.advance grant accept s =
      .ok (.ok (.observed (some snap) (some .started) (some (.decided .committed)))) t) :
    ∃ p e, Accepted client grant.handle accept p snap e s t := by
  obtain ⟨b,l,o,bound,prior,final,proposal⟩ := advance_observed ok
  obtain ⟨p,i,pending,first,started⟩ := prior
  unfold Proposal at proposal
  split at proposal
  · rename_i e reply
    obtain ⟨r, allowed, completed⟩ := proposal
    exact ⟨p,e,b,i,l,o,r,pending,reply,bound,first,started,final,allowed,completed⟩
  · cases proposal.1

/-- IO boundaries at the invoked worker. Commands can have intervening
activity at that worker, even while one controller is sequential. -/
public structure Calls where
  /-- Binding invocation. -/
  bind : World × World
  /-- First observation. -/
  initial : World × World
  /-- Launch request. -/
  launch : World × World
  /-- Observation before the controller's decision. -/
  result : World × World
  /-- Completion invocation, which performs a separate read. -/
  proposal : World × World

/-- The five corresponding replies in the native worker interpreter. -/
public def Served (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (h : DispatchHandle) (p snap : Snapshot) (e : Evidence)
    (c : Calls) : Prop :=
  let atWorker := Grpc.InterpretedCommand worker read nix h
  atWorker .bind (.binding .bound) c.bind.1 c.bind.2 ∧
  atWorker .observe (.observation (some p)) c.initial.1 c.initial.2 ∧
  atWorker .start (.start .started) c.launch.1 c.launch.2 ∧
  atWorker .observe (.observation (some snap)) c.result.1 c.result.2 ∧
  atWorker (.complete e) (.completion (.decided .committed)) c.proposal.1 c.proposal.2

/-- Preserve the launched entry until the result observation, and again
until the completion handler has read the current non-success status.
The observation inside completion then starts at that read's output. -/
public def Continuous (worker : Native) (h : DispatchHandle)
    (read : Key → IO (Evidenced.Observation ByteArray)) (c : Calls) : Prop :=
  worker.Carries h c.launch.1 c.launch.2 c.result.1 true ∧
    ∀ status u, read h.key c.proposal.1 = .ok status u →
      (status = .unknown ∨ status = .pending ∨ status = .terminal .cancelled) →
      worker.Carries h c.launch.1 c.launch.2 u true

/-- Actual bind, pending observation, launch, two positive worker reads
and the precise successful capture and guard call. The outputs of the
two reads have the same selected evidence, without a bundle equality or
quiescence requirement. -/
public def Committed (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (h : DispatchHandle) (e : Evidence) (c : Calls) : Prop :=
  worker.bind h c.bind.1 = .ok .bound c.bind.2 ∧
  (∃ localReply, worker.observe h c.initial.1 = .ok (some ⟨.pending,localReply⟩) c.initial.2) ∧
  worker.start h c.launch.1 = .ok .started c.launch.2 ∧
  ∃ first second status u v w, ∃ (receipt : NativeResult.Receipt h),
    worker.observe h c.result.1 = .ok (some ⟨.active,some (.ok first)⟩) c.result.2 ∧
    worker.Origin h first c.launch.1 c.launch.2 c.result.1 c.result.2 ∧
    NativeResult.evidenceOf first = some e ∧
    read h.key c.proposal.1 = .ok status u ∧
    (status = .unknown ∨ status = .pending ∨ status = .terminal .cancelled) ∧
    worker.observe h u = .ok (some ⟨.active,some (.ok second)⟩) v ∧
    worker.Origin h second c.launch.1 c.launch.2 u v ∧
    NativeResult.evidenceOf second = some e ∧
    NativeResult.capture nix h e second v = .ok (some receipt) w ∧
    receipt.result.evidence = e ∧
    worker.Guard h (.succeeded receipt.encode) .committed w c.proposal.2

/-- Connect the submitted command sequence to the underlying worker calls.
Delivery, correct routing to one cache and retention of the entry across
the samples are explicit premises. A committed guard status alone does
not prove persistence, task completion or physical settlement. -/
public theorem advance_committed
    (ok : client.advance grant accept s =
      .ok (.ok (.observed (some snap) (some .started) (some (.decided .committed)))) t)
    (journal : worker.Journaled)
    (paired : ∀ p e, Accepted client grant.handle accept p snap e s t →
      ∃ c, Served worker read nix grant.handle p snap e c ∧ Continuous worker grant.handle read c) :
    snap.phase = .active ∧ ∃ p e c, Accepted client grant.handle accept p snap e s t ∧
      Served worker read nix grant.handle p snap e c ∧ Committed worker read nix grant.handle e c := by
  obtain ⟨p, e, accepted⟩ := advance_accepted ok
  obtain ⟨c, served, keep⟩ := paired p e accepted
  have exp := accepted
  obtain ⟨_,_,_,_,_,pending,reply,_⟩ := exp
  obtain ⟨bound, initial, started, result, decided⟩ := served
  obtain ⟨⟨before,prior⟩,initialRead,beforePhase,_⟩ :=
    Grpc.interpreted_observation initial.observation
  change before = p.phase at beforePhase
  have : before = .pending := beforePhase.trans pending
  clear beforePhase
  subst before
  obtain ⟨⟨phase,localReply⟩,seen,eq,evidence⟩ :=
    Grpc.interpreted_observation result.observation
  cases localReply with
  | none => simp [reply] at evidence
  | some output =>
    cases output with
    | error => simp [reply] at evidence
    | ok first =>
      obtain ⟨echo, named, same⟩ := evidence
      rw [reply] at same
      cases same
      obtain ⟨active, origin⟩ := Worker.start_origin started.start journal keep.1 seen
      have firstPhase := active rfl
      subst phase
      obtain ⟨receipt, echo, historical | fresh⟩ :=
        Grpc.interpreted_completion (result := .committed) (worker := worker)
          (handle := grant.handle) (read := read) (nix := nix) (echo := e)
          (s := c.proposal.1) (t := c.proposal.2) decided (.inl rfl)
      · cases historical.1
      obtain ⟨status, u, priorRead, statusCase, phase, second, v, w, checked, _, secondNamed,
        capture, guard⟩ := fresh
      obtain ⟨again, source⟩ :=
        Worker.start_origin started.start journal (keep.2 _ _ priorRead statusCase) checked
      have secondPhase := again rfl
      subst phase
      exact ⟨eq.symm, p, e, c, accepted, ⟨bound,initial,started,result,decided⟩, bound.bind,
        ⟨_, initialRead⟩, started.start, first, second, status, u, v, w, receipt, seen,
        origin, named, priorRead, statusCase, checked, source, secondNamed, capture, echo, guard⟩

open Hydra.Protocol.WorkerControl hiding Evidence

/-- Project the suffix starting at the first actual phase sample. There
is no assumption about the initial binding phase. The final active phase
belongs to the sample inside completion, not a post-commit cache read. -/
public theorem advance_projection {history : String} {policy : Control.Evidence → IO Bool}
    (pinned : worker.ledgerIdentity = some history)
    (ok : client.advance grant policy s =
      .ok (.ok (.observed (some snap) (some .started) (some (.decided .committed)))) t)
    (journal : worker.Journaled)
    (paired : ∀ p e, Accepted client grant.handle policy p snap e s t →
      ∃ c, Served worker read nix grant.handle p snap e c ∧ Continuous worker grant.handle read c)
    (verified : Scoped.Origin → Prop) :
    let origin := (history, grant.handle)
    worker.ledgerIdentity = some origin.1 ∧
    ∃ p e c, Accepted client grant.handle policy p snap e s t ∧
      Served worker read nix grant.handle p snap e c ∧ Committed worker read nix grant.handle e c ∧
      let commands : List Control.Command := [.observe, .start, .observe, .complete e]
      Trace (verified origin) p.phase commands snap.phase ∧
      ∃ events finish,
        Exchange.network.MTr (Exchange.initial verified origin origin p.phase commands) events finish ∧
        Exchange.completed origin snap.phase finish ∧
        Exchange.reports verified origin p.phase commands events snap.phase := by
  obtain ⟨active, p, e, c, accepted, served, committed⟩ := advance_committed ok journal paired
  refine ⟨pinned, p, e, c, accepted, served, committed, ?_⟩
  obtain ⟨_,_,_,_,_,pending,_⟩ := accepted
  simp only [active, pending]
  refine ⟨?_, ?_⟩
  · exact .cons (.observed _) (.cons (.started .pending)
      (.cons (.observed .active) (.cons (.completed .active e) (.nil .active))))
  · exact Exchange.realizes (.cons (.observed _) (.cons (.started .pending)
      (.cons (.observed .active) (.cons (.completed .active e) (.nil .active)))))

end Hydra.Controller.WorkerDispatch.GrpcHistory

/-! Native endpoints of the observation projection. Matching a successful
unary call to a particular server invocation requires transport evidence. -/

namespace Hydra.Controller.WorkerDispatch.GrpcObservation

open Hydra.Agent.Control (DispatchHandle Snapshot)
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Controller.NamedRealizationConsumer (Identity)
open Hydra.WP

variable {call : String → String → ByteArray → IO _root_.Grpc.CallResult}
    {h : DispatchHandle} {snap : Snapshot} {s t : World}
    {id : Identity} {activation : String} {allowed : UInt64}
    {worker : Worker UInt64 UInt64 String Hydra.Store.Realization.Bundle Decision}

/-- A native server observation supplies the worker phase and invocation
required by the projection when the activated route check is supplied. -/
public theorem matched_interpreter
    (permitted : Hydra.Agent.ReservationScope.permitsWorker worker.ledgerIdentity
      (some id.history) (some activation) allowed h.dispatch.claimant id.scope = true)
    (result : Hydra.Agent.Grpc.Interpreted worker h snap s t) :
    Projected.Matched worker id h snap activation allowed s t := by
  obtain ⟨observed, read, phase, _⟩ := Hydra.Agent.Grpc.interpreted_observation result
  exact ⟨permitted, observed, read, phase⟩

/-- Supply the delivery premise of `Projected.advance_projection` by relating
the native client and interpreter results. The relation may record which
server invocation accounts for each client observation. No such relation is
inferred from repeated identical replies. -/
public theorem paired (linked : World → World → World → World → Prop)
    (native : ∀ u v, Hydra.Agent.Grpc.callVia call ⟨h, .observe⟩ id.scope u =
        .ok (.ok (.observation (some snap))) v →
      ∃ a b, linked u v a b ∧
        Hydra.Agent.ReservationScope.permitsWorker worker.ledgerIdentity
          (some id.history) (some activation) allowed h.dispatch.claimant id.scope = true ∧
        Hydra.Agent.Grpc.Interpreted worker h snap a b) :
    ∀ u v, ((ScopedTransport.viaGrpc call).send id.scope h .observe).toIO u =
        .ok (.ok (.observation (some snap))) v →
      ∃ a b, linked u v a b ∧ Projected.Matched worker id h snap activation allowed a b := by
  intro u v sent
  obtain ⟨a, b, corresponding, permitted, result⟩ := native u v (via_observation sent)
  exact ⟨a, b, corresponding, matched_interpreter permitted result⟩

end Hydra.Controller.WorkerDispatch.GrpcObservation
