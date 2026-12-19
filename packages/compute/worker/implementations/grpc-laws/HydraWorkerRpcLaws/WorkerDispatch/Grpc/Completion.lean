module

public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerRpcLaws.Grpc.Routes
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Refusal
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Reply
public import HydraWorkerServer.Grpc
public import HydraTransport.Grpc.Routes
public import HydraWorkerServerLaws.Grpc
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorker.ReservationScope.Core
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.WorkerDispatch.Grpc
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Refusal
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Reply
import all HydraWorkerRpcLaws.Grpc.Routes
import all HydraWorkerServer.Grpc
import all HydraWorkerServerLaws.Grpc
import all HydraNixExecution.NativeResult
import all HydraTransport.Grpc.Routes
import all HydraTransport.Grpc
import HydraFoundationProof.WP

/-! Pair successful Complete exchanges with the evidenced worker's
registered Control route. The first handler may have lost its reply.
A retry reads a later cut of the same protected decision history. -/

namespace Hydra.Controller.WorkerDispatch.Client.Completion

open Hydra.Agent Hydra.Completion
open Hydra.Protocol.AuthorityCall (Answered Value answered_iff)
open Hydra.Agent.Control (CompletionReply DispatchHandle Evidence Reply)
open Hydra.Agent.Grpc (Request RouteAuthority)
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Agent.Grpc (encodeRequest encodeReply checkedReply decodeReply serviceName methodName interpret completeEvidenced)
open Hydra.WP Std.WP

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : ST.Internal.Void IO.RealWorld} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : ST.Internal.Void IO.RealWorld}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_pure {α : Type} (a : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Native" => ExecutionAuthority.Worker UInt64 UInt64 String
  Store.Realization.Bundle (Evidenced.Decision ByteArray)
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

/-- A configured evidenced worker with health, optional footprint probes
and the reservation route checked for each command. -/
public structure Listener where
  /-- Native worker receiving commands. -/
  worker : Native
  /-- Read the decision for one request generation. -/
  read : Key → IO (Evidenced.Observation ByteArray)
  /-- Executable used to check new results. -/
  nix : System.FilePath
  /-- Descriptor admission policy. -/
  allowed : String → Bool
  /-- Authority for reservation history, activation and claimant. -/
  route : RouteAuthority
  /-- Enable both footprint probes. -/
  probes : Bool
  /-- Claimant used by the optional probes. -/
  probeClaimant : UInt64
  /-- Activation used by the optional probes. -/
  probeScope : String
  /-- Single store path lookup. -/
  scalar : String → IO (Option Nat)
  /-- Group store path lookup. -/
  batch : Array String → IO (Option Nat)

/-- Look up Control in the installed method table and invoke it with one request. -/
public def Listener.runIn (l : Listener) (mode : NativeResult.DescriptorMode) (bytes : ByteArray) :
    IO (ByteArray × _root_.Grpc.Status) :=
  let base := Agent.Grpc.Routes.base l.probes l.probeClaimant l.probeScope l.scalar l.batch
  let server := Agent.Grpc.registerEvidenced base l.worker l.read l.nix l.allowed (some l.route) mode
  match Transport.Grpc.Routes.lookup server "/hydra.worker.v1.RealizationWorker/Control" with
  | some (.clientStream f) => f #[bytes]
  | _ => throw (IO.userError "Control callback missing")

/-- The default listener uses the exact launch descriptor. -/
public abbrev Listener.run (l : Listener) (bytes : ByteArray) := l.runIn .exact bytes

variable {mode : NativeResult.DescriptorMode}

private theorem installed (l : Listener) (bytes : ByteArray) :
    l.runIn mode bytes = Refusal.serve l.worker.ledgerIdentity l.allowed (some l.route)
      (interpret l.worker fun h e => completeEvidenced l.worker l.read l.nix h e mode) bytes := by
  unfold Listener.runIn Agent.Grpc.Routes.base
  cases l.probes <;> rfl

variable {l : Listener} {scope : String} {q : Request} {s t : Token}
  {body : ByteArray} {status : _root_.Grpc.Status}

/-- Successful route check at this worker and approval of the exact launch descriptor. -/
public def Permitted (l : Listener) (scope : String) (h : DispatchHandle) (s u : Token) : Prop :=
  ∃ id, l.route.read s = .ok (id, some scope) u ∧ l.worker.ledgerIdentity = some id ∧
    l.route.claimant = h.dispatch.claimant ∧ l.allowed h.dispatch.descriptor = true

/-- An OK handler emission on a nonempty scope reaches the pinned interpreter. -/
public theorem invoked (nonempty : scope.isEmpty = false)
    (codec : Refusal.RoundTrip q scope)
    (ran : l.runIn mode (encodeRequest q scope) s = .ok (body, status) t)
    (ok : status.code = .ok) :
    ∃ u reply, Permitted l scope q.handle s u ∧
      Agent.Grpc.InterpretedCommand l.worker l.read l.nix q.handle q.command reply u t mode ∧
      checkedReply q reply scope = .ok body := by
  rw [installed] at ran
  unfold Refusal.RoundTrip at codec
  simp only [Refusal.serve, Agent.Grpc.registerControl, Agent.Grpc.registerScopedControl,
    Refusal.serve_register, codec] at ran
  cases read : l.route.read s with
  | error =>
    simp only [Refusal.caught_bind, read] at ran
    obtain ⟨hpair, _⟩ := eio_pure_ok ran
    cases hpair
    cases ok
  | ok pair u =>
    obtain ⟨id, retained⟩ := pair
    simp only [Refusal.caught_bind, Refusal.pure_step, read] at ran
    split at ran
    · next permitted =>
      split at ran
      · next allowed =>
        simp only [Refusal.caught_bind] at ran
        split at ran
        · rename_i reply v handled
          cases encoded : checkedReply q reply scope <;> rw [encoded] at ran
          · obtain ⟨hpair, _⟩ := eio_pure_ok ran
            cases hpair
            cases ok
          · obtain ⟨hpair, rfl⟩ := eio_pure_ok ran
            cases hpair
            obtain ⟨pin, granted⟩ := ReservationScope.permitsWorker_iff.mp permitted
            cases retained with
            | none => simp [ReservationScope.permits, nonempty] at granted
            | some activation =>
              obtain ⟨rfl, same⟩ := ReservationScope.permits_scoped_iff.mp granted
              exact ⟨u, reply, ⟨id, read, pin, same, allowed⟩, handled, encoded⟩
        · obtain ⟨hpair, _⟩ := eio_pure_ok ran
          cases hpair
          cases ok
      · obtain ⟨hpair, _⟩ := eio_pure_ok ran
        cases hpair
        cases ok
    · obtain ⟨hpair, _⟩ := eio_pure_ok ran
      cases hpair
      cases ok

variable {h : DispatchHandle} {e : Evidence} {result : Authorized.ResolveResult}

/-- The listener returned a successful message classified by the client's
checker. This does not require the message to reach a caller. -/
public def Emitted (l : Listener) (h : DispatchHandle) (e : Evidence) (scope : String)
    (result : Authorized.ResolveResult) (s t : Token) : Prop :=
  let request : Request := ⟨h, .complete e⟩
  ∃ body status, l.run (encodeRequest request scope) s = .ok (body, status) t ∧
    status.code = .ok ∧ Accepts scope (.completion (.decided result)) request body

/-- Each successful encoding at the registered handler checks against
the original request and reproduces the actual interpreter result. -/
public theorem checked_reply {reply : Reply} (ok : checkedReply q reply scope = .ok body) :
    encodeReply q reply scope = .ok body ∧ Accepts scope reply q body :=
  Client.checked_reply ok

/-- Every positive response can be attributed to an actual interpreter
call and its receipt source, including a concurrent replay in the guard. -/
public theorem Emitted.source (served : Emitted l h e scope result s t)
    (nonempty : scope.isEmpty = false)
    (codec : Refusal.RoundTrip ⟨h, .complete e⟩ scope)
    (positive : result = .committed ∨ result = .alreadyCommitted) :
    ∃ u, Permitted l scope h s u ∧
      Agent.Grpc.InterpretedCompletion l.worker l.read l.nix h e result u t ∧
      Agent.Grpc.Completion.Source l.worker l.read l.nix h e result u t := by
  obtain ⟨_, _, ran, good, decoded⟩ := served
  obtain ⟨u, reply, permitted, effect, encoded⟩ := invoked nonempty codec ran good
  have actual := (checked_reply encoded).2
  unfold Accepts at actual decoded
  cases Except.ok.inj (decoded.symm.trans actual)
  exact ⟨u, permitted, effect, Agent.Grpc.interpreted_completion effect positive⟩

/-- External attribution relates this caller exchange to this listener
invocation. The handler receives the exact request and returns the same
payload and status code. Matching bytes alone cannot establish delivery. -/
public def Paired (l : Listener) (call : Call) (q : Request) (scope : String)
    (a b s t : Token) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  ∀ response, call serviceName methodName (encodeRequest q scope) a = .ok response b →
    ∃ status, l.runIn mode (encodeRequest q scope) s = .ok (response.message, status) t ∧
      status.code = response.status.code

variable {call : Call} {a b : Token}

/-- The callback checked the exact command and returned the result of
the authorized interpreter invocation. The pair selects the invocation.
Repeated bytes alone cannot select a worker or an attempt. -/
public theorem Paired.interpreted {reply : Reply}
    (paired : Paired l call q scope a b s t mode)
    (received : (viaGrpc call scope).send q.handle q.command a = ⟨.ok reply, b⟩)
    (nonempty : scope.isEmpty = false) :
    ∃ u, Permitted l scope q.handle s u ∧
      Agent.Grpc.InterpretedCommand l.worker l.read l.nix q.handle q.command reply u t mode := by
  have codec : Refusal.RoundTrip q scope := viaGrpc_request received
  obtain ⟨response, called, good, checked, _⟩ := viaGrpc_answered received
  obtain ⟨status, ran, same⟩ := paired response called
  obtain ⟨u, actual, permitted, interpreted, encoded⟩ := invoked nonempty codec ran (same.trans good)
  have decoded := (checked_reply encoded).2
  unfold Accepts at decoded checked
  cases Except.ok.inj (checked.symm.trans decoded)
  exact ⟨u, permitted, interpreted⟩

/-- Each successful scheduler command sampled its own deadline and used
the configured endpoint for Control. The paired listener supplied this
reply under its checked route and descriptor policy. -/
public theorem Paired.scheduler {endpoint : Transport.Grpc.Endpoint} {reply : Reply}
    (paired : Paired l (ScopedTransport.endpointCall endpoint) q scope a b s t mode)
    (received : (ScopedTransport.viaGrpc (ScopedTransport.endpointCall endpoint)).send
      scope q.handle q.command a = ⟨.ok reply, b⟩)
    (nonempty : scope.isEmpty = false) :
    ∃ deadline mid response status u,
      (liftM endpoint.deadline : IO Nat) a = .ok deadline mid ∧
      endpoint.callBefore deadline serviceName methodName (encodeRequest q scope)
        Transport.Grpc.systemResolve mid =
        .ok response b ∧
      l.runIn mode (encodeRequest q scope) s = .ok (response.message, status) t ∧
      status.code = .ok ∧ response.status.code = .ok ∧
      Accepts scope reply q response.message ∧
      (∀ old : Value Request ByteArray,
        Answered (Accepts scope reply) q old [response.message] response.message) ∧
      Permitted l scope q.handle s u ∧
      Agent.Grpc.InterpretedCommand l.worker l.read l.nix q.handle q.command reply u t mode := by
  obtain ⟨u, allowed, interpreted⟩ := paired.interpreted received nonempty
  obtain ⟨response, called, good, checked, _⟩ :=
    viaGrpc_answered (call := ScopedTransport.endpointCall endpoint) (scope := scope)
      (handle := q.handle) (command := q.command) received
  obtain ⟨status, ran, same⟩ := paired response called
  obtain ⟨deadline, mid, clock, used⟩ := eio_bind_ok called
  exact ⟨deadline, mid, response, status, u, clock, used, ran, same.trans good, good,
    checked, fun _ => answered_iff.mpr ⟨rfl, checked⟩, allowed, interpreted⟩

/-- A journaled Start emitted a positive reply which the controller
might never receive. The later attempt can run on a different cache.
With an active read, that cache reports only its own retained action. -/
public theorem start_retry {retry : Listener} {x y : Token} {answer : WorkerExecution.StartResult}
    (first : ∃ body status, l.run (encodeRequest ⟨h, .start⟩ scope) s = .ok (body, status) t ∧
      status.code = .ok ∧ Accepts scope (.start .started) ⟨h, .start⟩ body)
    (journal : l.worker.Journaled)
    (paired : Paired retry call ⟨h, .start⟩ scope a b x y)
    (received : (viaGrpc call scope).send h .start a = ⟨.ok (.start answer), b⟩)
    (nonempty : scope.isEmpty = false)
    (samePin : l.worker.ledgerIdentity = retry.worker.ledgerIdentity) :
    ∃ id u v acquired submitted,
      Permitted l scope h s u ∧ Permitted retry scope h x v ∧
      l.route.read s = .ok (id, some scope) u ∧ retry.route.read x = .ok (id, some scope) v ∧
      l.worker.Acquired h acquired submitted ∧ l.worker.Handoff h u acquired submitted t ∧
      retry.worker.start h v = .ok answer y ∧
      ∀ present, retry.worker.StartRead h v .active → retry.worker.StartAction h v present →
        answer = if present then .existing else .unavailable := by
  have codec : Refusal.RoundTrip ⟨h, .start⟩ scope := viaGrpc_request received
  obtain ⟨_, _, ran, good, checked⟩ := first
  obtain ⟨u, actual, allowed, command, encoded⟩ := invoked nonempty codec ran good
  have decoded := (checked_reply encoded).2
  unfold Accepts at decoded checked
  cases Except.ok.inj (checked.symm.trans decoded)
  obtain ⟨acquired, submitted, permission, handoff⟩ :=
    ExecutionAuthority.Worker.start_handoff command.start journal
  obtain ⟨v, later, retried⟩ := paired.interpreted received nonempty
  have originalAllowed := allowed
  have retryAllowed := later
  obtain ⟨id, original, pin, _⟩ := allowed
  obtain ⟨other, read, pinned, _⟩ := later
  have same := Option.some.inj (pin.symm.trans (samePin.trans pinned))
  subst other
  exact ⟨id, u, v, acquired, submitted, originalAllowed, retryAllowed, original, read, permission, handoff,
    retried.start, fun _ seen kept => ExecutionAuthority.Worker.active_retry retried.start seen kept⟩

/-- The typed response identifies the callback's actual request and the
matching server emission under the supplied transport association. -/
public theorem Paired.emitted (paired : Paired l call ⟨h, .complete e⟩ scope a b s t)
    (received : (viaGrpc call scope).send h (.complete e) a =
      ⟨.ok (.completion (.decided result)), b⟩) :
    Emitted l h e scope result s t := by
  obtain ⟨response, called, good, checked, _⟩ := viaGrpc_answered received
  obtain ⟨status, ran, same⟩ := paired response called
  exact ⟨_, status, ran, same.trans good, checked⟩

/-- The original dispatch was pending at resolution, and this successful
commit precedes the retry's read cut in one protected decision history. -/
public def Committed (h : DispatchHandle) (receipt : NativeResult.Receipt h) (cut : Ledger) : Prop :=
  ∃ prior : Ledger, prior.authority.pendingDispatch h.key = some h.dispatch ∧
    let resolved := prior.resolve h.key h.dispatch.claimant h.dispatch.assignment
      (.succeeded receipt.encode)
    resolved.1 = .committed ∧ Relation.ReflTransGen Step resolved.2 cut

/-- Interpret only the guard reached by this original invocation.
There is no premise about unrelated calls that share its output state. -/
public def BeforeRetry (l : Listener) (h : DispatchHandle) (e : Evidence) (scope : String)
    (s t : Token) (cut : Ledger) : Prop :=
  ∀ u history v receipt,
    Permitted l scope h s u →
    Agent.Grpc.InterpretedCompletion l.worker l.read l.nix h e .committed u t →
    l.read h.key u = .ok history v →
    Agent.Grpc.Completion.Fresh l.worker l.nix h e receipt .committed v t →
    Committed h receipt cut

/-- The first callback captured an exact native receipt and committed
it. The first response need never have reached the controller. -/
public def Published (l : Listener) (h : DispatchHandle) (e : Evidence) (scope : String)
    (s t : Token) (cut : Ledger) (receipt : NativeResult.Receipt h) : Prop :=
  receipt.result.evidence = e ∧
  (∃ u history v, Permitted l scope h s u ∧
    Agent.Grpc.InterpretedCompletion l.worker l.read l.nix h e .committed u t ∧
    l.read h.key u = .ok history v ∧
    Agent.Grpc.Completion.Fresh l.worker l.nix h e receipt .committed v t) ∧
  Committed h receipt cut ∧ cut.read h.key = .terminal (.succeeded receipt.encode)

variable {cut : Ledger}

/-- A successful first commit preserves its exact bytes to the later
read cut. In particular, a concurrent replay cannot be the first commit. -/
public theorem Emitted.published (served : Emitted l h e scope .committed s t)
    (nonempty : scope.isEmpty = false)
    (codec : Refusal.RoundTrip ⟨h, .complete e⟩ scope)
    (ordered : BeforeRetry l h e scope s t cut) :
    ∃ receipt, Published l h e scope s t cut receipt := by
  obtain ⟨u, permitted, effect, receipt, eq, prior | fresh⟩ :=
    served.source nonempty codec (.inl rfl)
  · cases prior.1
  obtain ⟨history, v, read, _, captured⟩ := fresh
  have committed := ordered u history v receipt permitted effect read captured
  refine ⟨receipt, eq, ⟨u, history, v, permitted, effect, read, captured⟩, committed, ?_⟩
  obtain ⟨_, _, decided, suffix⟩ := committed
  exact retained suffix (positive_read (.inl decided))

/-- A successful retry after a committed cut is a historical read of
the same canonical bytes. The worker cache and listener may have changed.
The retry needs no live result on the new worker. Physical settlement remains separate. -/
public theorem historical {retry : Listener} {x y : Token}
    (original : Emitted l h e scope .committed s t)
    (paired : Paired retry call ⟨h, .complete e⟩ scope a b x y)
    (received : (viaGrpc call scope).send h (.complete e) a =
      ⟨.ok (.completion (.decided result)), b⟩)
    (positive : result = .committed ∨ result = .alreadyCommitted)
    (nonempty : scope.isEmpty = false)
    (ordered : BeforeRetry l h e scope s t cut)
    (samePin : l.worker.ledgerIdentity = retry.worker.ledgerIdentity)
    (atRead : ∀ u, Permitted retry scope h x u → ∃ v, retry.read h.key u = .ok (cut.read h.key) v) :
    result = .alreadyCommitted ∧
    ∃ receipt replay u v id response status,
      call serviceName methodName (encodeRequest ⟨h, .complete e⟩ scope) a = .ok response b ∧
      retry.run (encodeRequest ⟨h, .complete e⟩ scope) x = .ok (response.message, status) y ∧
      response.status.code = .ok ∧ status.code = .ok ∧
      Accepts scope (.completion (.decided .alreadyCommitted)) ⟨h, .complete e⟩ response.message ∧
      Published l h e scope s t cut receipt ∧
      l.route.read s = .ok (id, some scope) u ∧
      retry.route.read x = .ok (id, some scope) v ∧
      Permitted retry scope h x v ∧
      Agent.Grpc.InterpretedCompletion retry.worker retry.read retry.nix h e .alreadyCommitted v y ∧
      retry.read h.key v = .ok (.terminal (.succeeded receipt.encode)) y ∧
      NativeResult.read h receipt.encode = some replay ∧
      replay.result.evidence = e ∧ replay.encode = receipt.encode := by
  have codec : Refusal.RoundTrip ⟨h, .complete e⟩ scope := viaGrpc_request received
  obtain ⟨receipt, issued⟩ := original.published nonempty codec ordered
  obtain ⟨v, permitted, command, replay, echo, branch⟩ :=
    (paired.emitted received).source nonempty codec positive
  obtain ⟨w, observed⟩ := atRead v permitted
  rw [issued.2.2.2] at observed
  rcases branch with ⟨rfl, read, decoded⟩ | ⟨_, _, read, before, _⟩
  · have bytes := Evidenced.Decision.succeeded.inj (Evidenced.Observation.terminal.inj
      (EST.Out.ok.inj (read.symm.trans observed)).1)
    rw [bytes] at read decoded
    obtain ⟨u, _, _, ⟨id, first, pin, _⟩, _⟩ := issued.2.1
    have idPermitted := permitted
    obtain ⟨other, second, later, _⟩ := idPermitted
    have same := Option.some.inj (pin.symm.trans (samePin.trans later))
    subst other
    obtain ⟨response, called, ok, checked, _⟩ := viaGrpc_answered received
    obtain ⟨status, served, code⟩ := paired response called
    exact ⟨rfl, receipt, replay, u, v, id, response, status, called, served, ok, code.trans ok,
      checked, issued, first, second, permitted, command, read, decoded, echo, bytes⟩
  · rw [observed] at read
    cases read
    rcases before with impossible | impossible | impossible <;> cases impossible

/-- Interpret a retained successful decision for one exact dispatch and
submitted evidence. An unrecognised receipt has no attributable result. -/
public def terminalReply (h : DispatchHandle) (e : Evidence) (bytes : ByteArray)
    (mode : NativeResult.DescriptorMode := .exact) : CompletionReply :=
  match NativeResult.read h bytes mode with
  | none => .unknown
  | some receipt =>
    .decided (if receipt.result.evidence = e then .alreadyCommitted else .conflict)

/-- At a successful terminal read, the interpreter finishes at the read's
state. None of the fresh observation, capture or proposal runs, even when
the final reply is a conflict or the receipt is unrecognised. -/
public theorem interpreted_terminal {u v : Token} {bytes : ByteArray} {reply : Reply}
    (read : l.read h.key u = .ok (.terminal (.succeeded bytes)) v) :
    Agent.Grpc.InterpretedCommand l.worker l.read l.nix h (.complete e) reply u t mode ↔
      reply = .completion (terminalReply h e bytes mode) ∧ t = v := by
  unfold Agent.Grpc.InterpretedCommand interpret completeEvidenced terminalReply
  dsimp only
  cases decoded : NativeResult.read h bytes mode <;>
    (rw [map_eq_pure_bind, EIO.bind_of_ok _ (by
      rw [EIO.bind_of_ok _ read]
      dsimp only
      rw [decoded]
      exact eio_pure _ v)]
     dsimp only
     exact ⟨fun eq => let ⟨heq, ht⟩ := eio_pure_ok eq; ⟨by cases heq; rfl, ht.symm⟩,
       fun pair => by rw [pair.1, pair.2]; exact eio_pure _ v⟩)

/-- Historical replay identifies a valid receipt for this exact handle
and the same submitted evidence, in both directions. -/
public theorem terminal_replay_iff {bytes : ByteArray} :
    terminalReply h e bytes mode = .decided .alreadyCommitted ↔
      ∃ receipt, NativeResult.read h bytes mode = some receipt ∧ receipt.result.evidence = e := by
  unfold terminalReply
  cases decoded : NativeResult.read h bytes mode with
  | none => simp
  | some receipt =>
    by_cases sameEvidence : receipt.result.evidence = e <;> simp [sameEvidence]

/-- A receipt checked for one exact handle cannot support a completed
historical read at any other handle, even if its artifact still matches. -/
public theorem terminal_other_dispatch {other : DispatchHandle} {bytes : ByteArray}
    {receipt : NativeResult.Receipt h mode} (decoded : NativeResult.read h bytes mode = some receipt)
    (different : h ≠ other) : terminalReply other e bytes mode = .unknown := by
  unfold terminalReply
  cases checked : NativeResult.read other bytes mode with
  | none => rfl
  | some _ => exact (different (Agent.Grpc.Completion.read_unique decoded checked).1).elim

/-- For an attributed response to a terminal readback, the typed endpoints
finish one request and one classified reply. The read and its resulting
reply determine the whole modeled local exchange independently of cache
contents. Relating the read to a particular protected history is separate. -/
public theorem Paired.terminal_projection {bytes : ByteArray} {reply : Reply}
    (paired : Paired l call ⟨h, .complete e⟩ scope a b s t mode)
    (received : (viaGrpc call scope).send h (.complete e) a = ⟨.ok reply, b⟩)
    (nonempty : scope.isEmpty = false)
    (terminal : ∀ u, Permitted l scope h s u →
      ∃ v, l.read h.key u = .ok (.terminal (.succeeded bytes)) v) :
    (∃ u, Permitted l scope h s u ∧ l.read h.key u = .ok (.terminal (.succeeded bytes)) t) ∧
    ∀ old : Value Request Reply,
      Answered (fun request response =>
        request = ⟨h, .complete e⟩ ∧ response = .completion (terminalReply h e bytes mode))
        ⟨h, .complete e⟩ old [reply] reply := by
  obtain ⟨u, permitted, run⟩ := paired.interpreted received nonempty
  obtain ⟨v, read⟩ := terminal u permitted
  obtain ⟨answer, rfl⟩ := (interpreted_terminal read).mp run
  exact ⟨⟨u, permitted, read⟩, fun _ => answered_iff.mpr ⟨rfl, rfl, answer⟩⟩

local notation "EvidenceLedger" => EvidenceStore UInt64 UInt64 String ByteArray

/-- A reply to this command reports the exact return of the installed
resolve call, including its IO endpoints. -/
public def GuardAnswer (store : EvidenceLedger) (h : DispatchHandle) (e : Evidence)
    (bytes : ByteArray) (v t : Token) (request : Request) (reply : Reply) : Prop :=
  request = ⟨h, .complete e⟩ ∧ ∃ result, reply = .completion (.decided result) ∧
    store.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) v =
      .ok result t

variable {store : EvidenceLedger} {v : Token} {bytes : ByteArray}

/-- Even an unchanged echo cannot justify reporting a different return
code or attributing the same report to a replacement dispatch. -/
public theorem GuardAnswer.unique {other : DispatchHandle} {changed : Authorized.ResolveResult}
    (first : GuardAnswer store h e bytes v t ⟨h, .complete e⟩ (.completion (.decided result)))
    (second : GuardAnswer store h e bytes v t ⟨other, .complete e⟩ (.completion (.decided changed))) :
    other = h ∧ changed = result := by
  obtain ⟨_, _, eq, called⟩ := first
  obtain ⟨same, _, eq', called'⟩ := second
  cases same
  cases eq
  cases eq'
  exact ⟨rfl, (EST.Out.ok.inj (called'.symm.trans called)).1⟩

/-- The installed listener read pending before proposing. A concurrent
winner may still make this guard a replay. Place the returned dispatch,
this guard and the later read in one protected history. -/
public theorem Paired.guarded_session {i j x y : Token} {answer : Evidenced.Observation ByteArray}
    (paired : Paired l call ⟨h, .complete e⟩ scope a b s t mode)
    (received : (viaGrpc call scope).send h (.complete e) a =
      ⟨.ok (.completion (.decided result)), b⟩)
    (nonempty : scope.isEmpty = false)
    (positive : result = .committed ∨ result = .alreadyCommitted)
    (pending : ∀ u, Permitted l scope h s u → ∃ w, l.read h.key u = .ok .pending w)
    (uses : l.worker.UsesExecutionAt h store.execution)
    (dispatch : store.dispatch h.key i = .ok (some h.dispatch) j)
    (read : store.read h.key x = .ok answer y)
    (aligned : ∀ (receipt : NativeResult.Receipt h mode) v,
      l.worker.Guard h (.succeeded receipt.encode) result v t →
      Explains store h receipt.encode result answer i j v t x y cut) :
    ∃ receipt : NativeResult.Receipt h mode, ∃ u w v,
      Permitted l scope h s u ∧ l.read h.key u = .ok .pending w ∧
      receipt.result.evidence = e ∧
      Agent.Grpc.Completion.Fresh l.worker l.nix h e receipt result w t ∧
      l.worker.Guard h (.succeeded receipt.encode) result v t ∧
      (∀ old : Value Request Reply, Answered (GuardAnswer store h e receipt.encode v t)
        ⟨h, .complete e⟩ old [.completion (.decided result)] (.completion (.decided result))) ∧
      answer = .terminal (.succeeded receipt.encode) ∧
      completed cut h.key = some (.completed h (.succeeded receipt.encode)) ∧
      Protocol.CompletionSession.Step (.assigned h)
        (.completed h (Evidenced.Decision.succeeded receipt.encode)) ∧
      cut.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded receipt.encode) =
        (.alreadyCommitted, cut) := by
  obtain ⟨u, permitted, invoked⟩ := paired.interpreted received nonempty
  obtain ⟨w, initial⟩ := pending u permitted
  obtain ⟨receipt, echo, historical | proposed⟩ :=
    Agent.Grpc.interpreted_completion invoked positive
  · rw [initial] at historical
    cases historical.2.1
  obtain ⟨history, z, before, _, fresh⟩ := proposed
  rw [initial] at before
  cases before
  have captured := fresh
  obtain ⟨_, _, _, v, _, _, _, _, guard⟩ := fresh
  have resolved := guard.call_at uses
  obtain ⟨_, _, issued, prior, status, suffix, projection⟩ :=
    aligned receipt v guard dispatch resolved read
  obtain ⟨phase, recorded, retry⟩ := confirmed issued prior (status.symm ▸ positive) suffix
  exact ⟨receipt, u, w, v, permitted, initial, echo, captured, guard,
    fun _ => answered_iff.mpr ⟨rfl, rfl, result, rfl, resolved⟩,
    projection.symm.trans recorded, phase, ⟨.complete _ _⟩, retry⟩

end Hydra.Controller.WorkerDispatch.Client.Completion
