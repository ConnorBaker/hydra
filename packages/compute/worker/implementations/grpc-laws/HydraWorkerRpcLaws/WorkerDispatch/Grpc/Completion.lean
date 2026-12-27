module

public import HydraNixExecution.NativeResult
public import HydraNixExecutionLaws.NativeResult
public import HydraWorkerLaws.ExecutionAuthority.Caches
public import HydraWorkerLaws.ExecutionAuthority.CompletionExchange
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerRpcLaws.Grpc.Routes
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
public import HydraWorkerRpcLaws.NamedAuthority.Resolve
public import HydraWorkerServer.Grpc
public import HydraWorkerServerLaws.Grpc
public import HydraTransport.Grpc.Routes
public import HydraTransport.Grpc.Callback
public import HydraTransportLaws.Grpc.Unary
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission
public import HydraWorkerLaws.WorkerDispatch.RecoveredReport
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraFoundationProof.WP
import all HydraAuthority.WorkerExecution
import all HydraCompletionApi.Reserved
import all HydraSessions.AuthorityCall
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorker.ReservationScope.Core
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.Grpc.RouteCheck
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission
import all HydraWorkerRpc.WorkerDispatch.Grpc
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc
import all HydraWorkerRpcLaws.Grpc.Routes
import all HydraWorkerServer.Grpc
import all HydraWorkerServerLaws.Grpc
import all HydraNixExecution.NativeResult
import all HydraTransport.Grpc.Callback
import all HydraTransport.Grpc.Routes
import all HydraTransport.Grpc

/-! Pair successful Complete exchanges with the evidenced worker's Control route,
including recovery across missing replies, unavailable peers, and listener replacements. -/

namespace Hydra.Controller.WorkerDispatch.Client.Completion
open Hydra.Agent Hydra.Completion Hydra.WP Std.WP
open Hydra.Protocol.AuthorityCall (Answered Value answered_iff)
open Hydra.Agent.Control (CompletionReply DispatchHandle Evidence Reply)
open Hydra.Agent.Grpc (Request RouteAuthority encodeRequest encodeReply checkedReply
  decodeReply serviceName methodName interpret completeEvidenced)
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Agent.ExecutionAuthority.CompletionHistory (grants confirmed_from_grant)
local notation "Native" => ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult
local notation "Authority" => ReservedEvidenceStore UInt64 UInt64 String ByteArray

/-- A configured evidenced worker with health, optional footprint probes and route check. -/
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
  match Transport.Grpc.Routes.lookup (Agent.Grpc.registerEvidenced
    (Agent.Grpc.Routes.base l.probes l.probeClaimant l.probeScope l.scalar l.batch)
    l.worker l.read l.nix l.allowed (some l.route) mode) "/hydra.worker.v1.RealizationWorker/Control" with
  | some (.clientStream f) => f #[bytes]
  | _ => throw (IO.userError "Control callback missing")

/-- The default listener uses the exact launch descriptor. -/
public abbrev Listener.run (l : Listener) (bytes : ByteArray) := l.runIn .exact bytes

variable {mode later : NativeResult.DescriptorMode} {l retry : Listener} {scope : String}
  {q : Request} {s t a b x y : World} {body : ByteArray} {status : _root_.Grpc.Status} {call : Call}

private theorem installed (l : Listener) (bytes : ByteArray) :
    l.runIn mode bytes = Refusal.serve l.worker.ledgerIdentity l.allowed (some l.route)
      (interpret l.worker fun h e => completeEvidenced l.worker l.read l.nix h e mode) bytes := by
  unfold Listener.runIn Agent.Grpc.Routes.base; cases l.probes <;> rfl

/-- Successful route check at this worker and approval of the exact launch descriptor. -/
public def Permitted (l : Listener) (scope : String) (h : DispatchHandle) (s u : World) : Prop :=
  ∃ id, l.route.read s = .ok (id, some scope) u ∧ l.worker.ledgerIdentity = some id ∧
    l.route.claimant = h.dispatch.claimant ∧ l.allowed h.dispatch.descriptor = true

/-- An OK handler emission on a nonempty scope reaches the pinned interpreter. -/
public theorem invoked (nonempty : scope.isEmpty = false) (codec : Refusal.RoundTrip q scope)
    (ran : l.runIn mode (encodeRequest q scope) s = .ok (body, status) t) (ok : status.code = .ok) :
    ∃ u reply, Permitted l scope q.handle s u ∧
      Agent.Grpc.InterpretedCommand l.worker l.read l.nix q.handle q.command reply u t mode ∧
      checkedReply q reply scope = .ok body := by
  rw [installed] at ran; unfold Refusal.serve Agent.Grpc.registerControl Agent.Grpc.registerScopedControl at ran
  have hpath : s!"/{serviceName}/{methodName}" = "/hydra.worker.v1.RealizationWorker/Control" := rfl
  rw [← hpath, Transport.Grpc.Routes.lookup_registerUnary_empty] at ran
  obtain ⟨u, reply, id, read, pin, same, allowed, handled, encoded⟩ :=
    Refusal.scoped_ok codec nonempty ⟨_, hpath ▸ Transport.Grpc.Routes.lookup_registerUnary_empty .., ran⟩ ok
  exact ⟨u, reply, ⟨id, read, pin, same, allowed⟩, handled, encoded⟩

variable {h other : DispatchHandle} {e submitted : Evidence} {result : Authorized.ResolveResult}

/-- The listener returned a successful message classified by the client's checker (delivery not required). -/
public def Emitted (l : Listener) (h : DispatchHandle) (e : Evidence) (scope : String)
    (result : Authorized.ResolveResult) (s t : World) : Prop :=
  let request : Request := ⟨h, .complete e⟩
  ∃ body status, l.run (encodeRequest request scope) s = .ok (body, status) t ∧
    status.code = .ok ∧ Accepts scope (.completion (.decided result)) request body

/-- Interpret any checked, OK server emission under a nonempty scope. -/
private theorem emitted_interpreted {reply : Reply} (nonempty : scope.isEmpty = false)
    (codec : Refusal.RoundTrip q scope) (ran : l.runIn mode (encodeRequest q scope) s = .ok (body, status) t)
    (ok : status.code = .ok) (checked : Accepts scope reply q body) :
    ∃ u, Permitted l scope q.handle s u ∧
      Agent.Grpc.InterpretedCommand l.worker l.read l.nix q.handle q.command reply u t mode := by
  obtain ⟨u, _, permitted, interpreted, encoded⟩ := invoked nonempty codec ran ok
  have decoded := (Client.checked_reply encoded).2; unfold Accepts at decoded checked
  cases Except.ok.inj (checked.symm.trans decoded); exact ⟨u, permitted, interpreted⟩

private theorem permitted_id {id : String} (pin : l.worker.ledgerIdentity = some id) (checked : Permitted l scope h a b) :
    l.route.read a = .ok (id, some scope) b := by
  obtain ⟨_, read, same, _⟩ := checked; cases pin.symm.trans same; exact read

private theorem committed_fresh (nonempty : scope.isEmpty = false)
    (codec : Refusal.RoundTrip ⟨h, .complete e⟩ scope)
    (ran : l.runIn mode (encodeRequest ⟨h, .complete e⟩ scope) s = .ok (body, status) t)
    (ok : status.code = .ok) (checked : Accepts scope (.completion (.decided .committed)) ⟨h, .complete e⟩ body) :
    ∃ u history v, ∃ receipt : NativeResult.Receipt h mode, Permitted l scope h s u ∧
      Agent.Grpc.InterpretedCompletion l.worker l.read l.nix h e .committed u t mode ∧
      l.read h.key u = .ok history v ∧ Agent.Grpc.Completion.Fresh l.worker l.nix h e receipt .committed v t ∧
      receipt.result.evidence = e := by
  obtain ⟨u, permitted, command⟩ := emitted_interpreted nonempty codec ran ok checked
  obtain ⟨receipt, echo, prior | ⟨history, v, read, _, captured⟩⟩ := Agent.Grpc.interpreted_completion command (.inl rfl)
  · cases prior.1
  exact ⟨u, history, v, receipt, permitted, command, read, captured, echo⟩

/-- Every positive response attributes to an interpreter call and receipt source. -/
public theorem Emitted.source (served : Emitted l h e scope result s t) (nonempty : scope.isEmpty = false)
    (codec : Refusal.RoundTrip ⟨h, .complete e⟩ scope) (positive : result = .committed ∨ result = .alreadyCommitted) :
    ∃ u, Permitted l scope h s u ∧
      Agent.Grpc.InterpretedCompletion l.worker l.read l.nix h e result u t ∧
      Agent.Grpc.Completion.Source l.worker l.read l.nix h e result u t :=
  let ⟨_, _, ran, good, decoded⟩ := served
  let ⟨u, permitted, effect⟩ := emitted_interpreted nonempty codec ran good decoded
  ⟨u, permitted, effect, Agent.Grpc.interpreted_completion effect positive⟩

/-- Relates a caller exchange to a listener invocation returning the same payload and status code. -/
public def Paired (l : Listener) (call : Call) (q : Request) (scope : String)
    (a b s t : World) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  ∀ response, call serviceName methodName (encodeRequest q scope) a = .ok response b →
    ∃ status, l.runIn mode (encodeRequest q scope) s = .ok (response.message, status) t ∧ status.code = response.status.code

/-- Pair a typed client response with the matching server emission. -/
public theorem Paired.checked {cmd : Hydra.Agent.Control.Command} {reply : Reply}
    (paired : Paired l call ⟨h, cmd⟩ scope a b s t mode)
    (received : (viaGrpc call scope).send h cmd a = ⟨.ok reply, b⟩) :
    Refusal.RoundTrip ⟨h, cmd⟩ scope ∧ ∃ body status, l.runIn mode (encodeRequest ⟨h, cmd⟩ scope) s = .ok (body, status) t ∧
      status.code = .ok ∧ Accepts scope reply ⟨h, cmd⟩ body :=
  let ⟨response, called, good, accepted, _⟩ := viaGrpc_answered received
  let ⟨_, ran, same⟩ := paired response called
  ⟨viaGrpc_request received, _, _, ran, same.trans good, accepted⟩

/-- The callback checked the exact command and returned the authorized interpreter result. -/
public theorem Paired.interpreted {reply : Reply} (paired : Paired l call q scope a b s t mode)
    (received : (viaGrpc call scope).send q.handle q.command a = ⟨.ok reply, b⟩) (nonempty : scope.isEmpty = false) :
    ∃ u, Permitted l scope q.handle s u ∧ Agent.Grpc.InterpretedCommand l.worker l.read l.nix q.handle q.command reply u t mode :=
  let ⟨codec, _, _, ran, good, checked⟩ := paired.checked received; emitted_interpreted nonempty codec ran good checked

/-- Each successful scheduler command sampled a deadline and used the paired listener endpoint. -/
public theorem Paired.scheduler {endpoint : Transport.Grpc.Endpoint} {reply : Reply}
    (paired : Paired l (ScopedTransport.endpointCall endpoint) q scope a b s t mode)
    (received : (ScopedTransport.viaGrpc (ScopedTransport.endpointCall endpoint)).send scope q.handle q.command a = ⟨.ok reply, b⟩)
    (nonempty : scope.isEmpty = false) :
    ∃ deadline mid response status u,
      (liftM endpoint.deadline : IO Nat) a = .ok deadline mid ∧
      endpoint.callBefore deadline serviceName methodName (encodeRequest q scope) Transport.Grpc.systemResolve mid = .ok response b ∧
      l.runIn mode (encodeRequest q scope) s = .ok (response.message, status) t ∧
      status.code = .ok ∧ response.status.code = .ok ∧ Accepts scope reply q response.message ∧
      (∀ old : Value Request ByteArray, Answered (Accepts scope reply) q old [response.message] response.message) ∧
      Permitted l scope q.handle s u ∧ Agent.Grpc.InterpretedCommand l.worker l.read l.nix q.handle q.command reply u t mode := by
  obtain ⟨u, allowed, interpreted⟩ := paired.interpreted received nonempty
  obtain ⟨response, called, good, checked, _⟩ := viaGrpc_answered (call := ScopedTransport.endpointCall endpoint) (scope := scope)
    (handle := q.handle) (command := q.command) received
  obtain ⟨status, ran, same⟩ := paired response called; obtain ⟨deadline, mid, clock, used⟩ := EIO.bind_ok called
  exact ⟨deadline, mid, response, status, u, clock, used, ran, same.trans good, good,
    checked, fun _ => answered_iff.mpr ⟨rfl, checked⟩, allowed, interpreted⟩

/-- The typed response identifies the callback's request and matching server emission. -/
public theorem Paired.emitted (paired : Paired l call ⟨h, .complete e⟩ scope a b s t)
    (received : (viaGrpc call scope).send h (.complete e) a = ⟨.ok (.completion (.decided result)), b⟩) :
    Emitted l h e scope result s t := (paired.checked received).2

/-- The dispatch was pending at resolution, and its commit precedes the retry's read cut. -/
public def Committed (h : DispatchHandle) (receipt : NativeResult.Receipt h) (cut : Ledger) : Prop :=
  ∃ prior : Ledger, prior.authority.pendingDispatch h.key = some h.dispatch ∧
    let resolved := prior.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded receipt.encode)
    resolved.1 = .committed ∧ Relation.ReflTransGen Step resolved.2 cut

/-- Guard ordering hypothesis for the original commit invocation before retry. -/
public def BeforeRetry (l : Listener) (h : DispatchHandle) (e : Evidence) (scope : String)
    (s t : World) (cut : Ledger) : Prop :=
  ∀ u history v receipt, Permitted l scope h s u →
    Agent.Grpc.InterpretedCompletion l.worker l.read l.nix h e .committed u t →
    l.read h.key u = .ok history v →
    Agent.Grpc.Completion.Fresh l.worker l.nix h e receipt .committed v t → Committed h receipt cut

/-- The first callback captured an exact native receipt and committed it. -/
public def Published (l : Listener) (h : DispatchHandle) (e : Evidence) (scope : String)
    (s t : World) (cut : Ledger) (receipt : NativeResult.Receipt h) : Prop :=
  receipt.result.evidence = e ∧
  (∃ u history v, Permitted l scope h s u ∧
    Agent.Grpc.InterpretedCompletion l.worker l.read l.nix h e .committed u t ∧
    l.read h.key u = .ok history v ∧ Agent.Grpc.Completion.Fresh l.worker l.nix h e receipt .committed v t) ∧
  Committed h receipt cut ∧ cut.read h.key = .terminal (.succeeded receipt.encode)

variable {cut : Ledger}

/-- A successful first commit preserves its exact bytes to the later
read cut. In particular, a concurrent replay cannot be the first commit. -/
public theorem Emitted.published (served : Emitted l h e scope .committed s t) (nonempty : scope.isEmpty = false)
    (codec : Refusal.RoundTrip ⟨h, .complete e⟩ scope) (ordered : BeforeRetry l h e scope s t cut) :
    ∃ receipt, Published l h e scope s t cut receipt := by
  obtain ⟨_, _, ran, good, decoded⟩ := served
  obtain ⟨u, history, v, receipt, permitted, effect, read, captured, eq⟩ := committed_fresh nonempty codec ran good decoded
  have committed := ordered u history v receipt permitted effect read captured
  exact ⟨receipt, eq, ⟨u, history, v, permitted, effect, read, captured⟩,
    committed, retained committed.choose_spec.2.2 (positive_read (.inl committed.choose_spec.2.1))⟩

/-- A successful retry after a committed cut is a historical read of the same canonical bytes. -/
public theorem historical (original : Emitted l h e scope .committed s t)
    (paired : Paired retry call ⟨h, .complete e⟩ scope a b x y)
    (received : (viaGrpc call scope).send h (.complete e) a = ⟨.ok (.completion (.decided result)), b⟩)
    (positive : result = .committed ∨ result = .alreadyCommitted) (nonempty : scope.isEmpty = false)
    (ordered : BeforeRetry l h e scope s t cut) (samePin : l.worker.ledgerIdentity = retry.worker.ledgerIdentity)
    (atRead : ∀ u, Permitted retry scope h x u → ∃ v, retry.read h.key u = .ok (cut.read h.key) v) :
    result = .alreadyCommitted ∧
    ∃ receipt replay u v id response status,
      call serviceName methodName (encodeRequest ⟨h, .complete e⟩ scope) a = .ok response b ∧
      retry.run (encodeRequest ⟨h, .complete e⟩ scope) x = .ok (response.message, status) y ∧
      response.status.code = .ok ∧ status.code = .ok ∧
      Accepts scope (.completion (.decided .alreadyCommitted)) ⟨h, .complete e⟩ response.message ∧
      Published l h e scope s t cut receipt ∧ l.route.read s = .ok (id, some scope) u ∧
      retry.route.read x = .ok (id, some scope) v ∧ Permitted retry scope h x v ∧
      Agent.Grpc.InterpretedCompletion retry.worker retry.read retry.nix h e .alreadyCommitted v y ∧
      retry.read h.key v = .ok (.terminal (.succeeded receipt.encode)) y ∧
      NativeResult.read h receipt.encode = some replay ∧ replay.result.evidence = e ∧ replay.encode = receipt.encode := by
  obtain ⟨receipt, issued⟩ := original.published nonempty (viaGrpc_request received) ordered
  obtain ⟨v, permitted, command, replay, echo, branch⟩ := (paired.emitted received).source nonempty (viaGrpc_request received) positive
  obtain ⟨w, observed⟩ := atRead v permitted; rw [issued.2.2.2] at observed
  rcases branch with ⟨rfl, read, decoded⟩ | ⟨_, _, read, before, _⟩
  · have bytes := Evidenced.Decision.succeeded.inj (Evidenced.Observation.terminal.inj (EST.Out.ok.inj (read.symm.trans observed)).1)
    rw [bytes] at read decoded; obtain ⟨u, _, _, ⟨id, first, pin, _⟩, _⟩ := issued.2.1
    obtain ⟨response, called, ok, checked, _⟩ := viaGrpc_answered received; obtain ⟨status, served, code⟩ := paired response called
    exact ⟨rfl, receipt, replay, u, v, id, response, status, called, served, ok, code.trans ok,
      checked, issued, first, permitted_id (samePin.symm.trans pin) permitted, permitted, command, read, decoded, echo, bytes⟩
  · rw [observed] at read; cases read; rcases before with imp | imp | imp <;> cases imp

/-- Interpret a retained successful decision for one exact dispatch and submitted evidence. -/
public def terminalReply (h : DispatchHandle) (e : Evidence) (bytes : ByteArray)
    (mode : NativeResult.DescriptorMode := .exact) : CompletionReply :=
  match NativeResult.read h bytes mode with
  | none => .unknown
  | some receipt => .decided (if receipt.result.evidence = e then .alreadyCommitted else .conflict)

/-- At a successful terminal read, the interpreter finishes at the read's state. -/
private theorem interpreted_terminal {u v : World} {bytes : ByteArray} {reply : Reply}
    (read : l.read h.key u = .ok (.terminal (.succeeded bytes)) v) :
    Agent.Grpc.InterpretedCommand l.worker l.read l.nix h (.complete e) reply u t mode ↔
      reply = .completion (terminalReply h e bytes mode) ∧ t = v := by
  unfold Agent.Grpc.InterpretedCommand interpret completeEvidenced at *; constructor
  · intro run; change id _; apply Triple.of_ok run
    set_option experimental.vcgen true in vcgen <;> simp_all [terminalReply]
    cases ‹Option (NativeResult.Receipt h mode)› <;> simp_all
  · rintro ⟨rfl, rfl⟩; apply Triple.ok_of
    cases NativeResult.read h bytes mode <;>
      set_option experimental.vcgen true in (vcgen <;> simp_all [terminalReply]; cases ‹Option (NativeResult.Receipt h mode)› <;> simp_all)

/-- Historical replay identifies a valid receipt for this handle and submitted evidence. -/
private theorem terminal_replay_iff {bytes : ByteArray} :
    terminalReply h e bytes mode = .decided .alreadyCommitted ↔
      ∃ receipt, NativeResult.read h bytes mode = some receipt ∧ receipt.result.evidence = e := by
  unfold terminalReply; cases NativeResult.read h bytes mode <;> [simp; (rename_i r; by_cases h : r.result.evidence = e <;> simp [h])]

/-- At a terminal readback, the typed endpoints finish one request and one classified reply. -/
public theorem Paired.terminal_projection {bytes : ByteArray} {reply : Reply}
    (paired : Paired l call ⟨h, .complete e⟩ scope a b s t mode)
    (received : (viaGrpc call scope).send h (.complete e) a = ⟨.ok reply, b⟩)
    (nonempty : scope.isEmpty = false)
    (terminal : ∀ u, Permitted l scope h s u → ∃ v, l.read h.key u = .ok (.terminal (.succeeded bytes)) v) :
    (∃ u, Permitted l scope h s u ∧ l.read h.key u = .ok (.terminal (.succeeded bytes)) t) ∧
    ∀ old : Value Request Reply,
      Answered (fun request response => request = ⟨h, .complete e⟩ ∧ response = .completion (terminalReply h e bytes mode))
        ⟨h, .complete e⟩ old [reply] reply := by
  obtain ⟨u, permitted, run⟩ := paired.interpreted received nonempty
  obtain ⟨v, read⟩ := terminal u permitted; obtain ⟨answer, rfl⟩ := (interpreted_terminal read).mp run
  exact ⟨⟨u, permitted, read⟩, fun _ => answered_iff.mpr ⟨rfl, rfl, answer⟩⟩

local notation "EvidenceLedger" => EvidenceStore UInt64 UInt64 String ByteArray

/-- A reply to this command reports the exact return of the installed resolve call. -/
public def GuardAnswer (store : EvidenceLedger) (h : DispatchHandle) (e : Evidence)
    (bytes : ByteArray) (v t : World) (request : Request) (reply : Reply) : Prop :=
  request = ⟨h, .complete e⟩ ∧ ∃ result, reply = .completion (.decided result) ∧
    store.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) v = .ok result t

variable {store : EvidenceLedger} {v : World} {bytes : ByteArray}

/-- An unchanged echo cannot change the return code or attribute a report to another dispatch. -/
public theorem GuardAnswer.unique {other : DispatchHandle} {changed : Authorized.ResolveResult}
    (first : GuardAnswer store h e bytes v t ⟨h, .complete e⟩ (.completion (.decided result)))
    (second : GuardAnswer store h e bytes v t ⟨other, .complete e⟩ (.completion (.decided changed))) :
    other = h ∧ changed = result := by
  obtain ⟨_, _, eq, called⟩ := first; obtain ⟨same, _, eq', called'⟩ := second
  cases same; cases eq; cases eq'; exact ⟨rfl, (EST.Out.ok.inj (called'.symm.trans called)).1⟩

/-- A recovered commit followed by a paired retry replays the original guard bytes. -/
public theorem Paired.recovered_retry {store : Authority} {g : Grant}
    {proposal : GrantProposal.Call UInt64 UInt64 String} {i j : World} {lookup cut : Ledger} {reply : Reply}
    (recovered : recover store proposal i = .ok (.granted g) j)
    (reachable : Relation.ReflTransGen Step Evidenced.State.empty lookup)
    (reflects : ∀ answer, store.lookupGrantReceipt proposal.key proposal.operation proposal.request i =
      .ok answer j → lookup.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request = answer)
    (uses : l.worker.UsesExecutionAt g.handle store.execution) (codec : Refusal.RoundTrip ⟨g.handle, .complete e⟩ scope)
    (first : ∃ body status, l.runIn mode (encodeRequest ⟨g.handle, .complete e⟩ scope) s = .ok (body, status) t ∧
      status.code = .ok ∧ Accepts scope (.completion (.decided .committed)) ⟨g.handle, .complete e⟩ body)
    (nonempty : scope.isEmpty = false) (pinnedStore : store.lineage.map (·.identity) = l.worker.ledgerIdentity)
    (samePin : l.worker.ledgerIdentity = retry.worker.ledgerIdentity) (sameKey : other.key = g.handle.key)
    (paired : Paired retry call ⟨other, .complete submitted⟩ scope a b x y later)
    (received : (viaGrpc call scope).send other (.complete submitted) a = ⟨.ok reply, b⟩)
    (aligned : ∀ (receipt : NativeResult.Receipt g.handle mode) v u,
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded receipt.encode) v = .ok .committed t →
      Permitted retry scope other x u →
      ∃ before : Ledger,
        let guard := before.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded receipt.encode)
        Relation.ReflTransGen Step lookup before ∧ guard.1 = .committed ∧ Relation.ReflTransGen Step guard.2 cut ∧
        ∃ z, retry.read g.handle.key u = .ok (cut.read g.handle.key) z) :
    ∃ receipt : NativeResult.Receipt g.handle mode, ∃ id p v u,
      store.lineage.map (·.identity) = some id ∧ l.route.read s = .ok (id, some scope) p ∧ retry.route.read x = .ok (id, some scope) u ∧
      (∃ history w, l.read g.handle.key p = .ok history w ∧ Agent.Grpc.Completion.Fresh l.worker l.nix g.handle e receipt .committed w t) ∧
      receipt.result.evidence = e ∧
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded receipt.encode) v = .ok .committed t ∧
      cut.authority.grant proposal.key proposal.operation proposal.request = (.recorded (.granted g.handle.dispatch.assignment), cut.authority) ∧
      (∀ (replacement : Authority) m n,
        replacement.lookupGrantReceipt proposal.key proposal.operation proposal.request m =
          .ok (cut.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request) n →
        recover replacement proposal m = .ok (.granted g) n) ∧
      completed cut g.handle.key = some (.completed g.handle (.succeeded receipt.encode)) ∧
      cut.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded receipt.encode) = (.alreadyCommitted, cut) ∧
      retry.read other.key u = .ok (.terminal (.succeeded receipt.encode)) y ∧
      ∀ old : Value Request Reply, Answered (fun request response => request = ⟨other, .complete submitted⟩ ∧
          response = .completion (terminalReply other submitted receipt.encode later)) ⟨other, .complete submitted⟩ old [reply] reply := by
  obtain ⟨⟨_, _, record, pending, prior⟩, replay⟩ := recovered_issue recovered reflects (grants reachable)
  obtain ⟨_, _, ran, ok, checked⟩ := first
  obtain ⟨p, initial, w, receipt, ⟨id, original, pin, _⟩, _, seen, captured, echo⟩ := committed_fresh nonempty codec ran ok checked
  have capture := captured; obtain ⟨_, _, _, v, _, _, _, _, guard⟩ := captured; have resolved := guard.call_at uses
  obtain ⟨u, permitted, interpreted⟩ := paired.interpreted received nonempty
  obtain ⟨before, path, decision, suffix, _, read⟩ := aligned receipt v u resolved permitted
  obtain ⟨phase, terminal, unchanged⟩ := confirmed_from_grant pending (prior.trans (grants path)) (.inl decision) suffix
  have history := (path.tail (.resolve before g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded receipt.encode))).trans suffix
  rw [terminal, ← sameKey] at read; obtain ⟨answer, rfl⟩ := (interpreted_terminal read).mp interpreted
  have laterLookup := cut.authority.lookupGrantReceipt_recorded _ _ _ _ (GrantRecovery.State.records_survive_steps (prior.trans (grants history)) record)
  exact ⟨receipt, id, p, v, u, pinnedStore.trans pin, original, permitted_id (samePin.symm.trans pin) permitted,
    ⟨initial, w, seen, capture⟩, echo, resolved, replay _ (grants history), fun _ _ _ obs => by
      rw [laterLookup] at obs; obtain ⟨_, _, handle⟩ := (recover_iff ..).mp recovered; exact (recover_iff ..).mpr ⟨_, obs, by rw [handle]⟩,
    phase, unchanged, read, fun _ => answered_iff.mpr ⟨rfl, rfl, answer⟩⟩

/-- Witness the four-step caller trace across a transport cut and retry. -/
private theorem caller_retry_witness {Request Reply : Type _} {q : Request}
    {accepts : Reply → Prop} {reply : Reply} (h : accepts reply) :
    (Hydra.Protocol.AuthorityCall.caller q accepts).MTr .ready [.call q, .cut q, .call q, .response q reply] (.answered reply) :=
  .stepL ⟨.request, rfl⟩ (.stepL ⟨.transportCut, rfl⟩ (.stepL ⟨.retry, rfl⟩ (.stepL ⟨.response reply h, rfl⟩ .refl)))

/-- Monitor captured a response before attributing the hidden Start to a listener. -/
public def MonitoredStart (l : Listener) (call : Call) (h : DispatchHandle) (scope : String)
    (why : IO.Error) (captured : IO.Ref (Option _root_.Grpc.CallResult)) (a c s t : World) : Prop :=
  ∃ b response d f, Paired l call ⟨h, .start⟩ scope a b s t .named ∧
    call serviceName methodName (encodeRequest ⟨h, .start⟩ scope) a = .ok response b ∧
    (captured.set (some response) : IO Unit) b = .ok () c ∧ (captured.get : BaseIO _) c = ⟨some response, d⟩ ∧
    (captured.get >>= fun
      | some value => (viaGrpc (fun _ _ _ => pure value) scope).send h .start
      | none => pure (.error (.unobserved why))) c = ⟨.ok (.start .started), f⟩

/-- Both clients fail identically; only the second has a paired monitored emission. -/
public def StartCuts (call : Call) (h : DispatchHandle) (scope : String) (why : IO.Error)
    (captured : IO.Ref (Option _root_.Grpc.CallResult)) (a c : World) : Prop :=
  let interrupted := viaGrpc (fun service method bytes => do captured.set (some (← call service method bytes)); throw why) scope
  (viaGrpc (fun _ _ _ => throw why) scope).send h .start a = ⟨.error (.unobserved why), a⟩ ∧
    interrupted.send h .start a = ⟨.error (.unobserved why), c⟩

/-- Invert the masked named Start through the scoped method and its interpreter. -/
public theorem MonitoredStart.started {why captured c}
    (seen : MonitoredStart l call h scope why captured a c s t) (nonempty : scope.isEmpty = false) :
    StartCuts call h scope why captured a c ∧ ∃ u, Permitted l scope h s u ∧ l.worker.start h u = .ok .started t := by
  obtain ⟨_, _, _, _, paired, returned, recorded, retained, monitor⟩ := seen
  simp only [BaseIO.bind_eq, retained] at monitor
  have valid := viaGrpc_validRequest monitor; have codec := viaGrpc_request monitor
  obtain ⟨result, read, ok, accepted, _⟩ := viaGrpc_answered monitor
  obtain ⟨hres, rfl⟩ := EIO.pure_ok (show (pure _ : IO _) _ = .ok result _ from read); cases hres
  obtain ⟨status, ran, same⟩ := paired _ returned
  obtain ⟨u, allowed, command⟩ := emitted_interpreted nonempty codec ran (same.trans ok) accepted
  have lost : (viaGrpc (fun service method bytes => do captured.set (some (← call service method bytes)); throw why) scope).send h .start a =
      ⟨.error (.unobserved why), c⟩ :=
    viaGrpc_of_call_error valid (Triple.error_of (by set_option experimental.vcgen true in vcgen <;> simp_all [ST.Ref.set_IO_eq, BaseIO.toIO_eq_ok]))
  exact ⟨⟨viaGrpc_of_call_error valid (EIO.throw_eq why _), lost⟩, u, allowed, command.start (nix := l.nix) (read := l.read)⟩

/-- An exact retry after the masked response checks its own route against the active cache. -/
public theorem MonitoredStart.retried {why captured c} {again : Call} {z : World} {result : WorkerExecution.StartResult}
    (seen : MonitoredStart l call h scope why captured a c s t) (nonempty : scope.isEmpty = false)
    (paired : Paired retry again ⟨h, .start⟩ scope c z x y .named)
    (heard : (viaGrpc again scope).send h .start c = ⟨.ok (.start result), z⟩) :
    let q : Request := ⟨h, .start⟩
    StartCuts call h scope why captured a c ∧
    (Hydra.Protocol.AuthorityCall.caller q (fun answer => (viaGrpc again scope).send h .start c = ⟨.ok answer, z⟩)).MTr .ready
        [.call q, .cut q, .call q, .response q (.start result)] (.answered (.start result)) ∧
    ∃ u v, Permitted l scope h s u ∧ l.worker.start h u = .ok .started t ∧
      Permitted retry scope h x v ∧ retry.worker.start h v = .ok result y ∧
      ∀ present, retry.worker.StartRead h v .active → retry.worker.StartAction h v present →
        result = if present then .existing else .unavailable := by
  obtain ⟨cuts, u, first, started⟩ := seen.started nonempty; obtain ⟨v, later, command⟩ := paired.interpreted heard nonempty
  refine ⟨cuts, caller_retry_witness heard, u, v, first, started, later, command.start (nix := retry.nix) (read := retry.read),
    fun _ => ExecutionAuthority.Worker.active_retry (command.start (nix := retry.nix) (read := retry.read))⟩

open Hydra.Transport.Grpc (oneRequest oneRequest_ok)
open Hydra.Transport.Grpc.Routes (lookup requestPath)
/-- The final server dispatches Control through this listener's singleton check. -/
public def Listener.Mounted (l : Listener) (mode : NativeResult.DescriptorMode) (server : _root_.Grpc.Server) : Prop :=
  lookup server "/hydra.worker.v1.RealizationWorker/Control" = some (.clientStream (oneRequest (l.runIn mode)))

/-- Direct workers install health and optional footprint probes before Control. -/
public theorem Listener.direct (l : Listener) :
    let base := Agent.Grpc.Routes.base l.probes l.probeClaimant l.probeScope l.scalar l.batch
    l.Mounted .exact (Agent.Grpc.registerEvidenced base l.worker l.read l.nix l.allowed (some l.route)) := by
  unfold Mounted runIn; cases l.probes <;> rfl

/-- The managed warm worker adds instance checks and admission readback after Control. -/
public theorem Listener.warm (l : Listener) (actor : WorkerInstance) {route : NamedAuthority.Route}
    (admission : NamedAuthority.ManagedAdmission.At route) :
    let base := _root_.Grpc.Health.register _root_.Grpc.Server.empty
    let control := Agent.Grpc.registerEvidenced base l.worker l.read l.nix l.allowed (some l.route) .named
    let checked := Agent.Grpc.RouteCheck.registerInstance control l.worker.ledgerIdentity l.route actor
    l.Mounted .named (NamedAuthority.ManagedAdmission.Grpc.register checked {admission with claim := fun _ _ _ => pure .refused}) := by
  unfold Mounted runIn; cases l.probes <;> rfl

/-- Invert the successful half-close at the final table and relate a client return to it. -/
public theorem Listener.Mounted.callback {server : _root_.Grpc.Server} {stream : UInt32}
    {headers : Array Hpack.HeaderField} {wire : ByteArray} {response : H2.StreamResponse}
    (mounted : l.Mounted mode server) (path : requestPath headers = "/hydra.worker.v1.RealizationWorker/Control")
    (ran : server.handlerFor none false stream headers wire true false s = .ok response t)
    (ok : response.trailers = _root_.Grpc.Metadata.statusHeaders .ok) :
    ∃ input output status entered exited reqAlg respAlg,
      _root_.Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray wire) true reqAlg server.maxMsgSize s = .ok (.ok #[input]) entered ∧
      l.runIn mode input entered = .ok (output, status) exited ∧ status.code = .ok ∧
      _root_.Grpc.Message.encodeIO output respAlg exited = .ok response.body t ∧ response.finished = true ∧
      ∀ (q : Request) scope (call : Call) (result : _root_.Grpc.CallResult) a b,
        call serviceName methodName (encodeRequest q scope) a = .ok result b →
        input = encodeRequest q scope → output = result.message → result.status.code = .ok →
        Paired l call q scope a b entered exited mode := by
  obtain ⟨_, output, status, _, _, _, _, decoded, handled, good, encoded, finished⟩ := Transport.Grpc.Routes.callback path mounted ran ok
  obtain ⟨input, rfl, dispatched⟩ := oneRequest_ok handled good
  exact ⟨_, _, _, _, _, _, _, decoded, dispatched, good, encoded, finished, fun q scope call result a b returned sent received success actual observed => by
    cases returned.symm.trans observed; exact ⟨status, by rw [← sent, ← received]; exact dispatched, good.trans success.symm⟩⟩

namespace Unavailable

/-- Replace the final response at an HTTP/2 peer with trailers-only unavailable. -/
public def peer (server : _root_.Grpc.Server) (forward : Bool) (record : H2.StreamResponse → IO Unit) : H2.StreamHandler :=
  fun stream headers wire closed sent => do
    unless closed do return { finished := false }
    if forward then
      let original ← server.handlerFor none false stream headers wire true sent
      record original
    return { headers := _root_.Grpc.Metadata.trailersOnly (.unavailable "completion interrupted") }

/-- On the intercepted stream the caller receives an unavailable status. -/
public theorem unobserved {response : _root_.Grpc.CallResult}
    (valid : Agent.Grpc.validRequest ⟨h, .complete e⟩ scope = true)
    (called : call serviceName methodName (encodeRequest ⟨h, .complete e⟩ scope) a = .ok response b)
    (status : response.status.code = .unavailable) :
    (viaGrpc call scope).send h (.complete e) a =
      ⟨.error (.unobserved (IO.userError s!"gRPC worker call failed: {response.status.message}")), b⟩ := by
  have := Client.viaGrpc_of_call_status valid called (by rw [status]; intro h; cases h)
  simpa [Hydra.Controller.WorkerDispatch.failure, status] using this

/-- Before dispatch, neither the mounted handler nor recorder runs. -/
public theorem before (server : _root_.Grpc.Server) (record : H2.StreamResponse → IO Unit)
    (stream : UInt32) (headers : Array Hpack.HeaderField) (wire : ByteArray) :
    peer server false record stream headers wire true false s =
      .ok { headers := _root_.Grpc.Metadata.trailersOnly (.unavailable "completion interrupted") } s := by
  unfold peer; simp only [↓reduceIte, Bool.false_eq_true]; exact EIO.pure_eq _ s

/-- At the later cut the same wire response follows a recorded original emission. -/
public theorem after {server : _root_.Grpc.Server} {stream : UInt32} {wire : ByteArray}
    {headers : Array Hpack.HeaderField} {record : H2.StreamResponse → IO Unit} {outer : H2.StreamResponse}
    (mounted : l.Mounted mode server) (path : Transport.Grpc.Routes.requestPath headers = "/hydra.worker.v1.RealizationWorker/Control")
    (served : peer server true record stream headers wire true false s = .ok outer t)
    (checked : ∀ response u, server.handlerFor none false stream headers wire true false s = .ok response u →
      record response u = .ok () t → response.trailers = _root_.Grpc.Metadata.statusHeaders .ok ∧
      ∀ input output entered exited reqAlg respAlg status,
        _root_.Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray wire) true reqAlg server.maxMsgSize s = .ok (.ok #[input]) entered →
        l.runIn mode input entered = .ok (output, status) exited → status.code = .ok →
        _root_.Grpc.Message.encodeIO output respAlg exited = .ok response.body u →
        input = encodeRequest ⟨h, .complete e⟩ scope ∧ Accepts scope (.completion (.decided .committed)) ⟨h, .complete e⟩ output) :
    outer = { headers := _root_.Grpc.Metadata.trailersOnly (.unavailable "completion interrupted") } ∧
    ∃ entered exited body status,
      l.runIn mode (encodeRequest ⟨h, .complete e⟩ scope) entered = .ok (body, status) exited ∧
      status.code = .ok ∧ Accepts scope (.completion (.decided .committed)) ⟨h, .complete e⟩ body := by
  change id _; apply Triple.of_ok served; unfold peer; set_option experimental.vcgen true in vcgen; subst_vars; cases ‹Unit›
  obtain ⟨ok, matchCodec⟩ := checked _ _ ‹server.handlerFor none false stream headers wire true false s = .ok _ _› ‹record _ _ = .ok () _›
  obtain ⟨_, output, status, entered, exited, _, _, decoded, original, good, encoded, _⟩ := mounted.callback path ‹_› ok
  obtain ⟨rfl, recognized⟩ := matchCodec _ _ _ _ _ _ _ decoded original good encoded
  exact ⟨rfl, entered, exited, output, status, original, good, recognized⟩

/-- An unavailable status cannot pair with the intercepted commit; a paired retry replays it. -/
public theorem recovered {store : Authority} {g : Grant}
    {proposal : GrantProposal.Call UInt64 UInt64 String} {i j : World} {lookup cut : Ledger} {again : Call} {m n : World}
    {response : _root_.Grpc.CallResult} {reply : Reply}
    (called : call serviceName methodName (encodeRequest ⟨g.handle, .complete e⟩ scope) a = .ok response b)
    (unavailable : response.status.code = .unavailable) (recovered : recover store proposal i = .ok (.granted g) j)
    (reachable : Relation.ReflTransGen Step Evidenced.State.empty lookup)
    (reflects : ∀ answer, store.lookupGrantReceipt proposal.key proposal.operation proposal.request i =
      .ok answer j → lookup.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request = answer)
    (uses : l.worker.UsesExecutionAt g.handle store.execution) (codec : Refusal.RoundTrip ⟨g.handle, .complete e⟩ scope)
    (first : ∃ body status, l.runIn mode (encodeRequest ⟨g.handle, .complete e⟩ scope) s = .ok (body, status) t ∧
      status.code = .ok ∧ Accepts scope (.completion (.decided .committed)) ⟨g.handle, .complete e⟩ body)
    (nonempty : scope.isEmpty = false) (pinnedStore : store.lineage.map (·.identity) = l.worker.ledgerIdentity)
    (samePin : l.worker.ledgerIdentity = retry.worker.ledgerIdentity) (paired : Paired retry again ⟨g.handle, .complete e⟩ scope m n x y later)
    (received : (viaGrpc again scope).send g.handle (.complete e) m = ⟨.ok reply, n⟩)
    (aligned : ∀ (receipt : NativeResult.Receipt g.handle mode) v u,
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded receipt.encode) v = .ok .committed t →
      Permitted retry scope g.handle x u →
      ∃ before : Ledger,
        let guard := before.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded receipt.encode)
        Relation.ReflTransGen Step lookup before ∧ guard.1 = .committed ∧ Relation.ReflTransGen Step guard.2 cut ∧
        ∃ z, retry.read g.handle.key u = .ok (cut.read g.handle.key) z) :
    let q : Request := ⟨g.handle, .complete e⟩
    (viaGrpc call scope).send g.handle (.complete e) a =
      ⟨.error (.unobserved (IO.userError s!"gRPC worker call failed: {response.status.message}")), b⟩ ∧
    ¬ Paired l call q scope a b s t mode ∧
    (∀ (replacement : Authority) p r,
      replacement.lookupGrantReceipt proposal.key proposal.operation proposal.request p =
        .ok (cut.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request) r →
      recover replacement proposal p = .ok (.granted g) r) ∧
    ∃ receipt : NativeResult.Receipt g.handle mode, ∃ v u,
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded receipt.encode) v = .ok .committed t ∧
      completed cut g.handle.key = some (.completed g.handle (.succeeded receipt.encode)) ∧
      retry.read g.handle.key u = .ok (.terminal (.succeeded receipt.encode)) y ∧
      (Hydra.Protocol.AuthorityCall.caller q (fun answer => (viaGrpc again scope).send q.handle q.command m = ⟨.ok answer, n⟩ ∧
        answer = .completion (terminalReply g.handle e receipt.encode later))).MTr .ready [.call q, .cut q, .call q, .response q reply] (.answered reply) := by
  have notPaired : ¬ Paired l call ⟨g.handle, .complete e⟩ scope a b s t mode := fun proposed => by
    obtain ⟨_, ran, same⟩ := proposed response called; obtain ⟨_, _, served, ok, _⟩ := first
    cases ran.symm.trans served; rw [ok, unavailable] at same; contradiction
  obtain ⟨receipt, _, _, v, u, _, _, _, _, _, guard, _, lookupAgain, done, _, read, projected⟩ :=
    Paired.recovered_retry recovered reachable reflects uses codec first nonempty pinnedStore samePin rfl paired received aligned
  exact ⟨unobserved (viaGrpc_validRequest received) called unavailable, notPaired, lookupAgain, receipt, v, u, guard, done, read,
    caller_retry_witness ⟨received, (answered_iff.mp (projected (.request ⟨g.handle, .complete e⟩))).2.2⟩⟩

end Unavailable
end Hydra.Controller.WorkerDispatch.Client.Completion

namespace Hydra.Controller.WorkerDispatch.Client.Replacement
open Hydra.Agent Hydra.Completion Hydra.WP
open Hydra.Agent.Control (DispatchHandle Evidence Reply Command Snapshot)
open Hydra.Controller.WorkerDispatch.Client.Completion (Listener Paired Permitted)
open Hydra.Agent.Grpc (encodeRequest)
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult
variable {l : Listener} {h : DispatchHandle} {scope : String} {call : Call}
  {s t a b : World} {snap : Snapshot} {accept : Evidence → IO Bool} {e : Evidence} {result : Authorized.ResolveResult}

/-- A checked response at the first listener (delivery not required). -/
public def Started (l : Listener) (h : DispatchHandle) (scope : String) (s t : World) : Prop :=
  Refusal.RoundTrip ⟨h, .start⟩ scope ∧
  ∃ body status, l.run (encodeRequest ⟨h, .start⟩ scope) s = .ok (body, status) t ∧
    status.code = .ok ∧ Accepts scope (.start .started) ⟨h, .start⟩ body

private theorem started (first : Started l h scope s t) (live : scope.isEmpty = false) :
    ∃ u, Permitted l scope h s u ∧ l.worker.start h u = .ok .started t :=
  let ⟨codec, _, _, ran, ok, checked⟩ := first
  let ⟨u, allowed, command⟩ := Completion.emitted_interpreted live codec ran ok checked
  ⟨u, allowed, command.start⟩

/-- Recovery controller's adjacent calls and acceptance of the exact output. -/
public def Calls (client : Client) (h : DispatchHandle) (accept : Evidence → IO Bool)
    (snap : Snapshot) (e : Evidence) (result : Authorized.ResolveResult) (s b o r t : World) : Prop :=
  snap.localReply = some (.ok e) ∧ Sent client h .bind (.binding .bound) s b ∧
  Sent client h .observe (.observation (some snap)) b o ∧ accept e o = .ok true r ∧
  Sent client h (.complete e) (.completion (.decided result)) r t

/-- Recover the adjacent call suffix from the replacement controller return. -/
public theorem calls {client : Client} {grant : Grant}
    (ok : client.advance grant accept s = .ok (.ok (.observed (some snap) none (some (.decided result)))) t) :
    ∃ e b o r, Calls client grant.handle accept snap e result s b o r t := by
  obtain ⟨b, _, o, bound, ⟨_, rfl⟩, seen, proposed⟩ := advance_observed ok
  unfold Proposal at proposed; split at proposed
  · obtain ⟨r, accepted, sent⟩ := proposed; exact ⟨_, b, o, r, ‹_›, bound, seen, accepted, sent⟩
  · cases proposed.1

private theorem received {cmd : Command} {reply : Reply} (sent : Sent (viaGrpc call scope) h cmd reply a b) :
    (viaGrpc call scope).send h cmd a = ⟨.ok reply, b⟩ := Hydra.WP.BaseIO.toIO_eq_ok.mp sent

/-- Attribute each exchange after Start in order, with cache continuity and a final terminal read. -/
public def Linked (l : Listener) (call : Call) (h : DispatchHandle) (scope : String)
    (e : Evidence) (bytes : ByteArray) (x y s b o r t : World) : Prop :=
  ∃ i j k m n z,
    Paired l call ⟨h, .bind⟩ scope s b i j ∧ Paired l call ⟨h, .observe⟩ scope b o k m ∧
    Paired l call ⟨h, .complete e⟩ scope r t n z ∧
    ∀ u v w q, Permitted l scope h x u → Permitted l scope h i v → Permitted l scope h k w → Permitted l scope h n q →
      l.worker.Carries h u y w true ∧
      (∀ inserted phase seen, l.worker.Attachment h v j inserted phase → l.worker.observe h w = .ok (some seen) m → phase = seen.phase) ∧
      ∃ endRead, l.read h.key q = .ok (.terminal (.succeeded bytes)) endRead

open Hydra.Protocol.WorkerControl hiding Command Evidence

variable {history : String} {bytes : ByteArray}

private theorem replay {reply : Authorized.ResolveResult}
    (positive : reply = .committed ∨ reply = .alreadyCommitted) (terminal : Completion.terminalReply h e bytes = .decided reply) :
    reply = .alreadyCommitted ∧
    ∃ receipt, NativeResult.read h bytes = some receipt ∧ receipt.result.evidence = e ∧ receipt.encode = bytes := by
  rcases positive with rfl | rfl
  · unfold Completion.terminalReply at terminal; repeat' (split at terminal <;> try cases terminal)
  · obtain ⟨receipt, decoded, same⟩ := Completion.terminal_replay_iff.mp terminal
    exact ⟨rfl, receipt, decoded, same, Agent.Grpc.Completion.read_encode decoded⟩

/-- Work selected by the original proposal and supplied by the historical receipt. -/
public def Selected (descriptor : String) (e : Evidence) (result : NativeResult.Result) : Prop :=
  ∃ expected, LaunchDescriptor.decode descriptor = .ok expected ∧
    expected.derivationPath = e.derivationPath ∧ expected.outputName = e.outputName ∧
    expected.targetStore = some result.targetStore ∧ expected.storeDir = some result.storeDir ∧
    expected.originStore.isSome ∧ ∀ path, expected.outputPath = some path → path = e.outputPath

private theorem selected {receipt : NativeResult.Receipt h} {descriptor : String}
    (same : h.dispatch.descriptor = descriptor) (echo : receipt.result.evidence = e) :
    Selected descriptor e receipt.result := by
  subst descriptor e; have valid := receipt.accepted; unfold NativeResult.accepts at valid
  cases decoded : LaunchDescriptor.decode h.dispatch.descriptor <;> simp [decoded, Except.toOption] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨drv, name⟩, target⟩, dir⟩, origin⟩, agrees⟩, _⟩, _⟩ := valid
  exact ⟨_, decoded, drv, name, target, dir, origin, fun _ known => by rw [known, Option.all_some, beq_iff_eq] at agrees; exact agrees⟩

/-- A replacement recovering a grant without another Start replays the stored success. -/
public theorem after_recovery {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {proposal : GrantProposal.Call UInt64 UInt64 String} {grant : Grant} {lineage : LedgerLineage} {x y : World}
    (pinned : store.lineage = some lineage) (same : l.worker.ledgerIdentity = some lineage.identity)
    (live : scope.isEmpty = false) (journal : l.worker.Journaled) (first : Started l grant.handle scope x y)
    (won : recover store proposal a = .ok (.granted grant) s)
    (ok : (viaGrpc call scope).advance grant accept s = .ok (.ok (.observed (some snap) none (some (.decided result)))) t)
    (positive : result = .committed ∨ result = .alreadyCommitted)
    (linked : ∀ e b o r, Calls (viaGrpc call scope) grant.handle accept snap e result s b o r t →
      Linked l call grant.handle scope e bytes x y s b o r t)
    (verified : Scoped.Origin → Prop) :
    let h := grant.handle
    let origin := (lineage.identity, h)
    l.worker.ledgerIdentity = store.lineage.map (·.identity) ∧
    store.lookupGrantReceipt proposal.key proposal.operation proposal.request a = .ok (some (.recorded (.granted h.dispatch.assignment))) s ∧
    h = ⟨proposal.key, ⟨proposal.operation, proposal.request.claimant, h.dispatch.assignment, proposal.request.descriptor⟩⟩ ∧
    l.route.claimant = proposal.request.claimant ∧ l.allowed proposal.request.descriptor = true ∧
    snap.phase = .active ∧ result = .alreadyCommitted ∧
    ∃ e b o r i j k m n z u v w q inserted bundle, ∃ (receipt : NativeResult.Receipt h),
      Calls (viaGrpc call scope) h accept snap e result s b o r t ∧
      Paired l call ⟨h, .bind⟩ scope s b i j ∧ Paired l call ⟨h, .observe⟩ scope b o k m ∧ Paired l call ⟨h, .complete e⟩ scope r t n z ∧
      l.route.read x = .ok (lineage.identity, some scope) u ∧ l.route.read i = .ok (lineage.identity, some scope) v ∧
      l.route.read k = .ok (lineage.identity, some scope) w ∧ l.route.read n = .ok (lineage.identity, some scope) q ∧
      l.worker.start h u = .ok .started y ∧ l.worker.StartRead h u .pending ∧
      l.worker.bind h v = .ok .bound j ∧ l.worker.Attachment h v j inserted .active ∧
      l.worker.observe h w = .ok (some ⟨.active, some (.ok bundle)⟩) m ∧ l.worker.Origin h bundle u y w m ∧
      bundle.derivationPath = e.derivationPath ∧ bundle.outputs.toList = [(e.outputName, e.outputPath)] ∧
      l.read h.key q = .ok (.terminal (.succeeded bytes)) z ∧
      NativeResult.read h bytes = some receipt ∧ receipt.result.evidence = e ∧ receipt.encode = bytes ∧
      Selected proposal.request.descriptor e receipt.result ∧
      let commands : List Command := [.start, .bind, .observe, .complete e]
      Trace (verified origin) .pending commands .active ∧
      ∃ events finish,
        Exchange.network.MTr (Exchange.initial verified origin origin .pending commands) events finish ∧
        Exchange.completed origin .active finish ∧ Exchange.reports verified origin .pending commands events .active := by
  obtain ⟨_, lookup, handle⟩ := (recover_iff ..).mp won; obtain ⟨u, initial, launched⟩ := started first live
  obtain ⟨_, _, _, handed⟩ := ExecutionAuthority.Worker.start_handoff launched journal; obtain ⟨e, b, o, r, clientCalls⟩ := calls ok
  obtain ⟨i, j, k, m, n, z, bindPair, observePair, completePair, continuity⟩ := linked e b o r clientCalls
  have trace := clientCalls; obtain ⟨localReply, bound, observed, _, sent⟩ := clientCalls
  obtain ⟨v, bindRoute, bind⟩ := bindPair.interpreted (received bound) live
  obtain ⟨w, observeRoute, observe⟩ := observePair.interpreted (received observed) live
  obtain ⟨q, completeRoute, complete⟩ := completePair.interpreted (received sent) live
  obtain ⟨keep, agree, _, terminal⟩ := continuity u v w q initial bindRoute observeRoute completeRoute
  obtain ⟨reply, rfl⟩ := (Completion.interpreted_terminal terminal).mp complete
  obtain ⟨already, receipt, decoded, exactReply, encoded⟩ := replay positive (Control.Reply.completion.inj reply.symm)
  obtain ⟨inserted, attached, attachment⟩ := ExecutionAuthority.Worker.bind_attachment bind.bind
  obtain ⟨⟨_, action⟩, read, samePhase, evidence⟩ := Agent.Grpc.interpreted_observation observe.observation
  cases (agree _ _ _ attachment read : attached = _)
  rcases action with _ | (_ | bundle) <;> try (simp [localReply] at evidence; done)
  obtain ⟨_, named, echoed⟩ := evidence; rw [localReply] at echoed; cases echoed
  obtain ⟨active, origin⟩ := ExecutionAuthority.Worker.start_origin launched journal keep read
  obtain rfl := active rfl; obtain ⟨drv, outputs⟩ := NativeResult.evidenceOf_exact named
  have checked := initial; obtain ⟨_, _, _, claimant, descriptor⟩ := initial; rw [handle] at claimant descriptor
  have progTrace : Trace (verified (lineage.identity, grant.handle)) .pending [.start, .bind, .observe, .complete e] .active :=
    .cons (.started .pending) (.cons (.rebound .active (by decide)) (.cons (.observed _) (.cons (.completed .active e) (.nil .active))))
  exact ⟨by rw [pinned]; exact same, by rw [handle]; exact lookup, by rw [handle], claimant, descriptor, samePhase.symm, already,
    e, b, o, r, i, j, k, m, n, _, u, v, w, q, inserted, bundle, receipt, trace, bindPair, observePair, completePair,
    Completion.permitted_id same checked, Completion.permitted_id same bindRoute, Completion.permitted_id same observeRoute, Completion.permitted_id same completeRoute,
    launched, handed.pending, bind.bind, attachment, read, origin, drv, outputs, terminal, decoded, exactReply, encoded, selected (by rw [handle]) exactReply, progTrace, Exchange.realizes progTrace⟩

open Hydra.Agent.ExecutionAuthority
open Hydra.Agent.ExecutionAuthority.CompletionHistory (Ledger retained positive_read)
local notation "Image" => ExecutionAuthority.Worker.CacheImage Store.Realization.Bundle
/-- One occurrence in the ordered log of a listener, dispatch and activation. -/
public structure Invocation where
  /-- Operation submitted for this dispatch. -/
  command : Command
  /-- Checked response emitted by the listener. -/
  reply : Reply
  /-- Listener state at entry to the handler. -/
  input : World
  /-- Listener state when the handler returns. -/
  output : World
  /-- Whether the controller received this response. -/
  delivered : Bool

/-- Only responses heard by a controller. -/
public def Invocation.heard (visit : Invocation) : Option Reply :=
  if visit.delivered then some visit.reply else none

/-- An intervening positive Bind or Observe against the supplied image. -/
public def Probe (l : Listener) (scope : String) (h : DispatchHandle) (image : Image) (visit : Invocation) : Prop :=
  let request : Agent.Grpc.Request := ⟨h, visit.command⟩
  Refusal.RoundTrip request scope ∧
  (∃ body status, l.run (encodeRequest request scope) visit.input = .ok (body, status) visit.output ∧
    status.code = .ok ∧ Accepts scope visit.reply request body) ∧
  ((visit.command = .bind ∧ visit.reply = .binding .bound ∧ ∀ u, Permitted l scope h visit.input u → l.worker.BindInput u image) ∨
    (visit.command = .observe ∧ (∃ snap, visit.reply = .observation (some snap)) ∧
      ∀ u, Permitted l scope h visit.input u → l.worker.ObserveInput u image))

/-- Ordered handler slice from Start to the replacement's terminal read, sharing Start's image. -/
public def Ordered (l : Listener) (call : Call) (h : DispatchHandle) (scope : String)
    (snap : Snapshot) (e : Evidence) (result : Authorized.ResolveResult)
    (receipt : NativeResult.Receipt h) (cut : Ledger) (log : List Invocation) (x y s b o r t : World) : Prop :=
  Completion.Committed h receipt cut ∧
  ∃ image retries heard i j k m n z,
    log = ⟨.start, .start .started, x, y, heard⟩ :: retries ++
      [⟨.bind, .binding .bound, i, j, true⟩, ⟨.observe, .observation (some snap), k, m, true⟩,
       ⟨.complete e, .completion (.decided result), n, z, true⟩] ∧
    (∀ visit ∈ retries, Probe l scope h image visit) ∧
    Paired l call ⟨h, .bind⟩ scope s b i j ∧ Paired l call ⟨h, .observe⟩ scope b o k m ∧
    Paired l call ⟨h, .complete e⟩ scope r t n z ∧
    (∀ u, Permitted l scope h x u → l.worker.Posted h u y image) ∧
    (∀ v, Permitted l scope h i v → l.worker.BindInput v image) ∧
    (∀ w, Permitted l scope h k w → l.worker.ObserveInput w image) ∧
    (∀ q, Permitted l scope h n q → ∃ endRead, l.read h.key q = .ok (cut.read h.key) endRead)

variable {x y o r : World} {receipt : NativeResult.Receipt h} {cut : Ledger} {log : List Invocation}

/-- The raw read and write images discharge both continuity premises of replacement recovery. -/
public theorem Ordered.linked (ordered : Ordered l call h scope snap e result receipt cut log x y s b o r t)
    (first : Started l h scope x y) (live : scope.isEmpty = false) (journal : l.worker.Journaled) :
    Linked l call h scope e receipt.encode x y s b o r t := by
  obtain ⟨⟨_, _, committed, suffix⟩, _, _, _, i, j, k, m, n, z, _, _, bind, observe, complete, post, bindAt, observeAt, decision⟩ := ordered
  refine ⟨i, j, k, m, n, z, bind, observe, complete, fun u v w q startR bindR obsR compR => ?_⟩
  obtain ⟨_, ⟨_, read, _⟩, start⟩ := started first live; have ⟨_, other, _⟩ := startR; cases (EST.Out.ok.inj (read.symm.trans other)).2
  have write := post u startR; have sample := observeAt w obsR; obtain ⟨endRead, answer⟩ := decision q compR
  rw [retained suffix (positive_read (.inl committed))] at answer
  exact ⟨write.carries sample, fun _ _ _ attached seen => (write.rebound start journal (bindAt v bindR) attached).2.trans (write.observed start journal sample seen).symm, endRead, answer⟩

private theorem Probe.step {visit : Invocation} {image : Image} {u : World}
    (probe : Probe l scope h image visit) (live : scope.isEmpty = false)
    (journal : l.worker.Journaled) (pin : l.worker.ledgerIdentity = some history)
    (write : l.worker.Posted h u y image) (start : l.worker.start h u = .ok .started y) (verified : Prop) :
    (∃ v, l.route.read visit.input = .ok (history, some scope) v) ∧ Step verified .active visit.command .active ∧
    ∀ snapshot, visit.reply = .observation (some snapshot) → snapshot.phase = .active := by
  obtain ⟨command, reply, a, b, heard⟩ := visit; obtain ⟨codec, ⟨_, _, run, ok, checked⟩, kind⟩ := probe
  obtain ⟨v, auth, actual⟩ := Completion.emitted_interpreted live codec run ok checked
  refine ⟨⟨v, Completion.permitted_id pin auth⟩, ?_⟩; dsimp only at kind ⊢
  rcases kind with ⟨rfl, rfl, input⟩ | ⟨rfl, ⟨_, rfl⟩, input⟩
  · obtain ⟨_, _, attached⟩ := ExecutionAuthority.Worker.bind_attachment actual.bind; obtain ⟨rfl, rfl⟩ := write.rebound start journal (input v auth) attached
    exact ⟨Caches.Event.step (o := (history, h)) (e := ⟨.bind false .active, heard, v, b⟩) ⟨pin, journal, actual.bind, attached, by decide⟩ _, by simp⟩
  · obtain ⟨localRow, read, eq, _⟩ := Agent.Grpc.interpreted_observation actual.observation; have active := write.observed start journal (input v auth) read
    exact ⟨Caches.Event.step (o := (history, h)) (e := ⟨.observe .active, heard, v, b⟩) ⟨pin, journal, localRow, read, active⟩ _, by simpa using eq.symm.trans active⟩

/-- Guarded routes whose effects remain in the authorized history. -/
public def stable (path : Scoped.Route) : Prop := path.permitted ∧ path.observed = path.destination

/-- Map handler occurrences to worker deliveries; only Start changes the modeled phase. -/
public def deliveries (path : Scoped.Route) : List Invocation → List Scoped.Delivery
  | [] => []
  | launch :: rest => ⟨path, launch.command, .pending, .active⟩ :: rest.map fun v => ⟨path, v.command, .active, .active⟩

/-- The handler order, including intermediate probes, projects to a single destination session. -/
private theorem liftSteps {path : Scoped.Route} {state : Scoped.State} {launch : Invocation} {rest : List Invocation}
    {verified : Scoped.Origin → Prop} (guard : stable path) (pending : state path.cache = .pending)
    (start : Step (verified path.cache) .pending launch.command .active)
    (later : ∀ v ∈ rest, Step (verified path.cache) .active v.command .active) :
    (∃ final, (Scoped.session stable verified).MTr state (deliveries path (launch :: rest)) final ∧ final path.target = .active) ∧
    Trace (verified path.target) .pending ((launch :: rest).map Invocation.command) .active := by
  have same := (Scoped.aligned_iff_stable (accept := stable) (fun _ ok => ok.1)).mpr (fun _ ok => ok.2) path guard
  let first : Scoped.Delivery := ⟨path, launch.command, .pending, .active⟩
  have loop (current : Scoped.State) (atCache : current path.cache = .active) :
      (Scoped.session stable verified).MTr current (rest.map fun v => ⟨path, v.command, .active, .active⟩) current := by
    induction rest with | nil => exact .refl | cons v _ ih =>
      exact .stepL ⟨guard, atCache, later v (by simp), by funext o; simp only [Scoped.DeliveryOf.apply]; split <;> simp_all⟩ (ih fun w hw => later w (by simp [hw]))
  have active : first.apply state path.cache = .active := by simp [first, Scoped.DeliveryOf.apply]
  have run : (Scoped.session stable verified).MTr state (deliveries path (launch :: rest)) (first.apply state) := .stepL ⟨guard, pending, start, rfl⟩ (loop _ active)
  have trace := Scoped.project_trace ((Scoped.aligned_iff_stable (accept := stable) (fun _ ok => ok.1)).mpr (fun _ ok => ok.2)) path.target run
  rw [show state path.target = .pending from same ▸ pending, show first.apply state path.target = .active from same ▸ active] at trace
  exact ⟨⟨_, run, same ▸ active⟩, by simpa [deliveries, Scoped.DeliveryOf.commandFor, List.filterMap_map, Function.comp_def] using trace⟩

public theorem Ordered.scoped (ordered : Ordered l call h scope snap e result receipt cut log x y s b o r t)
    (first : Started l h scope x y) (live : scope.isEmpty = false) (journal : l.worker.Journaled)
    (pin : l.worker.ledgerIdentity = some history) (client : Calls (viaGrpc call scope) h accept snap e result s b o r t)
    (positive : result = .committed ∨ result = .alreadyCommitted) {destination : String} (unchanged : history = destination)
    (verified : Scoped.Origin → Prop) (state : Scoped.State) (pending : state (history, h) = .pending) :
    let path : Scoped.Route := ⟨h, history, history, destination, some scope, l.route.claimant, scope⟩
    result = .alreadyCommitted ∧
    (∀ visit ∈ log, (∃ v, l.route.read visit.input = .ok (history, some scope) v) ∧
      ∀ sample, visit.reply = .observation (some sample) → sample.phase = .active) ∧
    (∃ final, (Scoped.session stable verified).MTr state (deliveries path log) final ∧ final path.target = .active) ∧
    Trace (verified path.target) .pending (log.map Invocation.command) .active := by
  intro path; obtain ⟨⟨_, _, committed, suffix⟩, image, retries, heard, i, j, k, m, n, z, hlog, probes,
    bind, observe, complete, post, bindAt, observeAt, decision⟩ := ordered
  obtain ⟨_, bound, observed, _, sent⟩ := client; obtain ⟨u, auth, start⟩ := started first live
  have guard : stable path := ⟨ReservationScope.permitsWorker_iff.mpr ⟨rfl, ReservationScope.permits_scoped_iff.mpr ⟨rfl, auth.choose_spec.2.2.1⟩⟩, unchanged⟩
  obtain ⟨q, allowed, actual⟩ := complete.interpreted (received sent) live
  obtain ⟨endRead, answer⟩ := decision q allowed; rw [retained suffix (positive_read (.inl committed))] at answer
  obtain ⟨reply, _⟩ := (Completion.interpreted_terminal answer).mp actual
  let launch : Invocation := ⟨.start, .start .started, x, y, heard⟩; let attach : Invocation := ⟨.bind, .binding .bound, i, j, true⟩
  let sample : Invocation := ⟨.observe, .observation (some snap), k, m, true⟩; let last : Invocation := ⟨.complete e, .completion (.decided result), n, z, true⟩
  have all (visit) (mem : visit ∈ retries ++ [attach, sample]) : Probe l scope h image visit := by
    rcases List.mem_append.mp mem with earlier | final
    · exact probes _ earlier
    simp only [List.mem_cons, List.not_mem_nil, or_false] at final; rcases final with rfl | rfl
    · have c := Completion.Paired.checked bind (received bound); exact ⟨c.1, c.2, .inl ⟨rfl, rfl, bindAt⟩⟩
    · have c := Completion.Paired.checked observe (received observed); exact ⟨c.1, c.2, .inr ⟨rfl, ⟨snap, rfl⟩, observeAt⟩⟩
  have middleSteps (v) (mem : v ∈ retries ++ [attach, sample]) := (all v mem).step live journal pin (post u auth) start (verified path.cache)
  obtain ⟨_, _, _, handoff⟩ := ExecutionAuthority.Worker.start_handoff start journal
  rw [show log = launch :: ((retries ++ [attach, sample]) ++ [last]) from hlog.trans (by simp [launch, attach, sample, last])]
  refine ⟨(replay positive (Control.Reply.completion.inj reply.symm)).1, ?_,
    liftSteps guard pending (Caches.Event.step (o := (history, h)) (e := ⟨.start .pending .started, heard, u, y⟩) ⟨pin, journal, start, handoff.pending⟩ _) ?_⟩
  · intro v mem; rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨⟨u, Completion.permitted_id pin auth⟩, by simp [launch]⟩
    rcases List.mem_append.mp mem with mid | final <;> [exact ⟨(middleSteps v mid).1, (middleSteps v mid).2.2⟩; (cases List.mem_singleton.mp final; exact ⟨⟨q, Completion.permitted_id pin allowed⟩, by simp [last]⟩)]
  · intro v mem; rcases List.mem_append.mp mem with mid | final <;> [exact (middleSteps v mid).2.1; (cases List.mem_singleton.mp final; exact .completed .active e)]
end Hydra.Controller.WorkerDispatch.Client.Replacement
