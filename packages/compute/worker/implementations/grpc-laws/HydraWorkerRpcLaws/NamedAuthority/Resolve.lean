module

public import HydraNixExecution.LaunchScope.Preparation
public import HydraNixExecution.NamedAuthority
public import HydraWorkerLaws.ExecutionAuthority.CompletionExchange
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraWorkerRpc.NamedAuthority.Grpc
public import HydraWorkerRpcLaws.NamedAuthority.Roundtrip
public import HydraWorkerRpc.NamedAuthority.Managed.Codec
public import HydraWorkerRpc.NamedAuthority.Managed.Generated
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
public import HydraWorker.NamedAuthority.ManagedAdmission
public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
public import HydraTransportLaws.Grpc.TypedUnary
public import HydraTransportLaws.Proto.Strict
public import HydraFoundationProof.WP
public import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import all HydraWorkerRpc.NamedAuthority.Grpc
import all HydraTransport.Grpc
import all HydraWorkerRpc.NamedAuthority.Managed.Codec
import all HydraWorkerRpc.NamedAuthority.Managed.Generated
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated
import all HydraNixExecution.LaunchScope.Preparation
import all HydraWorker.NamedAuthority

/-! Direct, managed, and managed-admission named-authority codec laws and Resolve projection. -/

namespace Hydra.Agent.NamedAuthority.Managed

/-- Managed acceptance checks the *values* against the submitted query or
inventory cursor and requires this invocation's canonical bytes. -/
public theorem decodeReplyFor_exact
    {c : Command} {q b : ByteArray} {a : Response c} {r : Route}
    (ok : decodeReplyFor r c q b = .ok a) : c.accepts r a = true ∧ b = encodeReply q c a := by
  simp only [decodeReplyFor, pure, Except.pure, throw] at ok
  repeat' (split at ok <;> try contradiction)
  cases ok; assumption

end Hydra.Agent.NamedAuthority.Managed

namespace Hydra.Agent.NamedAuthority.Grpc
/-- Every accepted reply has the exact encoding for this physical request
and the operation selected by the client. -/
private theorem decodeReplyFor_exact {command : Command} {request bytes : ByteArray} {reply : Response command}
    (h : decodeReplyFor command request bytes = .ok reply) : bytes = encodeReply request command reply := by
  simp only [decodeReplyFor, pure, Except.pure, throw] at h
  repeat' (split at h <;> try contradiction)
  cases h; assumption

private theorem decodeReply_exact {request bytes : ByteArray} {reply : Σ c, Response c}
    (h : decodeReply request bytes = .ok reply) :
    ∃ route, decodeRequest request = .ok (route, reply.1) ∧ bytes = encodeReply request reply.1 reply.2 := by
  unfold decodeReply at h; split at h <;> try contradiction
  rename_i route command decoded
  unfold Except.map at h; split at h <;> try contradiction
  cases h; exact ⟨route, decoded, decodeReplyFor_exact ‹_›⟩

open Hydra.Completion Hydra.Protocol.NamedAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP
private def resolveTag : Authorized.ResolveResult → UInt8
  | .committed => 15 | .alreadyCommitted => 16 | .conflict => 17 | .unknown => 18 | .stale => 19

private theorem last_tag (q : ByteArray) (h : DispatchHandle) (d : Outcome) (r : Authorized.ResolveResult) :
    (encodeReply q (.resolve h d) r).data.back? = some (resolveTag r) := by
  have tag : encodeReply q (.resolve h d) r =
      hydra_authority_v1.AuthorityReply.encode ⟨q, (resolveTag r).toUInt32⟩ := by
    simp only [encodeReply, results]
    congr 2
    change (15 + #[.committed, .alreadyCommitted, .conflict, .unknown, .stale].findIdx (· = r)).toUInt32 = _
    cases r <;> decide +kernel
  rw [tag]
  cases r <;> apply Hydra.Transport.Proto.Size.encodeUInt32_back? _ 2 _ <;> dsimp only <;> decide

/-- Last-byte discrimination is enough even for conflict, stale and unknown.
The authority may have emitted any of the five resolution receipts. -/
private theorem resolve_injective {q : ByteArray} {h : DispatchHandle} {d : Outcome} {a b : Authorized.ResolveResult}
    (same : encodeReply q (.resolve h d) a = encodeReply q (.resolve h d) b) : a = b := by
  have tags := congrArg (fun bytes : ByteArray => bytes.data.back?) same
  rw [last_tag, last_tag] at tags; cases a <;> cases b <;> first | rfl | contradiction

/-- Lookup and singleton invocation at the direct authority listener. -/
public def invoke (call : Call) (q : ByteArray) : IO (ByteArray × _root_.Grpc.Status) :=
  let server := register { _root_.Grpc.Server.empty with maxMsgSize := maxRequest } call
  match Transport.Grpc.Routes.lookup server "/hydra.authority.v1.NamedAuthority/Invoke" with
  | some (.clientStream f) => f #[q]
  | _ => throw (IO.userError "missing named authority callback")

private theorem invoke_eq_oneRequest (call : Call) (q : ByteArray) :
    invoke call q = Transport.Grpc.oneRequest (handle call) #[q] := by
  unfold invoke register Transport.Grpc.UnaryHandlerSpec.register; dsimp only
  have hm : ({ _root_.Grpc.Server.empty with maxMsgSize := maxRequest } : _root_.Grpc.Server).methods = #[] :=
    Transport.Grpc.Routes.empty_methods
  rw [← show s!"/{service}/{method}" = "/hydra.authority.v1.NamedAuthority/Invoke" from rfl,
    Transport.Grpc.Routes.lookup_registerUnary_of_empty hm]; rfl

variable {endpoint : Transport.Grpc.Endpoint} {route : Route} {h : DispatchHandle}
    {decision : Outcome} {result : Authorized.ResolveResult} {callback : Call}
    {s t x y : World} {q bytes : ByteArray}

/-- This physical client invocation obtained a body from the configured
endpoint. Challenge uniqueness and response origin are separate premises. -/
public def Received (endpoint : Transport.Grpc.Endpoint) (route : Route) (cmd : Command)
    (s t : World) (q bytes : ByteArray) : Prop :=
  ∃ nonce u deadline v,
    IO.getRandomBytes 32 s = .ok nonce u ∧ q = encodeRequest nonce route cmd ∧
    decodeRequest q = .ok (route, cmd) ∧
    (liftM endpoint.deadline : IO Nat) u = .ok deadline v ∧
    (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some maxReceived)
      fun connection => do
        let response ← Transport.Grpc.boundedUnaryResponse connection maxReceived
          service method endpoint.authority q
        Transport.Grpc.unaryBody "named authority" maxReply response) v = .ok bytes t

/-- The configured client checks the precise command before sending it,
then decodes the body against the request made with this challenge. -/
private theorem client_received {cmd : Command} {reply : Response cmd}
    (ok : client endpoint route cmd s = .ok reply t) :
    ∃ q bytes, Received endpoint route cmd s t q bytes ∧ decodeReply q bytes = .ok ⟨cmd, reply⟩ := by
  unfold client at ok
  obtain ⟨token, d, bytes, u, v, w, hrand, htok, hsz, hval, hdl, hcall, hdec', hw⟩ :=
    Transport.Grpc.ChallengeEchoSpec.call_ok _ ok
  subst hw
  have hdec := Hydra.WorkerRpcLaws.Roundtrip.namedAuthority_decodeRequest_encodeRequest htok hval hsz
  rw [Transport.Grpc.UnaryEndpoint.callBodyBefore_eq] at hcall
  exact ⟨encodeRequest token route cmd, bytes,
    ⟨token, u, d, v, hrand, rfl, hdec, by rw [EIO.lift_BaseIO_eq, hdl], hcall⟩,
    by unfold decodeReply; rw [hdec]; exact congrArg (Except.map (Sigma.mk (β := Response) cmd)) hdec'⟩

/-- A transport binds the body to this invocation of the installed handler.
It need not know the semantic resolution result. -/
public def Paired (endpoint : Transport.Grpc.Endpoint) (route : Route) (cmd : Command)
    (s t : World) (callback : Call) (x y : World) : Prop :=
  ∀ q bytes, Received endpoint route cmd s t q bytes →
    ∃ status, invoke callback q x = .ok (bytes, status) y ∧ status.code = .ok

/-- Invert the installed callback and discriminate the actual tag in the
returned bytes. Both session roles observe the same resolution receipt. -/
public theorem Paired.resolve (paired : Paired endpoint route (.resolve h decision) s t callback x y)
    (returned : client endpoint route (.resolve h decision) s = .ok result t) :
    Delivered callback x y (route, .resolve h decision) result := by
  obtain ⟨request, body, seen, accepted⟩ := client_received returned; obtain ⟨status, called, ok⟩ := paired request body seen
  obtain ⟨_, _, _, _, _, _, decoded, _, _⟩ := seen
  obtain ⟨_, _, canonical⟩ := decodeReply_exact accepted
  rw [invoke_eq_oneRequest] at called
  obtain ⟨_, ⟨reqBytes, r, cmd⟩, resp, hmsg, hdec, hact, hbytes, _⟩ :=
    Transport.Grpc.UnaryHandlerSpec.handler_ok (spec := handlerSpec callback) called ok
  cases hmsg
  dsimp only [handlerSpec] at hdec hact hbytes
  simp only [decoded, Except.mapError, Except.map, Except.ok.injEq, Prod.mk.injEq] at hdec
  obtain ⟨rfl, rfl, rfl⟩ := hdec
  obtain ⟨res, _, hraw, rest⟩ := EIO.bind_ok hact
  have hraw' := EIO.lift_BaseIO_ok hraw
  cases res with
  | error _ => cases (EIO.pure_ok rest).1
  | ok reply =>
    have hcall := EIO.toBaseIO_eq_ok.mp hraw'
    obtain ⟨hresp, rfl⟩ := EIO.pure_ok rest; cases hresp
    subst hbytes
    cases resolve_injective canonical
    exact exchange_iff.mpr hcall

variable {worker : ExecutionAuthority.Worker UInt64 UInt64 String Output}
    {classify : Except IO.Error Output → IO (Option Outcome)}
    {observe : IO (String × Option String)} {direct : Recovery.DirectJournal}
    {ledger : ReservedStore}

local notation "Authority" => NamedAuthority.serve route observe ledger direct

/-- Pair the return of this proposal's guard with the corresponding server
invocation. The journal and ledger actions follow from the installed callback,
even if the authority answered stale or conflict. -/
public theorem proposal
    (uses : worker.UsesExecutionAt h (route.execution (client endpoint) h))
    (completed : worker.complete h classify s = .ok (.proposed decision (.ok result)) t)
    (paired : ∀ u, client endpoint route (.resolve h decision) u = .ok result t →
      Paired endpoint route (.resolve h decision) u t Authority x y) :
    Delivered Authority x y (route, .resolve h decision) result ∧
    (∃ u, Delivered (client endpoint) u t (route, .resolve h decision) result) ∧
    direct.scope = route.scope ∧ h.dispatch.claimant = route.claimant ∧
    ∃ u v p, observe x = .ok (route.history, some route.scope) u ∧
      direct.journal.read h u = .ok p v ∧ (p = .claimed ∨ p = .retiredClaimed) ∧
      ledger.resolve h.key h.dispatch.claimant h.dispatch.assignment decision v = .ok result y := by
  obtain ⟨u, guard⟩ := complete_resolve uses completed; have delivered := (paired u guard).resolve guard
  exact ⟨delivered, ⟨u, exchange_iff.mpr guard⟩, (served_resolve delivered).2⟩

local notation "Steps" => Relation.ReflTransGen GrantRecovery.State.Step

/-- A committed status identifies the retained decision under the original
grant and the provider's interpretation of this specific ledger action.
This is a status-only authority. It stores no artifact bytes. -/
public theorem retained {before after cut : GrantRecovery.State UInt64 UInt64 String Outcome}
    {issued : GrantProposal.Call UInt64 UInt64 String}
    (uses : worker.UsesExecutionAt h (route.execution (client endpoint) h))
    (completed : worker.complete h classify s = .ok (.proposed decision (.ok .committed)) t)
    (paired : ∀ u, client endpoint route (.resolve h decision) u = .ok .committed t →
      Paired endpoint route (.resolve h decision) u t Authority x y)
    (effect : ∀ u v p, observe x = .ok (route.history, some route.scope) u →
      direct.journal.read h u = .ok p v → (p = .claimed ∨ p = .retiredClaimed) →
      ledger.resolve h.key h.dispatch.claimant h.dispatch.assignment decision v = .ok .committed y →
      before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision = (.committed, after))
    (reachable : Steps .empty before)
    (record : before.records (issued.key, issued.operation) = some ⟨issued.request, .granted h.dispatch.assignment⟩)
    (identity : h = issued.handle h.dispatch.assignment)
    (later : Steps after cut) :
    h.dispatch.claimant = route.claimant ∧ direct.scope = route.scope ∧ before.pendingDispatch h.key = some h.dispatch ∧
    cut.lookupGrantReceipt issued.key issued.operation issued.request = some (.recorded (.granted h.dispatch.assignment)) ∧
    cut.authority h.key = .terminal h.dispatch.assignment decision ∧ cut.pendingDispatch h.key = none ∧
    ∀ other, cut.resolve h.key h.dispatch.claimant h.dispatch.assignment other =
      (if other = decision then .alreadyCommitted else .conflict, cut) := by
  have delivered := (proposal uses completed paired).1
  exact ExecutionAuthority.CompletionExchange.hidden_commit (exchange_iff.mp delivered) effect reachable record identity later

end Hydra.Agent.NamedAuthority.Grpc
