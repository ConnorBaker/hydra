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
public import HydraTransportLaws.Proto.Strict
public import HydraFoundationProof.WP
public import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import all HydraWorkerRpc.NamedAuthority.Grpc
import all HydraWorkerRpc.NamedAuthority.Managed.Codec
import all HydraWorkerRpc.NamedAuthority.Managed.Generated
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated
import all HydraNixExecution.LaunchScope.Preparation
import all HydraWorker.NamedAuthority

/-! Direct, managed, and managed-admission named-authority codec laws and Resolve projection. -/

namespace Hydra.Agent.NamedAuthority.Grpc
private theorem decodeReplyFor_exact {command : Command} {request bytes : ByteArray} {reply : Reply}
    (h : decodeReplyFor command request bytes = .ok reply) :
    command.accepts reply = true ∧ bytes = encodeReply request reply := by
  unfold decodeReplyFor at h; repeat' (split at h <;> try contradiction)
  cases h; exact ‹_ ∧ _›

/-- Every accepted reply has the exact encoding for this physical request. -/
private theorem decodeReply_exact {request bytes : ByteArray} {reply : Reply}
    (h : decodeReply request bytes = .ok reply) :
    ∃ route command, decodeRequest request = .ok (route, command) ∧
      command.accepts reply = true ∧ bytes = encodeReply request reply := by
  unfold decodeReply at h
  cases hd : decodeRequest request with
  | error _ => rw [hd] at h; cases h
  | ok pair =>
    rw [hd] at h
    exact ⟨pair.1, pair.2, rfl, decodeReplyFor_exact h⟩
end Hydra.Agent.NamedAuthority.Grpc

namespace Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc
open Hydra.Transport.Grpc Hydra.WP Std.WP
open Hydra.Protocol.AuthorityCall
open hydra_authority_v1 (ManagedAdmissionReply)

end Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc

namespace Hydra.Agent.NamedAuthority.Managed
open hydra_worker_v1 (HeldDispatch)
open hydra_authority_v1 (ManagedRequest ManagedReply ManagedRow ManagedOffer)
open Hydra.Protocol.AuthorityCall
private theorem decodeRequest_exact {route : Route} {bytes : ByteArray} {command : Command}
    (h : decodeRequest route bytes = .ok command) : ∃ nonce, nonce.size = 32 ∧ bytes = encodeRequest nonce route command := by
  unfold decodeRequest at h; repeat' (split at h <;> try contradiction)
  cases h; exact ⟨_, by assumption⟩
/-- The echoed invocation includes the full route and dispatch, even on retry. -/
private theorem decodeReply_exact {route : Route} {request bytes : ByteArray} {result : Result}
    (h : decodeReply route request bytes = .ok result) :
    ∃ nonce command, nonce.size = 32 ∧ request = encodeRequest nonce route command ∧
      decodeRequest route request = .ok command ∧ command.accepts route result = true ∧ bytes = encodeReply request result := by
  unfold decodeReply at h
  cases hd : decodeRequest route request with
  | error _ => rw [hd] at h; cases h
  | ok cmd =>
    rw [hd] at h
    unfold decodeReplyFor at h
    split at h <;> try contradiction
    rename_i command heq1
    cases heq1
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hcond
    cases h
    obtain ⟨nonce, size, encoded⟩ := decodeRequest_exact hd
    exact ⟨nonce, cmd, size, encoded, rfl, hcond.1, hcond.2⟩
end Hydra.Agent.NamedAuthority.Managed

namespace Hydra.Agent.NamedAuthority.Grpc
open Hydra.Completion Hydra.Protocol.NamedAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP
private def resolveTag : Authorized.ResolveResult → UInt8
  | .committed => 15 | .alreadyCommitted => 16 | .conflict => 17 | .unknown => 18 | .stale => 19

private theorem last_tag (q : ByteArray) (r : Authorized.ResolveResult) :
    (encodeReply q (.resolve r)).data.back? = some (resolveTag r) := by
  have tag : (results.findIdx (· == Reply.resolve r) + 1).toUInt32 = (resolveTag r).toUInt32 := by cases r <;> decide +kernel
  have small : (resolveTag r).toUInt32.toUInt64 < 128 := by cases r <;> decide
  have nz : ((resolveTag r).toUInt32 == 0) = false := by cases r <;> decide
  have same : (resolveTag r).toUInt32.toUInt64.toUInt8 = resolveTag r := by cases r <;> rfl
  simp only [encodeReply, tag, hydra_authority_v1.AuthorityReply.encode,
    hydra_authority_v1.AuthorityReply.iso, hydra_authority_v1.AuthorityReply.schema,
    Hydra.Transport.Proto.ProtoSchema.MessageIso.encode,
    Hydra.Transport.Proto.ProtoSchema.encodeSchema,
    Hydra.Transport.Proto.ProtoSchema.encodeSchemaAux,
    Hydra.Transport.Proto.ProtoSchema.encodeField,
    Hydra.Transport.Proto.ProtoSchema.shouldEmit,
    Hydra.Transport.Proto.ProtoSchema.ScalarKind.isDefault,
    Hydra.Transport.Proto.ProtoSchema.ScalarKind.encodeOne,
    Bool.false_or, nz, Bool.not_false, ↓reduceIte]
  rw [Hydra.Transport.Proto.Size.encodeUInt32_back? _ 2 _ small, same]

/-- Last-byte discrimination is enough even for conflict, stale and unknown.
The authority may have emitted any of the five resolution receipts. -/
private theorem resolve_injective {q : ByteArray} {a b : Authorized.ResolveResult}
    (same : encodeReply q (.resolve a) = encodeReply q (.resolve b)) : a = b := by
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
  unfold invoke register; dsimp only
  have hm : ({ _root_.Grpc.Server.empty with maxMsgSize := maxRequest } : _root_.Grpc.Server).methods = #[] :=
    Transport.Grpc.Routes.empty_methods
  rw [← show s!"/{service}/{method}" = "/hydra.authority.v1.NamedAuthority/Invoke" from rfl,
    Transport.Grpc.Routes.lookup_registerUnary_of_empty hm]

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
private theorem client_received {cmd : Command} {reply : Reply}
    (ok : client endpoint route cmd s = .ok reply t) :
    ∃ q bytes, Received endpoint route cmd s t q bytes ∧ decodeReply q bytes = .ok reply := by
  set_option experimental.vcgen true in
  (change id _; apply Triple.of_ok ok; unfold client; vcgen)
  dsimp only [id]
  rename_i u hrand hcond dl v hdl w hcall reply' hrep' heq1 heq2
  subst reply'; subst w
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  obtain ⟨⟨htok, hv⟩, hsz⟩ := hcond
  have hdec := Hydra.WorkerRpcLaws.Roundtrip.namedAuthority_decodeRequest_encodeRequest htok hv hsz
  rw [Transport.Grpc.UnaryEndpoint.callBodyBefore_eq] at hcall
  have hrep : decodeReply request bytes = .ok reply := by
    unfold decodeReply; rw [show request = encodeRequest token route cmd from rfl, hdec]; exact hrep'
  exact ⟨request, bytes,
    ⟨token, u, dl, v, hrand, rfl, hdec,
      (EIO.lift_BaseIO_eq endpoint.deadline u).trans (by rw [hdl]), hcall⟩,
    hrep⟩

/-- A transport binds the body to this invocation of the installed handler.
It need not know the semantic resolution result. -/
public def Paired (endpoint : Transport.Grpc.Endpoint) (route : Route) (cmd : Command)
    (s t : World) (callback : Call) (x y : World) : Prop :=
  ∀ q bytes, Received endpoint route cmd s t q bytes →
    ∃ status, invoke callback q x = .ok (bytes, status) y ∧ status.code = .ok

section
set_option experimental.vcgen true

/-- Invert the installed callback and discriminate the actual tag in the
returned bytes. Both session roles observe the same resolution receipt. -/
public theorem Paired.resolve (paired : Paired endpoint route (.resolve h decision) s t callback x y)
    (returned : client endpoint route (.resolve h decision) s = .ok (.resolve result) t) :
    Delivered callback x y (route, .resolve h decision) (.resolve result) := by
  obtain ⟨request, body, seen, accepted⟩ := client_received returned; obtain ⟨status, called, ok⟩ := paired request body seen
  obtain ⟨_, _, _, _, _, _, decoded, _, _⟩ := seen; obtain ⟨_, _, _, _, canonical⟩ := decodeReply_exact accepted
  rw [invoke_eq_oneRequest, Transport.Grpc.oneRequest_singleton] at called
  change id _; apply Triple.of_ok called; unfold handle; rw [decoded]; dsimp only; vcgen
  all_goals dsimp only [id]
  all_goals try (obtain ⟨rfl, rfl⟩ := Prod.mk.inj ‹(_ : ByteArray × _root_.Grpc.Status) = (body, status)›; cases ok; done)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ‹(_ : ByteArray × _root_.Grpc.Status) = (body, status)›; cases ‹NamedAuthority.Reply› <;> try contradiction
  cases resolve_injective canonical; subst_vars; exact exchange_iff.mpr ⟨‹_›, rfl⟩

end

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
    (paired : ∀ u, client endpoint route (.resolve h decision) u = .ok (.resolve result) t →
      Paired endpoint route (.resolve h decision) u t Authority x y) :
    Delivered Authority x y (route, .resolve h decision) (.resolve result) ∧
    (∃ u, Delivered (client endpoint) u t (route, .resolve h decision) (.resolve result)) ∧
    direct.scope = route.scope ∧ h.dispatch.claimant = route.claimant ∧
    ∃ u v p, observe x = .ok (route.history, some route.scope) u ∧
      direct.journal.read h.key h.dispatch u = .ok p v ∧ (p = .claimed ∨ p = .retiredClaimed) ∧
      ledger.resolve h.key h.dispatch.claimant h.dispatch.assignment decision v = .ok result y := by
  obtain ⟨u, guard⟩ := complete_resolve uses completed; have delivered := (paired u guard).resolve guard
  exact ⟨delivered, ⟨u, exchange_iff.mpr ⟨guard, rfl⟩⟩, (served_resolve delivered).2⟩

local notation "Steps" => Relation.ReflTransGen GrantRecovery.State.Step

/-- A committed status identifies the retained decision under the original
grant and the provider's interpretation of this specific ledger action.
This is a status-only authority. It stores no artifact bytes. -/
public theorem retained {before after cut : GrantRecovery.State UInt64 UInt64 String}
    {issued : GrantProposal.Call UInt64 UInt64 String}
    (uses : worker.UsesExecutionAt h (route.execution (client endpoint) h))
    (completed : worker.complete h classify s = .ok (.proposed decision (.ok .committed)) t)
    (paired : ∀ u, client endpoint route (.resolve h decision) u = .ok (.resolve .committed) t →
      Paired endpoint route (.resolve h decision) u t Authority x y)
    (effect : ∀ u v p, observe x = .ok (route.history, some route.scope) u →
      direct.journal.read h.key h.dispatch u = .ok p v → (p = .claimed ∨ p = .retiredClaimed) →
      ledger.resolve h.key h.dispatch.claimant h.dispatch.assignment decision v = .ok .committed y →
      before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision = (.committed, after))
    (reachable : Steps .empty before)
    (record : before.records (issued.key, issued.operation) = some ⟨issued.request, .granted h.dispatch.assignment⟩)
    (identity : h = ⟨issued.key, ⟨issued.operation, issued.request.claimant, h.dispatch.assignment, issued.request.descriptor⟩⟩)
    (later : Steps after cut) :
    h.dispatch.claimant = route.claimant ∧ direct.scope = route.scope ∧ before.pendingDispatch h.key = some h.dispatch ∧
    cut.lookupGrantReceipt issued.key issued.operation issued.request = some (.recorded (.granted h.dispatch.assignment)) ∧
    cut.authority h.key = .terminal h.dispatch.assignment decision ∧ cut.pendingDispatch h.key = none ∧
    ∀ other, cut.resolve h.key h.dispatch.claimant h.dispatch.assignment other =
      (if other = decision then .alreadyCommitted else .conflict, cut) := by
  have delivered := (proposal uses completed paired).1
  exact ExecutionAuthority.CompletionExchange.hidden_commit (exchange_iff.mp delivered).1 effect reachable record identity later

end Hydra.Agent.NamedAuthority.Grpc
