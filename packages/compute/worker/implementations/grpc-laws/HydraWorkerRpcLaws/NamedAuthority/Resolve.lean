module

public import HydraNixExecution.LaunchScope.Preparation
public import HydraNixExecution.NamedAuthority
public import HydraWorkerLaws.ExecutionAuthority.CompletionExchange
public import HydraWorkerRpc.NamedAuthority.Grpc
public import HydraWorkerRpcLaws.NamedAuthority.Grpc
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
import HydraFoundationProof.WP
public import HydraNixExecutionLaws.NamedAuthority
import all HydraWorkerRpc.NamedAuthority.Grpc
import all HydraNixExecution.LaunchScope.Preparation
import all HydraWorker.NamedAuthority

/-! The direct named worker resolves an assignment through Invoke. Require
association with the actual listener invocation at the byte boundary and
interpret the ledger effect separately from the receipt. -/

namespace Hydra.Agent.NamedAuthority.Grpc

open Hydra.Completion Hydra.Protocol.NamedAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP hiding World
open Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : World} (ok : (x >>= f) s = .ok b t) :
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

private theorem eio_pure_ok {α : Type} {a b : α} {s t : World}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_throw_absurd {α : Type} {e : IO.Error} {a : α} {s t : World}
    (h : (throw e : IO α) s = .ok a t) : False := by
  have hwp := (Spec.throw_EIO (ε := IO.Error) (α := α) e
    (fun _ _ => False) (fun _ _ => True)).le_wp s trivial
  rw [EIO.wp_apply_eq] at hwp
  dsimp only [throw, MonadExcept.throw, throwThe] at h
  rw [h] at hwp
  exact hwp

private theorem lift_toBaseIO_inv {α : Type} {x : IO α} {r : Except IO.Error α} {s t : World}
    (h : (liftM x.toBaseIO : IO (Except IO.Error α)) s = .ok r t) :
    match r with
    | .ok a => x s = .ok a t
    | .error e => x s = .error e t := by
  have hwp := (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
    (fun r' u => r' = r → u = t → match r with | .ok a => x s = .ok a t | .error e => x s = .error e t)
    (fun _ _ => True)).le_wp s
    ((Spec.toBaseIO_EIO x (fun r' u => r' = r → u = t → match r with | .ok a => x s = .ok a t | .error e => x s = .error e t) estack⟨⟩).le_wp s
      (by
        rw [EIO.wp_apply_eq]
        cases hx : x s with
        | ok a u => intro h1 h2; subst h1 h2; exact rfl
        | error e u => intro h1 h2; subst h1 h2; exact rfl))
  rw [EIO.wp_apply_eq] at hwp
  change (MonadLift.monadLift x.toBaseIO : IO (Except IO.Error α)) s = .ok r t at h
  rw [h] at hwp
  exact hwp rfl rfl

private def resolveTag : Authorized.ResolveResult → UInt8
  | .committed => 15
  | .alreadyCommitted => 16
  | .conflict => 17
  | .unknown => 18
  | .stale => 19

private theorem last_tag (q : ByteArray) (r : Authorized.ResolveResult) :
    (encodeReply q (.resolve r)).data.back? = some (resolveTag r) := by
  have one (acc : ByteArray) (n : UInt32) (small : n.toUInt64 < 128) :
      (Proto.Wire.encodeUInt32 acc 2 n).data.back? = some n.toUInt64.toUInt8 := by
    simp [Proto.Wire.encodeUInt32, Proto.Wire.encodeVarint, small]
  have tag : (results.findIdx (· == Reply.resolve r) + 1).toUInt32 = (resolveTag r).toUInt32 := by
    cases r <;> decide +kernel
  have small : (resolveTag r).toUInt32.toUInt64 < 128 := by cases r <;> decide
  have nz : ((resolveTag r).toUInt32 != 0) = true := by cases r <;> decide
  have same : (resolveTag r).toUInt32.toUInt64.toUInt8 = resolveTag r := by cases r <;> rfl
  simp only [encodeReply, tag, hydra_authority_v1.AuthorityReply.encode, Id.run, nz, ↓reduceIte]
  split <;> simp only [pure, one _ _ small, same]

/-- Last-byte discrimination is enough even for conflict, stale and unknown.
The authority may have emitted any of the five resolution receipts. -/
public theorem resolve_injective {q : ByteArray} {a b : Authorized.ResolveResult}
    (same : encodeReply q (.resolve a) = encodeReply q (.resolve b)) : a = b := by
  have tags := congrArg (fun bytes : ByteArray => bytes.data.back?) same
  rw [last_tag, last_tag] at tags
  cases a <;> cases b <;> first | rfl | contradiction

/-- Lookup and singleton invocation at the direct authority listener. -/
public def invoke (call : Call) (q : ByteArray) : IO (ByteArray × _root_.Grpc.Status) :=
  let server := register { _root_.Grpc.Server.empty with maxMsgSize := maxRequest } call
  match Transport.Grpc.Routes.lookup server "/hydra.authority.v1.NamedAuthority/Invoke" with
  | some (.clientStream f) => f #[q]
  | _ => throw (IO.userError "missing named authority callback")

private theorem invoke_eq_oneRequest (call : Call) (q : ByteArray) :
    invoke call q = Transport.Grpc.oneRequest (handle call) #[q] := by
  unfold invoke register
  dsimp only
  have hpath : s!"/{service}/{method}" = "/hydra.authority.v1.NamedAuthority/Invoke" := rfl
  have hm : ({ _root_.Grpc.Server.empty with maxMsgSize := maxRequest } : _root_.Grpc.Server).methods = #[] :=
    Transport.Grpc.Routes.empty_methods
  rw [← hpath, Transport.Grpc.Routes.lookup_registerUnary_of_empty hm]

private theorem installed (call : Call) (q : ByteArray) : invoke call q = handle call q := by
  rw [invoke_eq_oneRequest, Transport.Grpc.oneRequest_singleton]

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

private theorem ofExcept {α : Type} {a : α} {r : Except String α}
    (ok : IO.ofExcept r s = .ok a t) : r = .ok a ∧ s = t := by
  have hwp := (Spec.ofExcept_IO r
    (fun r' u => r' = a → u = t → r = .ok a ∧ s = t)
    (fun _ _ => True)).le_wp s ⟨fun _ he hr hu => by subst hr hu; exact ⟨he, rfl⟩, fun _ _ => trivial⟩
  rw [EIO.wp_apply_eq, ok] at hwp
  exact hwp rfl rfl

/-- The configured client checks the precise command before sending it,
then decodes the body against the request made with this challenge. -/
public theorem client_received {cmd : Command} {reply : Reply}
    (ok : client endpoint route cmd s = .ok reply t) :
    ∃ q bytes, Received endpoint route cmd s t q bytes ∧ decodeReply q bytes = .ok reply := by
  unfold client at ok
  obtain ⟨nonce, u, drawn, ok⟩ := eio_bind_ok ok
  obtain ⟨decoded, _, read, ok⟩ := eio_bind_ok ok
  obtain ⟨checked, rfl⟩ := ofExcept read
  split at ok
  case isFalse =>
    obtain ⟨_, _, herr, _⟩ := eio_bind_ok ok
    exact False.elim (eio_throw_absurd herr)
  subst decoded
  obtain ⟨deadline, v, clock, ok⟩ := eio_bind_ok ok
  obtain ⟨body, _, sent, ok⟩ := eio_bind_ok ok
  rw [Transport.Grpc.UnaryEndpoint.callBodyBefore_eq] at sent
  obtain ⟨accepted, rfl⟩ := ofExcept ok
  exact ⟨_, _, ⟨nonce, u, deadline, v, drawn, rfl, checked, clock, sent⟩, accepted⟩

/-- A transport binds the body to this invocation of the installed handler.
It need not know the semantic resolution result. -/
public def Paired (endpoint : Transport.Grpc.Endpoint) (route : Route) (cmd : Command)
    (s t : World) (callback : Call) (x y : World) : Prop :=
  ∀ q bytes, Received endpoint route cmd s t q bytes →
    ∃ status, invoke callback q x = .ok (bytes, status) y ∧ status.code = .ok

/-- Invert the installed callback and discriminate the actual tag in the
returned bytes. Both session roles observe the same resolution receipt. -/
public theorem Paired.resolve (paired : Paired endpoint route (.resolve h decision) s t callback x y)
    (returned : client endpoint route (.resolve h decision) s = .ok (.resolve result) t) :
    Delivered callback x y (route, .resolve h decision) (.resolve result) := by
  obtain ⟨request, body, seen, accepted⟩ := client_received returned
  obtain ⟨nonce, u, deadline, v, hdraw, hreq, decoded, hclk, hsent⟩ := seen
  have pairedBody :
      Transport.Grpc.PairedUnaryBody
        (fun req => unaryEndpoint.callBodyBefore endpoint deadline req)
        (handle callback) request v t x y := by
    intro bytes hcall
    dsimp only at hcall
    rw [Transport.Grpc.UnaryEndpoint.callBodyBefore_eq] at hcall
    obtain ⟨status, called, ok⟩ :=
      paired request bytes ⟨nonce, u, deadline, v, hdraw, hreq, decoded, hclk, hcall⟩
    rw [invoke_eq_oneRequest] at called
    exact ⟨status, called, ok⟩
  obtain ⟨status, called, ok⟩ := pairedBody.handler_ok
    (by rw [Transport.Grpc.UnaryEndpoint.callBodyBefore_eq]; exact hsent)
  obtain ⟨_, _, _, _, canonical⟩ := decodeReply_exact accepted
  unfold handle at called
  rw [decoded] at called
  dsimp only at called
  obtain ⟨reply, _, ran, done⟩ := eio_bind_ok called
  cases reply with
  | error => cases (eio_pure_ok done).1; cases ok
  | ok reply =>
    dsimp only at done
    split at done
    case isFalse => cases (eio_pure_ok done).1; cases ok
    rename_i acceptedKind
    cases reply <;> try contradiction
    obtain ⟨heq, rfl⟩ := eio_pure_ok done
    cases heq
    cases resolve_injective canonical
    refine exchange_iff.mpr ⟨?_, rfl⟩
    exact lift_toBaseIO_inv ran

variable {worker : ExecutionAuthority.Worker UInt64 UInt64 String Output}
    {classify : Except IO.Error Output → IO (Option Outcome)}
    {observe : IO (String × Option String)} {direct : Recovery.DirectJournal}
    {ledger : ReservedStore}

local notation "Authority" => NamedAuthority.serve route observe ledger direct

/-- Opening the deployed direct Nix worker and installing its launch checks
retains this exact per-handle guard for either claim source. -/
public theorem configured {created installed : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle}
    {resolveWork : String → IO ExecutionAuthority.NixSelection} {trust : Bool} {source : ClaimSource}
    {observer : Option (ExecutionAuthority.NixObserver UInt64 UInt64 String)}
    {nix scopes work}
    (opened : openNix route (client endpoint) nix resolveWork trust source observer s = .ok created t)
    (checked : LaunchScope.Preparation.checkLaunches created nix scopes work t = .ok installed x) :
    installed.UsesExecutionAt h (route.execution (client endpoint) h) := by
  have guard := openNix_uses_execution opened h
  unfold LaunchScope.Preparation.checkLaunches at checked
  split at checked
  · obtain ⟨rfl, rfl⟩ := eio_pure_ok checked; exact guard
  · obtain ⟨rfl, rfl⟩ := eio_pure_ok checked; exact guard.withLaunchCheck _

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
  obtain ⟨u, guard⟩ := complete_resolve uses completed
  have delivered := (paired u guard).resolve guard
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
      direct.journal.read h.key h.dispatch u = .ok p v →
      (p = .claimed ∨ p = .retiredClaimed) →
      ledger.resolve h.key h.dispatch.claimant h.dispatch.assignment decision v = .ok .committed y →
      before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision = (.committed, after))
    (reachable : Steps .empty before)
    (record : before.records (issued.key, issued.operation) =
      some ⟨issued.request, .granted h.dispatch.assignment⟩)
    (identity : h = ⟨issued.key, ⟨issued.operation, issued.request.claimant,
      h.dispatch.assignment, issued.request.descriptor⟩⟩)
    (later : Steps after cut) :
    h.dispatch.claimant = route.claimant ∧ direct.scope = route.scope ∧
    before.pendingDispatch h.key = some h.dispatch ∧
    cut.lookupGrantReceipt issued.key issued.operation issued.request =
      some (.recorded (.granted h.dispatch.assignment)) ∧
    cut.authority h.key = .terminal h.dispatch.assignment decision ∧
    cut.pendingDispatch h.key = none ∧
    ∀ other, cut.resolve h.key h.dispatch.claimant h.dispatch.assignment other =
      (if other = decision then .alreadyCommitted else .conflict, cut) := by
  have delivered := (proposal uses completed paired).1
  exact ExecutionAuthority.CompletionExchange.hidden_commit (exchange_iff.mp delivered).1
    effect reachable record identity later

end Hydra.Agent.NamedAuthority.Grpc
