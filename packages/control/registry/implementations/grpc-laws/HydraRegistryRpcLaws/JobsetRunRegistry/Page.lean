module

public import HydraRegistryRpcLaws.JobsetRunRegistry.Observation
import all HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Observation
import all HydraTransport.Grpc
public import HydraFoundationProof.WP

/-! A bounded Page call on the trigger registry. A successful exchange can
identify the page this provider returned. Agreement with an applied prefix
is a separate provider obligation. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page

open Hydra.Protocol.JobsetRegistryRead
open Hydra.Protocol.JobsetRegistration
open Hydra.Transport.Grpc (AddressResolver)
open Hydra.Controller.JobsetRunRegistry.Grpc
open Hydra.WP

local notation "Entry" => ByteArray × Run ByteArray ByteArray
local notation "Rows" => Array (ByteArray × Run ByteArray ByteArray)

public def request (authority scope : ByteArray) (after : UInt64) (limit : Nat) := encodeCommand authority scope (Grpc.Command.page after limit)

/-- The caller supplies the original limit. The listener decodes the capped limit. -/
public def Admitted (authority scope : ByteArray) (after : UInt64) (limit : Nat) : Prop :=
  AdmittedCommand authority (request authority scope after limit) scope (effective (.page after limit))

variable {authority scope body : ByteArray} {registry : ByteRegistry}
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : World}
  {after : UInt64} {limit : Nat} {rows : Rows}

/-- The listener checks width before invoking storage. A suitable width
can still meet a provider outage or an unencodable complete answer. -/
public inductive Refusal (scope : ByteArray) (after : UInt64) (limit : Nat)
    (authority : ByteArray) (registry : ByteRegistry) (u : World) :
    _root_.Grpc.Status → World → Prop where
  /-- The configured provider cannot serve the effective width. -/
  | width (tooWide : registry.pageCeiling.any (fun cap => cap.val < min limit Grpc.maxPageSize) = true) :
      Refusal scope after limit authority registry u
        (.unavailable "trigger registry operation could not be confirmed") u
  /-- The provider fails at this requested cursor. -/
  | outage {cause v}
      (fits : registry.pageCeiling.any (fun cap => cap.val < min limit Grpc.maxPageSize) = false)
      (failed : registry.page scope after (min limit Grpc.maxPageSize) u = .error cause v) :
      Refusal scope after limit authority registry u
        (.unavailable "trigger registry operation could not be confirmed") v
  /-- The full answer fails the reply encoder. -/
  | oversized {found message v}
      (fits : registry.pageCeiling.any (fun cap => cap.val < min limit Grpc.maxPageSize) = false)
      (answered : registry.page scope after (min limit Grpc.maxPageSize) u = .ok found v)
      (large : encodeReply authority scope Grpc.Result.observed found = .error message) :
      Refusal scope after limit authority registry u (.resourceExhausted message) v

variable {status : _root_.Grpc.Status}

/-- Exact status and final world of the installed Page callback.
Empty data on refusal is never a successful encoding of zero rows. -/
public theorem Refusal.sent (admitted : Admitted authority scope after limit)
    (failure : Refusal scope after limit authority registry u status v) :
    methodCallback authority registry .page #[request authority scope after limit] u =
      .ok (ByteArray.empty, status) v ∧ status.code ≠ .ok := by
  refine ⟨?_, by cases failure <;> intro h <;> cases h⟩
  rw [Grpc.methodCallback, Hydra.Transport.Grpc.oneRequest_singleton, Grpc.handle_admitted admitted]
  rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq, EIO.pure_eq]
  let query := effective (Grpc.Command.page after limit)
  rw [execute]
  cases failure with
  | width denied => rw [ite_eq_left (show tooWide registry query = true from denied), EIO.throw_eq]; rfl
  | outage fits failed =>
    rw [ite_eq_right ((Bool.not_eq_true (tooWide registry query)).mpr fits)]
    delta effective port; simp only [failed, Grpc.response]
  | oversized fits answered large =>
    rw [ite_eq_right ((Bool.not_eq_true (tooWide registry query)).mpr fits)]
    delta effective port Grpc.response encodeAnswer pack
    simp only [answered, large]

/-- The bounded request on the selected connection, including the Page
method and the exact exclusive cursor. -/
private def sendPage (ep : Grpc.Endpoint) (connection : H2.ClientConn) (authority scope : ByteArray)
    (after : UInt64) (limit : Nat) :=
  Hydra.Transport.Grpc.boundedUnaryResponse connection maxReceivedWireBytes
    "hydra.registry.v1.JobsetRunRegistry" "Page" ep.authority (request authority scope after limit)

public def decode (response : H2.Response) :=
  Hydra.Transport.Grpc.unaryBody "trigger registry" maxReplyBytes response

public def attached (ep : Grpc.Endpoint) (bound : Nat) (resolve : AddressResolver)
    (authority scope : ByteArray) (after : UInt64) (limit : Nat) :=
  ep.withConnectionBefore bound (maxReceivedWireBytes := some maxReceivedWireBytes)
    (resolve := resolve) fun connection => do
      decode (← sendPage ep connection authority scope after limit)

/-- Supply delivery on this connection and the enclosing deadline action's
forwarding of the decoder outcome, success or error, through cleanup. The
blocked computation specifies the response of the chosen asynchronous
request. Association with this physical invocation is a transport premise. -/
public def Delivered (authority scope : ByteArray) (after : UInt64) (limit : Nat)
    (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver)
    (status : _root_.Grpc.Status) (response : H2.Response) (s t : World) : Prop :=
  ∃ ep w bound start connection a b,
    endpoint s = .ok ep w ∧
    (liftM ep.deadline : IO Nat) w = .ok bound start ∧
    (sendPage ep connection authority scope after limit).block .default a = .ok response b ∧
    (_root_.Grpc.Client.statusFromHeaders response.headers response.trailers).code = status.code ∧
    ∀ reply next, (sendPage ep connection authority scope after limit).block .default a = .ok reply next →
      attached ep bound resolve authority scope after limit start =
        match decode reply next with
        | .ok bytes _ => .ok bytes t
        | .error cause _ => .error cause t

public def reason (response : H2.Response) :=
  let seen := _root_.Grpc.Client.statusFromHeaders response.headers response.trailers
  IO.userError s!"trigger registry observation unconfirmed: {seen.code.toUInt32} {seen.message}"

/-- Non-OK status rejects even data carrying a valid scoped empty page. -/
public theorem rejected {response : H2.Response}
    (bad : (_root_.Grpc.Client.statusFromHeaders response.headers response.trailers).code ≠ .ok) :
    decode response s = .error (reason response) s := by
  have hne : ((_root_.Grpc.Client.statusFromHeaders response.headers response.trailers).code == .ok) = false := by
    cases h : (_root_.Grpc.Client.statusFromHeaders response.headers response.trailers).code <;> first | exact (bad h).elim | rfl
  unfold decode Hydra.Transport.Grpc.unaryBody; dsimp only
  simp only [hne, Bool.false_eq_true, ↓reduceIte, reason, show toString "trigger registry" ++ toString " observation unconfirmed: " = toString "trigger registry observation unconfirmed: " from rfl]
  exact EIO.bind_of_error _ (EIO.throw_eq _ _)

private theorem Delivered.failed {response : H2.Response} (paired : Delivered authority scope after limit endpoint resolve status response s t)
    (admitted : Admitted authority scope after limit) (bad : status.code ≠ .ok) :
    (Grpc.client authority endpoint resolve).page scope after limit s = .error (reason response) t := by
  obtain ⟨ep, w, bound, start, connection, a, b, selected, time, arrived, code, forward⟩ := paired
  have forwarded := forward response b arrived; rw [rejected (code ▸ bad)] at forwarded
  apply (client_error_iff (.page after limit) _).mpr; left
  obtain ⟨size, named, _⟩ := admitted; unfold request at size; unfold receive
  simp only [named, size, Bool.not_false, decide_true, Bool.and_self, ite_true, Method.name, service, Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore_eq]
  exact (EIO.bind_of_ok _ selected).trans ((EIO.bind_of_ok _ time).trans forwarded)

/-- Delivery of the refusal code gives the exact error, using the
message seen in the response. No message fidelity is presumed. -/
public theorem Refusal.failed {response : H2.Response} (admitted : Admitted authority scope after limit)
    (failure : Refusal scope after limit authority registry u status v) (paired : Delivered authority scope after limit endpoint resolve status response s t) :
    methodCallback authority registry .page #[request authority scope after limit] u = .ok (ByteArray.empty, status) v ∧
    (Grpc.client authority endpoint resolve).page scope after limit s = .error (reason response) t :=
  let ⟨sent, bad⟩ := failure.sent admitted; ⟨sent, paired.failed admitted bad⟩

public def wrongAuthority : _root_.Grpc.Status := { code := .failedPrecondition, message := "different trigger registry authority" }

/-- An admitted request delivered to a listener with a different wire
name fails before storage. The two names can include distinct retained
attachment identities even for one logical name and one path. -/
private theorem mismatched {listener : ByteArray} (admitted : Admitted authority scope after limit) (different : authority ≠ listener) :
    methodCallback listener registry .page #[request authority scope after limit] u = .ok (ByteArray.empty, wrongAuthority) u := by
  obtain ⟨size, _, decoded⟩ := admitted
  rw [Grpc.methodCallback, Transport.Grpc.oneRequest_singleton, handle,
    Transport.Grpc.UnaryHandlerSpec.handler_eq]
  simp [handleSpec, Nat.not_lt.mpr size, decoded, different, EIO.pure_eq, wrongAuthority,
    Transport.Grpc.status_ok_iff]

/-- The exact error of this native client call when the mismatched
status is delivered. A route can still try another slot. -/
public theorem replacement {listener : ByteArray} {response : H2.Response} (admitted : Admitted authority scope after limit) (different : authority ≠ listener)
    (paired : Delivered authority scope after limit endpoint resolve wrongAuthority response s t) :
    methodCallback listener registry .page #[request authority scope after limit] u = .ok (ByteArray.empty, wrongAuthority) u ∧
    (Grpc.client authority endpoint resolve).page scope after limit s = .error (reason response) t :=
  ⟨mismatched admitted different, paired.failed admitted (by intro impossible; cases impossible)⟩

/-- The caller still uses the uncapped limit. A paired receipt need not
supply its final world; a successful body alone does not identify the cursor. -/
@[expose] public def Exchange (authority scope : ByteArray) (after : UInt64) (limit : Nat)
    (registry : ByteRegistry) (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s : World) : Prop :=
  ∃ t, Grpc.Exchange authority scope (.page after limit) registry endpoint resolve u v s t

/-- A successful client call returns exactly the provider's page, including
the empty case. No agreement with a retained history is assumed here. -/
public theorem Exchange.provider (exchange : Exchange authority scope after limit registry endpoint resolve u v s)
    (got : (Grpc.client authority endpoint resolve).page scope after limit s = .ok rows t) :
    registry.page scope after (min limit Grpc.maxPageSize) u = .ok rows v := by
  obtain ⟨_, paired⟩ := exchange
  exact paired.provider got

/-- Protect the whole prefix through the next row. If the provider serves
the page of an applied cut, a successful one-row continuation must return
that row, with its issuing Register invocation, even after promotion. -/
public theorem Exchange.retained {calls : List Invocation} (cuts : ∀ sc, Promotion.Cut (Issued authority calls) sc)
    {before} {prior : List (ByteArray × Run ByteArray ByteArray)} {row : Entry}
    (steps : Relation.ReflTransGen (Promotion.Step (Issued authority calls) scope) before (cuts scope).active)
    (protectedRow : prior ++ [row] <+: before.protectedLog) (exchange : Exchange authority scope (cursor prior) 1 registry endpoint resolve u v s)
    (got : (Grpc.client authority endpoint resolve).page scope (cursor prior) 1 s = .ok rows t)
    (served : registry.page scope (cursor prior) 1 u = .ok (observe (Promotion.snapshot cuts) (.page scope (cursor prior) 1)) v) :
    rows = #[row] ∧ Issued authority calls ⟨⟨(scope, row.1), row.2.request⟩, row.2.binding⟩ row.2.attempt := by
  have kept := protectedRow.trans ((Promotion.projection (Issued authority calls) scope).served_prefix_of_steps steps (cuts scope).served)
  rw [next_after_prefix (Promotion.snapshot cuts) scope prior row kept] at served
  exact ⟨(EST.Out.ok.inj ((exchange.provider got).symm.trans served)).1, (cuts scope).origin (kept.subset (by simp))⟩

end Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page
