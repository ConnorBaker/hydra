module

public import HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import all HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import all HydraRegistryRpcLaws.JobsetRunRegistry.Observation
import all HydraTransport.Grpc
import HydraSemantics.KeysetScan
public import HydraFoundationProof.WP

/-! A bounded Page call on the trigger registry. A successful exchange can
identify the page this provider returned. Agreement with an applied prefix
is a separate provider obligation. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page

open Hydra.Protocol.JobsetRegistryRead
open Hydra.Protocol.JobsetRegistration
open Hydra.Transport.Grpc (AddressResolver)
open Hydra.Controller.JobsetRunRegistry.Grpc
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

local notation "Entry" => ByteArray × Run ByteArray ByteArray
local notation "Rows" => Array (ByteArray × Run ByteArray ByteArray)
local notation "View" => Snapshot ByteArray ByteArray ByteArray ByteArray

public def callback (authority : ByteArray) (registry : ByteRegistry) := Grpc.methodCallback authority registry .page

public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Hydra.Transport.Grpc.Routes.lookup (Inventory.listener authority registry) "/hydra.registry.v1.JobsetRunRegistry/Page" =
      some (.clientStream (callback authority registry)) := Grpc.listener_lookup authority registry .page

public def request (authority scope : ByteArray) (after : UInt64) (limit : Nat) := encodeCommand authority scope (Grpc.Command.page after limit)

/-- The caller supplies the original limit. The listener decodes the capped limit. -/
public def Admitted (authority scope : ByteArray) (after : UInt64) (limit : Nat) : Prop :=
  AdmittedCommand authority (request authority scope after limit) scope .page (.page after (min limit Grpc.maxPageSize))

variable {authority scope body : ByteArray} {registry : ByteRegistry}
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : World}
  {after : UInt64} {limit : Nat} {rows : Rows}

/-- The installed Page callback can return a successful body exactly when
the effective width fits, the provider answers this cursor, and encoding
that entire answer succeeds. The callback returns the provider's world. -/
public theorem callback_ok_iff
    (admitted : Admitted authority scope after limit) :
    callback authority registry #[request authority scope after limit] u = .ok (body, .ok) v ↔
      registry.pageCeiling.any (fun cap => cap.val < min limit Grpc.maxPageSize) = false ∧
      ∃ found, registry.page scope after (min limit Grpc.maxPageSize) u = .ok found v ∧
        encodeReply authority scope Grpc.Result.observed found = .ok body := by
  unfold callback; rw [Grpc.callback_ok_iff admitted]; unfold execute; dsimp only
  constructor
  · rintro ⟨result, entries, h, henc⟩; apply Triple.of_ok h; vcgen <;> simp_all
  · rintro ⟨hfits, found, port, enc⟩; exact ⟨.observed, found, Triple.ok_of (by vcgen <;> simp_all), enc⟩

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
    callback authority registry #[request authority scope after limit] u =
      .ok (ByteArray.empty, status) v ∧ status.code ≠ .ok := by
  refine ⟨Triple.ok_of ?_, by cases failure <;> intro h <;> cases h⟩
  rw [callback, Grpc.methodCallback, Hydra.Transport.Grpc.oneRequest_singleton, Grpc.handle_admitted admitted]
  unfold execute; dsimp only; vcgen <;> cases failure <;> simp_all

/-- The bounded request on the selected connection, including the Page
method and the exact exclusive cursor. -/
public def sendPage (ep : Grpc.Endpoint) (connection : H2.ClientConn) (authority scope : ByteArray)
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

/-- Any receive failure, including an unrelated transport error, is
passed through unchanged. This alone does not identify its source. -/
private theorem client_error {cause : IO.Error} (received : receive authority endpoint resolve scope (Grpc.Command.page after limit) s = .error cause t) :
    (Grpc.client authority endpoint resolve).page scope after limit s = .error cause t := by
  unfold Grpc.client Grpc.observed call; dsimp only; exact EIO.bind_of_error _ (EIO.bind_of_error _ (EIO.bind_of_error _ received))

private theorem Delivered.failed {response : H2.Response} (paired : Delivered authority scope after limit endpoint resolve status response s t)
    (admitted : Admitted authority scope after limit) (bad : status.code ≠ .ok) :
    (Grpc.client authority endpoint resolve).page scope after limit s = .error (reason response) t := by
  obtain ⟨ep, w, bound, start, connection, a, b, selected, time, arrived, code, forward⟩ := paired
  have forwarded := forward response b arrived; rw [rejected (code ▸ bad)] at forwarded; apply client_error
  obtain ⟨size, named, _⟩ := admitted; unfold request at size; unfold receive
  simp only [named, size, Bool.not_false, decide_true, Bool.and_self, ite_true, Command.method, Method.name, service, Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore_eq]
  exact (EIO.bind_of_ok _ selected).trans ((EIO.bind_of_ok _ time).trans forwarded)

/-- Delivery of the refusal code gives the exact error, using the
message seen in the response. No message fidelity is presumed. -/
public theorem Refusal.failed {response : H2.Response} (admitted : Admitted authority scope after limit)
    (failure : Refusal scope after limit authority registry u status v) (paired : Delivered authority scope after limit endpoint resolve status response s t) :
    callback authority registry #[request authority scope after limit] u = .ok (ByteArray.empty, status) v ∧
    (Grpc.client authority endpoint resolve).page scope after limit s = .error (reason response) t :=
  let ⟨sent, bad⟩ := failure.sent admitted; ⟨sent, paired.failed admitted bad⟩

public def wrongAuthority : _root_.Grpc.Status := { code := .failedPrecondition, message := "different trigger registry authority" }

/-- An admitted request delivered to a listener with a different wire
name fails before storage. The two names can include distinct retained
attachment identities even for one logical name and one path. -/
public theorem mismatched {listener : ByteArray} (admitted : Admitted authority scope after limit) (different : authority ≠ listener) :
    callback listener registry #[request authority scope after limit] u = .ok (ByteArray.empty, wrongAuthority) u := by
  obtain ⟨size, _, decoded⟩ := admitted
  simp only [callback, Grpc.methodCallback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size, ite_false, decoded, beq_eq_false_iff_ne.mpr different, Bool.and_false, Bool.false_eq_true]
  exact EIO.pure_eq _ _

/-- The exact error of this native client call when the mismatched
status is delivered. A route can still try another slot. -/
public theorem replacement {listener : ByteArray} {response : H2.Response} (admitted : Admitted authority scope after limit) (different : authority ≠ listener)
    (paired : Delivered authority scope after limit endpoint resolve wrongAuthority response s t) :
    callback listener registry #[request authority scope after limit] u = .ok (ByteArray.empty, wrongAuthority) u ∧
    (Grpc.client authority endpoint resolve).page scope after limit s = .error (reason response) t :=
  ⟨mismatched admitted different, paired.failed admitted (by intro impossible; cases impossible)⟩

public theorem invoked (admitted : Admitted authority scope after limit) (sent : callback authority registry #[request authority scope after limit] u = .ok (body, .ok) v) :
    ∃ found, registry.page scope after (min limit Grpc.maxPageSize) u = .ok found v ∧ encodeReply authority scope Grpc.Result.observed found = .ok body :=
  ((callback_ok_iff admitted).mp sent).2

/-- Pair this invocation with the body consumed by this call and require
faithful decoding of its successful reply. The body alone omits the cursor. -/
@[expose] public def Exchange (authority scope : ByteArray) (after : UInt64) (limit : Nat)
    (registry : ByteRegistry) (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s : World) : Prop :=
  ReadExchange authority scope .page (.page after (min limit Grpc.maxPageSize)) (request authority scope after limit)
    (registry.page scope after (min limit Grpc.maxPageSize)) id registry (Grpc.PageBody authority endpoint resolve scope after limit s) u v

/-- A successful client call returns exactly the provider's page, including
the empty case. No agreement with a retained history is assumed here. -/
public theorem Exchange.provider (exchange : Exchange authority scope after limit registry endpoint resolve u v s)
    (got : (Grpc.client authority endpoint resolve).page scope after limit s = .ok rows t) :
    registry.page scope after (min limit Grpc.maxPageSize) u = .ok rows v := by
  obtain ⟨_, sent, ⟨_, received⟩, codec⟩ := exchange.transferred; obtain ⟨found, port, encoded⟩ := invoked exchange.admitted sent
  obtain ⟨_, _, _, ⟨_, read⟩, decoded⟩ := Grpc.client_page got; cases (EST.Out.ok.inj (read.symm.trans received)).1
  rw [(decoded found).mp (codec found port encoded)]; exact port

/-- The projected exchange holds exactly when the actual invocation returned
the required page of this snapshot. -/
public theorem Exchange.projected (exchange : Exchange authority scope after limit registry endpoint resolve u v s)
    (got : (Grpc.client authority endpoint resolve).page scope after limit s = .ok rows t) (view : View) (old) :
    let q := Command.page (Trigger := ByteArray) scope after limit
    Hydra.Protocol.AuthorityCall.Projected (AcceptsNative view) q old [.request q, .response ⟨q, rows⟩] ↔
      registry.page scope after (min limit Grpc.maxPageSize) u = .ok (observe view (.page scope after (min limit Grpc.maxPageSize))) v := by
  rw [exchange.provider got]; simpa only [EST.Out.ok.injEq, and_true] using projected_page view scope after limit old rows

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
  have kept := protectedRow.trans (AuthorityPromotion.State.served_prefix_of_steps (Promotion.history steps) (cuts scope).served)
  rw [next_after_prefix (Promotion.snapshot cuts) scope prior row kept] at served
  exact ⟨(EST.Out.ok.inj ((exchange.provider got).symm.trans served)).1, (cuts scope).origin (kept.subset (by simp))⟩

/-- A paired Page and Register retry can use different listeners. Their
providers must serve the protected prefix and represent the active writer
of the same history, respectively. -/
public theorem Exchange.protected_retry {calls : List Invocation} {before epoch}
    {trigger candidate : ByteArray} {run : Run ByteArray ByteArray}
    (commit : Promotion.Commit (Issued authority calls) scope before epoch (trigger, run))
    (cuts : ∀ sc, Promotion.Cut (Issued authority calls) sc)
    (steps : Relation.ReflTransGen (Promotion.Step (Issued authority calls) scope)
      commit.protectedState (cuts scope).active)
    (exchange : Exchange authority scope (cursor before.writer.observation) 1 registry endpoint resolve u v s)
    (got : (Grpc.client authority endpoint resolve).page scope (cursor before.writer.observation) 1 s =
      .ok rows t)
    (served : registry.page scope (cursor before.writer.observation) 1 u =
      .ok (observe (Promotion.snapshot cuts) (.page scope (cursor before.writer.observation) 1)) v)
    {replacement} (active : Promotion.Represents replacement scope (cuts scope).active.writer.observation)
    {j : Invocation} {route : IO Grpc.Endpoint} {resolver : AddressResolver} {x y : World}
    (retry : RegisterExchange authority ⟨⟨(scope, trigger), run.request⟩, candidate⟩ j route resolver x y)
    (adapter : Corresponds j.registry j.start replacement ⟨⟨(scope, trigger), run.request⟩, candidate⟩) :
    rows = #[(trigger, run)] ∧
    (Grpc.client authority route resolver).ensure scope trigger run.request candidate x =
      .ok (.replayed run) y := by
  have kept := Promotion.protected_replay commit cuts steps replacement active candidate
  have seen : registry.page scope (cursor before.writer.observation) 1 u = .ok rows v := exchange.provider got
  exact ⟨(EST.Out.ok.inj (seen.symm.trans served)).1.trans kept.2.2.1,
    (retry.client adapter).trans (congrArg (fun p => EST.Out.ok p.1 y) kept.2.2.2.1)⟩

private def history (scope a b binding : ByteArray) (apart : a ≠ b) : View :=
  let first : Entry := (a, ⟨a, binding, ⟨1, 0⟩⟩)
  let last : Entry := (b, ⟨b, b, ⟨2, 0⟩⟩)
  let rows := fun sc => if sc = scope then [first, last] else []
  { rows
    positive := by intro sc row mem; by_cases eq : sc = scope <;> simp [rows, eq] at mem; rcases mem with rfl | rfl <;> simp [first, last, invocation]
    ordered := by intro sc; by_cases eq : sc = scope <;> simp [rows, eq, first, last, invocation]
    unique := by intro sc; by_cases eq : sc = scope <;> simp [rows, eq, first, last, apart]
    listing := fun sc => (rows sc).toArray
    complete := by simp }

end

end Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page
