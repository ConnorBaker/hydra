module

public import HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import all HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import all HydraRegistryRpcLaws.JobsetRunRegistry.Observation
import all HydraTransport.Grpc
import HydraFoundationProof.WP

/-! A bounded Page call on the trigger registry. A successful exchange can
identify the page this provider returned. Agreement with an applied prefix
is a separate provider obligation. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page

open Hydra.Protocol.JobsetRegistryRead
open Hydra.Protocol.JobsetRegistration
open Hydra.Transport.Grpc (AddressResolver oneRequest)
open Hydra.Controller.JobsetRunRegistry.Grpc

local notation "Entry" => ByteArray × Run ByteArray ByteArray
local notation "Rows" => Array (ByteArray × Run ByteArray ByteArray)
local notation "View" => Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_bind_error_of_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {a : α} {e : ε} {s u t : Hydra.WP.World}
    (hx : x s = .ok a u) (hk : k a u = .error e t) : (x >>= k) s = .error e t :=
  (Hydra.WP.EIO.bind_of_ok k hx).trans hk

private theorem eio_pure_refl {ε α : Type} (a : α) (s : Hydra.WP.World) :
    (Pure.pure a : EIO ε α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

private theorem eio_throw_refl {ε α : Type} (e : ε) (s : Hydra.WP.World) :
    (throw e : EIO ε α) s = .error e s :=
  Hydra.WP.Triple.error_of (by vcgen)

private theorem eio_throw_bind {ε α β : Type} (e : ε) (k : α → EIO ε β) (s : Hydra.WP.World) :
    (throw e >>= k) s = .error e s :=
  Hydra.WP.EIO.bind_of_error k (eio_throw_refl e s)

private theorem empty_forIn_io {β σ : Type} (init : σ)
    (f : β → σ → IO (ForInStep σ)) (s : Hydra.WP.World) :
    (forIn (#[] : Array β) init f) s = .ok init s := by
  have h : (forIn (#[] : Array β) init f) = Pure.pure init := rfl
  rw [h]
  exact eio_pure_refl _ _

private theorem io_ofExcept_ok_refl {α : Type} (a : α) (s : Hydra.WP.World) :
    IO.ofExcept (.ok a : Except String α) s = .ok a s := by
  apply Hydra.WP.Triple.ok_of
  vcgen
  all_goals grind

private theorem eio_triple_pure_ok_eq {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem eio_toBaseIO_bind {ε α β : Type} (x : EIO ε α) (k : Except ε α → IO β) (u : Token) :
    (liftM (m := BaseIO) x.toBaseIO >>= k) u =
      match x u with
      | .ok a w => k (.ok a) w
      | .error e w => k (.error e) w := by
  have hlift : ∀ {γ : Type} (b : BaseIO γ) (s : Hydra.WP.World),
      (liftM (m := BaseIO) b : IO γ) s = .ok (b s).val (b s).state := by
    intro γ b s
    apply Hydra.WP.Triple.ok_of
    vcgen
    all_goals (cases hbs : b s; simp_all)
  rw [Hydra.WP.EIO.bind_of_ok k (hlift x.toBaseIO u)]
  cases hx : x u with
  | ok a w => rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr hx]
  | error e w => rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr hx]

end

public def callback (authority : ByteArray) (registry : ByteRegistry) :=
  oneRequest (handle authority registry Grpc.Method.page)

public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Hydra.Transport.Grpc.Routes.lookup (Inventory.listener authority registry)
      "/hydra.registry.v1.JobsetRunRegistry/Page" = some (.clientStream (callback authority registry)) := by
  rfl

public def request (authority scope : ByteArray) (after : UInt64) (limit : Nat) :=
  encodeCommand authority scope (Grpc.Command.page after limit)

/-- The caller supplies the original limit. The listener decodes the capped limit. -/
public def Admitted (authority scope : ByteArray) (after : UInt64) (limit : Nat) : Prop :=
  (request authority scope after limit).size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
  Grpc.Method.decode Grpc.Method.page (request authority scope after limit) =
    .ok (authority, scope, Grpc.Command.page after (min limit Grpc.maxPageSize))

variable {authority scope body : ByteArray} {registry : ByteRegistry}
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : Token}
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
  obtain ⟨size, named, decoded⟩ := admitted
  simp only [callback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size,
    ite_false, decoded, named, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true,
    execute, eio_toBaseIO_bind]
  cases exceeds : registry.pageCeiling.any (fun cap => cap.val < min limit Grpc.maxPageSize) with
  | true =>
    simp only [ite_true, eio_throw_bind, Bool.true_eq_false, false_and, iff_false]
    intro impossible
    obtain ⟨heq, _⟩ := eio_triple_pure_ok_eq impossible
    cases Prod.mk.inj heq |>.2
  | false =>
    simp only [Bool.false_eq_true, ite_false, true_and]
    cases port : registry.page scope after (min limit Grpc.maxPageSize) u with
    | error e w =>
      rw [Hydra.WP.EIO.bind_of_error _ port]
      dsimp only
      constructor
      · intro impossible
        obtain ⟨heq, _⟩ := eio_triple_pure_ok_eq impossible
        cases Prod.mk.inj heq |>.2
      · rintro ⟨_, impossible, _⟩; cases impossible
    | ok answer w =>
      rw [Hydra.WP.EIO.bind_of_ok _ port, eio_pure_refl]
      dsimp only
      constructor
      · intro sent
        cases encoded : encodeReply authority scope Grpc.Result.observed answer <;>
          rw [encoded] at sent <;> dsimp only at sent
        · obtain ⟨heq, _⟩ := eio_triple_pure_ok_eq sent
          cases Prod.mk.inj heq |>.2
        · obtain ⟨heq, rfl⟩ := eio_triple_pure_ok_eq sent
          cases heq
          exact ⟨_, rfl, encoded⟩
      · rintro ⟨found, same, encoded⟩
        cases same
        rw [encoded]
        dsimp only
        exact eio_pure_refl _ _


/-- The listener checks width before invoking storage. A suitable width
can still meet a provider outage or an unencodable complete answer. -/
public inductive Refusal (scope : ByteArray) (after : UInt64) (limit : Nat)
    (authority : ByteArray) (registry : ByteRegistry) (u : Token) :
    _root_.Grpc.Status → Token → Prop where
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
  obtain ⟨size, named, decoded⟩ := admitted
  simp only [callback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size,
    ite_false, decoded, named, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true,
    execute, eio_toBaseIO_bind]
  cases failure with
  | width tooWide =>
    simp only [tooWide, ite_true, eio_throw_bind]
    exact ⟨eio_pure_refl _ _, by intro impossible; cases impossible⟩
  | outage fits failed =>
    simp only [fits, Bool.false_eq_true, ite_false, Hydra.WP.EIO.bind_of_error _ failed]
    exact ⟨eio_pure_refl _ _, by intro impossible; cases impossible⟩
  | oversized fits answered large =>
    simp only [fits, Bool.false_eq_true, ite_false, Hydra.WP.EIO.bind_of_ok _ answered,
      eio_pure_refl]
    rw [large]
    dsimp only
    exact ⟨eio_pure_refl _ _, by intro impossible; cases impossible⟩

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
    (status : _root_.Grpc.Status) (response : H2.Response) (s t : Token) : Prop :=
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
  unfold decode Hydra.Transport.Grpc.unaryBody
  split
  · rename_i good
    exfalso
    apply bad
    generalize (_root_.Grpc.Client.statusFromHeaders response.headers response.trailers).code = c at *
    cases c <;> first | rfl | cases good
  · exact eio_throw_bind _ _ _

/-- Any receive failure, including an unrelated transport error, is
passed through unchanged. This alone does not identify its source. -/
public theorem client_error {cause : IO.Error}
    (received : receive authority endpoint resolve scope (Grpc.Command.page after limit) s = .error cause t) :
    (Grpc.client authority endpoint resolve).page scope after limit s = .error cause t := by
  unfold Grpc.client
  dsimp only
  apply Hydra.WP.EIO.bind_of_error _
  unfold Grpc.observed
  apply Hydra.WP.EIO.bind_of_error _
  unfold call
  exact Hydra.WP.EIO.bind_of_error _ received

private theorem Delivered.failed {response : H2.Response}
    (paired : Delivered authority scope after limit endpoint resolve status response s t)
    (admitted : Admitted authority scope after limit) (bad : status.code ≠ .ok) :
    (Grpc.client authority endpoint resolve).page scope after limit s = .error (reason response) t := by
  obtain ⟨ep, w, bound, start, connection, a, b, selected, time, arrived, code, forward⟩ := paired
  have forwarded := forward response b arrived
  rw [rejected (code ▸ bad)] at forwarded
  apply client_error
  obtain ⟨size, named, _⟩ := admitted
  unfold request at size
  unfold receive
  simp only [named, size, Bool.not_false, decide_true, Bool.and_self, ite_true, Command.method,
    Method.name, service, Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore_eq]
  exact eio_bind_error_of_ok selected (eio_bind_error_of_ok time forwarded)

/-- Delivery of the refusal code gives the exact error, using the
message seen in the response. No message fidelity is presumed. -/
public theorem Refusal.failed {response : H2.Response}
    (admitted : Admitted authority scope after limit)
    (failure : Refusal scope after limit authority registry u status v)
    (paired : Delivered authority scope after limit endpoint resolve status response s t) :
    callback authority registry #[request authority scope after limit] u = .ok (ByteArray.empty, status) v ∧
    (Grpc.client authority endpoint resolve).page scope after limit s = .error (reason response) t := by
  obtain ⟨sent, bad⟩ := failure.sent admitted
  exact ⟨sent, paired.failed admitted bad⟩

public def wrongAuthority : _root_.Grpc.Status :=
  { code := .failedPrecondition, message := "different trigger registry authority" }

/-- An admitted request delivered to a listener with a different wire
name fails before storage. The two names can include distinct retained
attachment identities even for one logical name and one path. -/
public theorem mismatched {listener : ByteArray}
    (admitted : Admitted authority scope after limit) (different : authority ≠ listener) :
    callback listener registry #[request authority scope after limit] u =
      .ok (ByteArray.empty, wrongAuthority) u := by
  obtain ⟨size, _, decoded⟩ := admitted
  simp only [callback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size,
    ite_false, decoded, beq_eq_false_iff_ne.mpr different, Bool.and_false, Bool.false_eq_true]
  exact eio_pure_refl _ _

/-- The exact error of this native client call when the mismatched
status is delivered. A route can still try another slot. -/
public theorem replacement {listener : ByteArray} {response : H2.Response}
    (admitted : Admitted authority scope after limit) (different : authority ≠ listener)
    (paired : Delivered authority scope after limit endpoint resolve wrongAuthority response s t) :
    callback listener registry #[request authority scope after limit] u =
      .ok (ByteArray.empty, wrongAuthority) u ∧
    (Grpc.client authority endpoint resolve).page scope after limit s = .error (reason response) t :=
  ⟨mismatched admitted different, paired.failed admitted (by intro impossible; cases impossible)⟩

/-- Without request pairing, passing a successful scoped empty body
from another cursor through the receive boundary suffices. Width and
ordering checks admit zero rows at every cursor. -/
public theorem empty_of_body
    (received : receive authority endpoint resolve scope (Grpc.Command.page after limit) s = .ok body t)
    (empty : ObservedRows authority scope body #[]) :
    (Grpc.client authority endpoint resolve).page scope after limit s = .ok #[] t := by
  unfold Grpc.client
  dsimp only
  refine io_bind_ok.mpr ⟨#[], t, ?_, ?_⟩
  · unfold Grpc.observed
    refine io_bind_ok.mpr ⟨(Grpc.Result.observed, #[]), t, ?_, eio_pure_refl _ _⟩
    unfold call
    refine io_bind_ok.mpr ⟨_, _, received, ?_⟩
    unfold ObservedRows at empty
    rw [empty]
    exact io_ofExcept_ok_refl _ _
  · refine io_bind_ok.mpr ⟨after, t, empty_forIn_io _ _ _, ?_⟩
    unfold checkBatch
    split
    · exact eio_pure_refl _ _
    · have : Grpc.distinct #[] = true := by decide
      simp_all

public theorem invoked
    (admitted : Admitted authority scope after limit)
    (sent : callback authority registry #[request authority scope after limit] u = .ok (body, .ok) v) :
    ∃ found, registry.page scope after (min limit Grpc.maxPageSize) u = .ok found v ∧
      encodeReply authority scope Grpc.Result.observed found = .ok body := by
  exact ((callback_ok_iff admitted).mp sent).2

/-- Pair this invocation with the body consumed by this call and require
faithful decoding of its successful reply. The body alone omits the cursor. -/
public structure Exchange (authority scope : ByteArray) (after : UInt64) (limit : Nat)
    (registry : ByteRegistry) (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver)
    (u v s : Token) : Prop where
  /-- Admission recovers the requested authority, scope, cursor and capped limit. -/
  valid : Admitted authority scope after limit
  /-- The caller consumes the reply to this callback. Its codec must
  recover the exact entries returned by this provider invocation. -/
  transferred : ∃ body,
    callback authority registry #[request authority scope after limit] u = .ok (body, .ok) v ∧
    Grpc.PageBody authority endpoint resolve scope after limit s body ∧
    ∀ found, registry.page scope after (min limit Grpc.maxPageSize) u = .ok found v →
      encodeReply authority scope Grpc.Result.observed found = .ok body →
      ObservedRows authority scope body found

/-- A successful client call returns exactly the provider's page, including
the empty case. No agreement with a retained history is assumed here. -/
public theorem Exchange.provider
    (exchange : Exchange authority scope after limit registry endpoint resolve u v s)
    (got : (Grpc.client authority endpoint resolve).page scope after limit s = .ok rows t) :
    registry.page scope after (min limit Grpc.maxPageSize) u = .ok rows v := by
  obtain ⟨body, sent, ⟨_, received⟩, codec⟩ := exchange.transferred
  obtain ⟨found, port, encoded⟩ := invoked exchange.valid sent
  obtain ⟨_, _, other, ⟨_, read⟩, decoded⟩ := Grpc.client_page got
  cases (EST.Out.ok.inj (read.symm.trans received)).1
  rw [(decoded found).mp (codec found port encoded)]
  exact port

/-- The same method, authority, scope and width do not suffice. An
empty answer from a different cursor can pass every local check while
contradicting the actual nonempty provider read. -/
public theorem crossed_empty {other : UInt64} {a b : Token}
    (old : Admitted authority scope other limit)
    (fits : registry.pageCeiling.any (fun cap => cap.val < min limit Grpc.maxPageSize) = false)
    (tail : registry.page scope other (min limit Grpc.maxPageSize) a = .ok #[] b)
    (encoded : encodeReply authority scope Grpc.Result.observed #[] = .ok body)
    (decoded : ObservedRows authority scope body #[])
    (current : registry.page scope after (min limit Grpc.maxPageSize) u = .ok rows v)
    (nonempty : rows ≠ #[])
    (received : receive authority endpoint resolve scope (Grpc.Command.page after limit) s = .ok body t) :
    callback authority registry #[request authority scope other limit] a = .ok (body, .ok) b ∧
    (Grpc.client authority endpoint resolve).page scope after limit s = .ok #[] t ∧
    ¬ Exchange authority scope after limit registry endpoint resolve u v s := by
  have accepted := empty_of_body received decoded
  refine ⟨(callback_ok_iff old).mpr ⟨fits, _, tail, encoded⟩, accepted, fun paired => ?_⟩
  exact nonempty (EST.Out.ok.inj (current.symm.trans (paired.provider accepted))).1

/-- The projected exchange holds exactly when the actual invocation returned
the required page of this snapshot. -/
public theorem Exchange.projected
    (exchange : Exchange authority scope after limit registry endpoint resolve u v s)
    (got : (Grpc.client authority endpoint resolve).page scope after limit s = .ok rows t)
    (view : View) (old) :
    let q := Command.page (Trigger := ByteArray) scope after limit
    Hydra.Protocol.AuthorityCall.Projected (AcceptsNative view) q old [.request q, .response ⟨q, rows⟩] ↔
      registry.page scope after (min limit Grpc.maxPageSize) u = .ok (observe view (.page scope after (min limit Grpc.maxPageSize))) v := by
  rw [exchange.provider got]
  simpa only [EST.Out.ok.injEq, and_true] using projected_page view scope after limit old rows

/-- An empty reply means a zero request or no remaining registrations
in this applied cut. Each returned row has a matching invocation. -/
public theorem Exchange.at_cut {calls : List Invocation}
    (cuts : ∀ sc, Promotion.Cut (Issued authority calls) sc)
    (exchange : Exchange authority scope after limit registry endpoint resolve u v s)
    (got : (Grpc.client authority endpoint resolve).page scope after limit s = .ok rows t)
    (served : registry.page scope after (min limit Grpc.maxPageSize) u =
      .ok (observe (Promotion.snapshot cuts) (.page scope after (min limit Grpc.maxPageSize))) v) :
    (rows = #[] ↔ limit = 0 ∨ ∀ row ∈ (cuts scope).rows, invocation row ≤ after.toNat) ∧
    ∀ row ∈ rows,
      Issued authority calls ⟨⟨(scope, row.1), row.2.request⟩, row.2.binding⟩ row.2.attempt := by
  have same := (EST.Out.ok.inj ((exchange.provider got).symm.trans served)).1
  rw [same, observe, Recovery.page]
  have width : min limit Grpc.maxPageSize = 0 ↔ limit = 0 := by
    unfold Grpc.maxPageSize
    omega
  constructor
  · simp [← Array.toList_inj, List.take_eq_nil_iff, width,
      Recovery.pending, List.filter_eq_nil_iff, Promotion.snapshot]
  · intro row mem
    have selected := List.mem_of_mem_take (by simpa only [List.mem_toArray] using mem)
    exact (cuts scope).origin (List.mem_filter.mp selected).1

/-- Protect the whole prefix through the next row. If the provider serves
the page of an applied cut, a successful one-row continuation must return
that row, with its issuing Register invocation, even after promotion. -/
public theorem Exchange.retained {calls : List Invocation}
    (cuts : ∀ sc, Promotion.Cut (Issued authority calls) sc)
    {before} {prior : List (ByteArray × Run ByteArray ByteArray)} {row : Entry}
    (steps : Relation.ReflTransGen (Promotion.Step (Issued authority calls) scope) before (cuts scope).active)
    (protectedRow : prior ++ [row] <+: before.protectedLog)
    (exchange : Exchange authority scope (cursor prior) 1 registry endpoint resolve u v s)
    (got : (Grpc.client authority endpoint resolve).page scope (cursor prior) 1 s = .ok rows t)
    (served : registry.page scope (cursor prior) 1 u =
      .ok (observe (Promotion.snapshot cuts) (.page scope (cursor prior) 1)) v) :
    rows = #[row] ∧
      Issued authority calls ⟨⟨(scope, row.1), row.2.request⟩, row.2.binding⟩ row.2.attempt := by
  have kept := protectedRow.trans (AuthorityPromotion.State.served_prefix_of_steps
    (Promotion.history steps) (cuts scope).served)
  have next := next_after_prefix (Promotion.snapshot cuts) scope prior row kept
  rw [next] at served
  have port : registry.page scope (cursor prior) 1 u = .ok rows v := exchange.provider got
  exact ⟨(EST.Out.ok.inj (port.symm.trans served)).1, (cuts scope).origin (kept.subset (by simp))⟩

/-- The accepted port call fixes a possible append at a represented writer
cut, even without delivery. The installed callback can still refuse to
encode the result. Protection of that append is a separate step. -/
public theorem commit_of_accepted {calls : List Invocation} {i : Invocation} {trigger submission binding : ByteArray}
    {before : AuthorityPromotion.State (ByteArray × Run ByteArray ByteArray)} {epoch : Nat}
    {run : Run ByteArray ByteArray} {writer} {finish : Token}
    (member : i ∈ calls)
    (request : Grpc.Admitted authority i.bytes scope trigger submission binding)
    (port : i.registry.ensure scope trigger submission binding i.start =
      .ok (.accepted run) finish)
    (adapter : Corresponds i.registry i.start writer ⟨⟨(scope, trigger), submission⟩, binding⟩)
    (represented : Promotion.Represents writer scope before.writer.observation)
    (fence : epoch = before.writer.epoch)
    (positive : 0 < invocation (trigger, run))
    (later : ∀ previous ∈ before.writer.observation, invocation previous < invocation (trigger, run)) :
    run.request = submission ∧ run.binding = binding ∧
    Promotion.Commit (Issued authority calls) scope before epoch (trigger, run) ∧
    ∃ handler, Hydra.Transport.Grpc.Routes.lookup (Inventory.listener authority i.registry)
      "/hydra.registry.v1.JobsetRunRegistry/Register" = some (.clientStream handler) ∧
      handler #[i.bytes] i.start =
        .ok (Grpc.registrationResponse authority scope trigger (.ok (.accepted run))) finish := by
  have accepted := adapter _ _ port
  have stored : (⟨submission, binding, run.attempt⟩ : Run ByteArray ByteArray) = run := by
    simp [Service.perform, Authority.perform] at accepted
    split at accepted <;> split at accepted <;> simp_all
    subst run
    rfl
  have issued : Issued authority calls ⟨⟨(scope, trigger), submission⟩, binding⟩ run.attempt := by
    refine ⟨i, member, request, ?_⟩
    intro answer last result
    have eq := (EST.Out.ok.inj (result.symm.trans port)).1
    exact eq.trans (congrArg _ stored.symm)
  refine ⟨congrArg Run.request stored.symm, congrArg Run.binding stored.symm,
    ⟨fence, ⟨_, writer, issued, rfl, represented, accepted⟩, positive, later⟩,
    oneRequest (Grpc.registerHandler authority i.registry), rfl, ?_⟩
  obtain ⟨_, _, effect, response⟩ := GrpcObservation.invoked (i := i) request
  rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr port] at effect
  cases effect
  exact response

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
    {j : Invocation} {route : IO Grpc.Endpoint} {resolver : AddressResolver} {x y : Token}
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
    positive := by
      intro sc row mem
      by_cases eq : sc = scope <;> simp [rows, eq] at mem
      rcases mem with rfl | rfl <;> simp [first, last, invocation]
    ordered := by
      intro sc
      by_cases eq : sc = scope <;> simp [rows, eq, first, last, invocation]
    unique := by
      intro sc
      by_cases eq : sc = scope <;> simp [rows, eq, first, last, apart]
    listing := fun sc => (rows sc).toArray
    complete := by simp }

/-- A nonempty continuation and Latest can agree even if the retained
trigger at the cursor has a different original binding. -/
public theorem changed_prefix (scope a b x y : ByteArray) (apart : a ≠ b) (changed : x ≠ y) :
    ∃ left right : View,
      observe left (.page scope 1 1) = #[(b, ⟨b, b, ⟨2, 0⟩⟩)] ∧
      observe right (.page scope 1 1) = observe left (.page scope 1 1) ∧
      observe left (.latest scope) = some (b, ⟨b, b, ⟨2, 0⟩⟩) ∧
      observe right (.latest scope) = observe left (.latest scope) ∧
      observe left (.lookup scope a) = some ⟨a, x, ⟨1, 0⟩⟩ ∧
      observe right (.lookup scope a) = some ⟨a, y, ⟨1, 0⟩⟩ ∧
      observe left (.lookup scope a) ≠ observe right (.lookup scope a) := by
  refine ⟨history scope a b x apart, history scope a b y apart, ?_⟩
  simp [observe, history, Recovery.page, Recovery.pending, invocation, changed]

end Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page
