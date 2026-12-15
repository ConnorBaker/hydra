import HydraRegistryRpcLaws.JobsetRunRegistry.Inventory

/-! A bounded Page call on the trigger registry. A successful exchange can
identify the page this provider returned. Agreement with an applied prefix
is a separate provider obligation. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page

open Hydra.Protocol.JobsetRegistryRead
open Hydra.Protocol.JobsetRegistration
open Hydra.Transport.Grpc (AddressResolver oneRequest)
open Hydra.Controller.JobsetRunRegistry.Grpc (ByteRegistry ObservedRows)
open private handle execute Grpc.Method.page Grpc.Command.page Grpc.Method.decode
  Grpc.Result.observed maxRequestBytes encodeCommand encodeReply
  from HydraRegistryRpc.JobsetRunRegistry.Grpc

local notation "Entry" => ByteArray × Run ByteArray ByteArray
local notation "Rows" => Array (ByteArray × Run ByteArray ByteArray)
local notation "View" => Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Token" => ST.Internal.Void IO.RealWorld

def callback (authority : ByteArray) (registry : ByteRegistry) :=
  oneRequest (handle authority registry Grpc.Method.page)

theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Hydra.Transport.Grpc.Routes.lookup (Inventory.listener authority registry)
      "/hydra.registry.v1.JobsetRunRegistry/Page" = some (.clientStream (callback authority registry)) := by
  rfl

def request (authority scope : ByteArray) (after : UInt64) (limit : Nat) :=
  encodeCommand authority scope (Grpc.Command.page after limit)

/-- The caller supplies the original limit. The listener decodes the capped limit. -/
def Admitted (authority scope : ByteArray) (after : UInt64) (limit : Nat) : Prop :=
  (request authority scope after limit).size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
  Grpc.Method.decode Grpc.Method.page (request authority scope after limit) =
    .ok (authority, scope, Grpc.Command.page after (min limit Grpc.maxPageSize))

variable {authority scope body : ByteArray} {registry : ByteRegistry}
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : Token}
  {after : UInt64} {limit : Nat} {rows : Rows}

/-- The installed Page callback can return a successful body exactly when
the effective width fits, the provider answers this cursor, and encoding
that entire answer succeeds. The callback returns the provider's world. -/
theorem callback_ok_iff
    (admitted : Admitted authority scope after limit) :
    callback authority registry #[request authority scope after limit] u = .ok (body, .ok) v ↔
      registry.pageCeiling.any (fun cap => cap.val < min limit Grpc.maxPageSize) = false ∧
      ∃ found, registry.page scope after (min limit Grpc.maxPageSize) u = .ok found v ∧
        encodeReply authority scope Grpc.Result.observed found = .ok body := by
  obtain ⟨size, named, decoded⟩ := admitted
  simp only [callback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size,
    ite_false, decoded, named, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true]
  have liftBind {α β} (x : BaseIO α) (k : α → IO β) :
      (liftM x >>= k) u = k (x u).val (x u).state := rfl
  simp only [execute, liftBind, EIO.toBaseIO]
  cases exceeds : registry.pageCeiling.any (fun cap => cap.val < min limit Grpc.maxPageSize) with
  | true =>
    simp only [ite_true, Bool.true_eq_false, false_and, iff_false]
    intro impossible
    cases impossible
  | false =>
    simp only [Bool.false_eq_true, ite_false, true_and]
    erw [EST.bind_apply]
    cases port : registry.page scope after (min limit Grpc.maxPageSize) u with
    | error e w =>
      constructor
      · intro impossible; cases impossible
      · rintro ⟨_, impossible, _⟩; cases impossible
    | ok answer w =>
      have runPure {α} (a : α) (z : Token) : (pure a : IO α) z = .ok a z := rfl
      simp only [runPure]
      constructor
      · intro sent
        cases encoded : encodeReply authority scope Grpc.Result.observed answer <;>
          rw [encoded] at sent <;> cases sent
        exact ⟨_, rfl, encoded⟩
      · rintro ⟨found, same, encoded⟩
        cases same
        rw [encoded]
        rfl

theorem invoked
    (admitted : Admitted authority scope after limit)
    (sent : callback authority registry #[request authority scope after limit] u = .ok (body, .ok) v) :
    ∃ found, registry.page scope after (min limit Grpc.maxPageSize) u = .ok found v ∧
      encodeReply authority scope Grpc.Result.observed found = .ok body := by
  exact ((callback_ok_iff admitted).mp sent).2

/-- Pair this invocation with the body consumed by this call and require
faithful decoding of its successful reply. The body alone omits the cursor. -/
structure Exchange (authority scope : ByteArray) (after : UInt64) (limit : Nat)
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
theorem Exchange.provider
    (exchange : Exchange authority scope after limit registry endpoint resolve u v s)
    (got : (Grpc.client authority endpoint resolve).page scope after limit s = .ok rows t) :
    registry.page scope after (min limit Grpc.maxPageSize) u = .ok rows v := by
  obtain ⟨body, sent, ⟨_, received⟩, codec⟩ := exchange.transferred
  obtain ⟨found, port, encoded⟩ := invoked exchange.valid sent
  obtain ⟨_, _, other, ⟨_, read⟩, decoded⟩ := Grpc.client_page got
  cases (EST.Out.ok.inj (read.symm.trans received)).1
  rw [(decoded found).mp (codec found port encoded)]
  exact port

/-- The projected exchange holds exactly when the actual invocation returned
the required page of this snapshot. -/
theorem Exchange.projected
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
theorem Exchange.at_cut {calls : List Invocation}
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
theorem Exchange.retained {calls : List Invocation}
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
theorem changed_prefix (scope a b x y : ByteArray) (apart : a ≠ b) (changed : x ≠ y) :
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
