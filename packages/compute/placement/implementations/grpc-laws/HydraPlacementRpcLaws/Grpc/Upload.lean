module

public import HydraPlacementRpc.Grpc.Upload
public import HydraPlacementRpcLaws.Grpc
public import HydraPlacementRpcLaws.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
public import HydraPlacementRpcLaws.Grpc.Upload.History
public import HydraPlacementLaws.Protocol.PlacementUpload
public import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
import HydraFoundation.Hex
import HydraFoundationProof.Hex
import HydraTransportLaws.Proto.Strict
import Std.Data.HashMap.Lemmas
import all HydraPlacement.Snapshot
import all HydraPlacement.Upload
import all HydraPlacementLaws.Protocol.PlacementUpload
import all HydraPlacementRpc.Envelope
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpc.RemotePlanner
import all HydraPlacementRpc.Grpc.Upload
import all HydraPlacementRpc.Grpc.Upload.Client
import all HydraPlacementRpc.Grpc.Upload.Read
import all HydraPlacementRpc.Grpc.Upload.Delivery
import all HydraPlacementRpc.Grpc.Upload.Lifetime
import all HydraPlacementRpc.Grpc.Upload.Response
import all HydraPlacementRpc.Grpc.Upload.Server
import all HydraPlacementRpc.Grpc.Upload.Table
import all HydraPlacementRpc.Grpc.Upload.Transaction
import all HydraPlacementRpcLaws.Grpc
import all HydraPlacementRpcLaws.Grpc.Routes
import all HydraPlacementRpcLaws.Grpc.Upload.History
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Routes
import all HydraTransportLaws.Grpc.Unary
import all Grpc.Health
import all HydraSessions.RequestReply
import all Grpc.Server
import all Init.Control.Except
import all Init.Data.Nat.ToString

/-! Direct refinement and safety proofs for positional placement upload:
client trace and session correspondence, interruption and budget bounds,
server allocation uniqueness, ordered input assembly, solve/publish/read
provenance, and cleanup/release ownership. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload (Header Page assemble assemble_position positioned positioned_unique)
open Hydra.Scheduler.Envelope (Limits)
open hydra_scheduler_v1 (UploadHeader UploadInputPage UploadPosition UploadAck UploadOutputPage UploadId UploadRead)
open Read (World Call)
open Lifetime (Entries Entry Outcome Step)
open Relation (ReflTransGen)
open Hydra.WP.EIO (bind_ok bind_of_ok bind_of_error bind_ok_iff pure_ok pure_eq)
open _root_.Grpc (Status)

/-! ## Client trace, session refinement, budgets, and interruptions -/

namespace Client

open Hydra.Scheduler.Grpc (callNativeBefore headerValues)
open Hydra.Scheduler.Grpc.Unary (received)
open Proto.Wire (encodeVarint encodeString)
open Hydra.Transport.Proto.Size (varint_grows)
open Hydra.WP hiding World
open Std.WP
open scoped Hydra.WP

variable {call : Call} {token : String} {snapshot : Snapshot} {limits : Limits}
  {before after : World} {start next : Nat} {plan : Snapshot.Plan}

attribute [local spec high] Read.spec_run_ReaderT Read.spec_ofExcept_UploadM
attribute [local spec low] Read.spec_call_UploadM

@[local spec high]
private theorem spec_ofExcept_ExceptT {α : Type} (e : Except PlanError α)
    (post : α → World → Prop) (eposts : (PlanError → World → Prop) × (IO.Error → World → Prop)) :
    Triple (MonadExcept.ofExcept e : ExceptT PlanError IO α)
      (fun s => (∀ a, e = .ok a → post a s) ∧ (∀ err, e = .error err → eposts.1 err s)) post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => (Spec.call_ExceptT _ post eposts).le_wp s ?_
  cases e <;> exact ⟨fun _ _ h => by change (pure _ : EIO IO.Error _) s = _ at h; simp_all [EIO.pure_ok_iff],
    fun _ _ h => by change (pure _ : EIO IO.Error _) s = _ at h; simp_all [EIO.pure_ok_iff],
    fun _ _ h => (EIO.pure_error_absurd h).elim⟩

private theorem of_exceptT_run {ε ε' α : Type} {x : ExceptT ε (EIO ε') α} {a : Except ε α} {s t : World} {P : Prop}
    (h : x.run s = .ok a t) (ht : Triple x (· = s) (fun r u => .ok r = a → u = t → P)
      (fun err u => .error err = a → u = t → P, fun _ _ => True)) : P := by
  have hwp := (Spec.run_ExceptT x _ _).le_wp s (ht.le_wp s rfl); rw [Hydra.WP.EIO.wp_apply_eq, h] at hwp
  cases a <;> exact hwp rfl rfl

/-- One unary call and its decoded acknowledgment. -/
public def Acknowledged (call : Call) (method : String) (bytes : ByteArray)
    (before : World) (wire : UploadAck) (after : World) : Prop :=
  ∃ payload, call method bytes before = .ok (.ok payload) after ∧ decodeAck payload = .ok wire

section
set_option experimental.vcgen true

private theorem ack_ok {env : Read.UploadEnv} {method : String} {bytes : ByteArray} {wire : UploadAck}
    (ok : (ack method bytes env).run before = .ok (.ok wire) after) :
    Acknowledged env.call method bytes before wire after := by
  change (ReaderT.run (do let payload ← Read.callMethod method bytes; MonadExcept.ofExcept (decodeAck payload)) env).run before = _ at ok
  apply Triple.of_ExceptT_ok ok; vcgen; simp_all [Read.callMethod]; exact ⟨_, ‹_›, ‹_›⟩

end

private theorem check_ok {wire : UploadAck} {offset total : Nat}
    (ok : check wire token snapshot offset total = .ok ()) :
    wire = ⟨token, snapshot.id, toString offset, toString total⟩ := by
  cases wire; simp [check, Response.checkAck, Except.mapError] at ok; split at ok <;> simp_all

/-- Encoding in request order, independent of where the client flushes its buffer. -/
public def encode (snapshot : Snapshot) (rows : List Snapshot.Request) : ByteArray :=
  rows.foldl (fun acc row => acc ++ Grpc.encodeRequestEntry snapshot.resources row) ByteArray.empty

/-- Successful Append calls indexed by the offset of the first unsent request and partition. -/
public inductive Appends (call : Call) (token : String) (snapshot : Snapshot) :
    Nat → World → List (List Snapshot.Request) → World → Prop where
  /-- No more input pages. -/
  | nil {world offset} : Appends call token snapshot offset world [] world
  /-- One nonempty page with the exact advancing acknowledgment. -/
  | cons {offset before mid after rows tail}
      (positive : 0 < rows.length)
      (accepted : Acknowledged call "Append"
        (UploadInputPage.encode ⟨token, toString offset, encode snapshot rows⟩) before
        ⟨token, snapshot.id, toString (offset + rows.length), toString snapshot.requests.size⟩ mid)
      (rest : Appends call token snapshot (offset + rows.length) mid tail after) :
      Appends call token snapshot offset before (rows :: tail) after

/-- Every acknowledged input partition advances by at least one request. -/
public theorem Appends.positive {inputs : List (List Snapshot.Request)}
    (calls : Appends call token snapshot start before inputs after) :
    ∀ rows ∈ inputs, 0 < rows.length := by
  induction calls with | nil => simp | cons positive _ _ ih => simpa using And.intro positive ih

/-- Every accepted result page advances by at least one selection. -/
public theorem reads_positive {pages : List Response.Page} {extent offset : Nat}
    (aligned : Response.Contiguous token snapshot.id extent offset pages) :
    ∀ rows ∈ pages.map (·.rows.toList), 0 < rows.length := by
  induction pages generalizing offset with
  | nil => simp
  | cons _ _ ih => obtain ⟨_, positive, rest⟩ := aligned; simpa [Array.length_toList] using And.intro positive (ih rest)

section
set_option experimental.vcgen true

private theorem append_ok {rows : List Snapshot.Request}
    (ok : (appendPage start next (encode snapshot rows) { call, limits, token, snapshot }).run before =
      .ok (.ok ()) after) :
    Acknowledged call "Append" (UploadInputPage.encode ⟨token, toString start, encode snapshot rows⟩)
      before ⟨token, snapshot.id, toString next, toString snapshot.requests.size⟩ after := by
  apply Triple.of_ExceptT_ok ok; unfold appendPage; vcgen; simp_all +zetaDelta
  have hc := check_ok ‹_›; simp only [Nat.toString_eq_repr] at hc
  exact hc ▸ ack_ok ‹_›

end

private theorem send_trace {rows : List Snapshot.Request} {fuel envelope : Nat}
    (cursor : next = start + rows.length) (remaining : next + fuel = snapshot.requests.size)
    (ok : (send start next envelope (encode snapshot rows) fuel
      { call, limits, token, snapshot }).run before = .ok (.ok ()) after) :
    ∃ pages, Appends call token snapshot start before pages after ∧
      pages.flatten = rows ++ snapshot.requests.toList.drop next := by
  induction fuel generalizing rows before start next envelope with
  | zero =>
    rw [send] at ok; simp only [Nat.add_zero] at remaining; split at ok
    · subst next; exact ⟨[rows], .cons (by omega) (append_ok ok) .nil, by simp [remaining]⟩
    · obtain ⟨_, rfl⟩ := pure_ok ok; exact ⟨[], .nil, by simp [List.length_eq_zero_iff.mp (by omega : rows.length = 0), remaining]⟩
  | succ fuel ih =>
    have lt : next < snapshot.requests.size := by omega
    have remaining' : (next + 1) + fuel = snapshot.requests.size := by omega
    rw [List.drop_eq_getElem_cons (show next < snapshot.requests.toList.length by simpa using lt), Array.getElem_toList]
    rw [send] at ok; dsimp only at ok; rw [dite_eq_left lt] at ok; split at ok
    · simpa using ih (rows := rows ++ [snapshot.requests[next]]) (start := start) (by simp [cursor, Nat.add_assoc]) remaining' (by simpa [encode] using ok)
    · split at ok
      · obtain ⟨_, _, recvd, step⟩ := Hydra.WP.ExceptT.bind_ok (x := appendPage start next (encode snapshot rows) { call, limits, token, snapshot }) ok
        split at step
        · obtain ⟨pages, calls, eq⟩ := ih (rows := [snapshot.requests[next]]) (start := next) rfl remaining' (by simpa [encode] using step)
          subst next; exact ⟨rows :: pages, .cons (by omega) (append_ok recvd) calls, by simp [eq]⟩
        · cases (pure_ok step).1
      · cases (pure_ok ok).1

/-- The acknowledged request sequence assembles back to the offered snapshot. -/
public theorem sendPages_trace
    (ok : sendPages call limits token snapshot before = .ok (.ok ()) after) :
    ∃ pages, Appends call token snapshot 0 before pages after ∧
      Placement.Upload.assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩
        (Placement.Upload.position pages) = some snapshot := by
  obtain ⟨pages, calls, ordered⟩ :=
    send_trace (start := 0) (rows := []) (next := 0) (fuel := snapshot.requests.size)
      (envelope := overhead token 0) rfl (by simp) ok
  exact ⟨pages, calls, Placement.Upload.assemble_position snapshot pages (by simp [ordered])⟩

private theorem finish_ok {closed : UploadAck} {extent : Nat}
    (ok : finishExtent closed token snapshot = .ok extent) :
    extent ≤ snapshot.requests.size ∧
      closed = ⟨token, snapshot.id, toString 0, toString extent⟩ := by
  unfold finishExtent at ok; cases parsed : closed.total.toNat? with
  | none => simp [parsed] at ok
  | some n =>
    by_cases le : n ≤ snapshot.requests.size
    · cases h : check closed token snapshot 0 n <;> simp [parsed, le, h] at ok; cases ok; exact ⟨le, check_ok h⟩
    · simp [parsed, le] at ok; cases ok

/-- A successfully acknowledged input and Finish leading to the first Read world. -/
public def Submitted (call : Call) (snapshot : Snapshot) (before : World)
    (token : String) (extent : Nat) (startRead : World) : Prop :=
  tokenShape token = true ∧
  extent ≤ snapshot.requests.size ∧
  ∃ opened sealed pages,
    Acknowledged call "Begin" (header snapshot).encode before
      ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened ∧
    Appends call token snapshot 0 opened pages sealed ∧
    Placement.Upload.assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩
      (Placement.Upload.position pages) = some snapshot ∧
    Acknowledged call "Finish"
      (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed
      ⟨token, snapshot.id, toString 0, toString extent⟩ startRead

variable {endpoint : Endpoint} {deadline : Nat} {outcome : Except PlanError Snapshot.Plan}

/-- The cleanup invocation can report a failure; no acknowledgment is required. -/
public def Cleanup (endpoint : Endpoint) (deadline : Nat) (token : String) (before after : World) : Prop :=
  ∃ now middle reply, (liftM IO.monoMsNow : IO Nat) before = .ok now middle ∧
    endpoint (min deadline (now + 250)) "Release" (UploadId.encode ⟨token⟩) middle =
      .ok reply after

private theorem acceptBegin_ok {wire : UploadAck} {opened : Opened snapshot}
    (ok : acceptBegin snapshot wire = .ok opened) : opened.wire = wire := by
  unfold acceptBegin at ok; split at ok <;> [split at ok <;> cases ok; contradiction]; rfl

/-- Ordinary returns use a handle only after the complete Begin check. -/
public inductive Return (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot) (limits : Limits)
    (before : World) : Except PlanError Snapshot.Plan → World → Prop where
  /-- Reject invalid input locally. -/
  | invalid {cause}
      (rejected : snapshot.validate ⟨snapshot.id, #[]⟩ = .error cause) :
      Return endpoint deadline snapshot limits before (.error (.invalidRequest cause)) before
  /-- Begin did not return a decoded acknowledgment. -/
  | failed {cause after}
      (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
      (failure : (ack "Begin" (header snapshot).encode
        { call := endpoint deadline, limits, snapshot }).run before = .ok (.error cause) after) :
      Return endpoint deadline snapshot limits before (.error cause) after
  /-- An uncorrelated acknowledgment stops at Begin, including for cleanup. -/
  | rejected {wire cause after}
      (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
      (recvd : Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before wire after)
      (bad : acceptBegin snapshot wire = .error cause) :
      Return endpoint deadline snapshot limits before (.error cause) after
  /-- Cleanup uses the checked handle even after a failed exchange. -/
  | attempted {opened : Opened snapshot} {mid last outcome after}
      (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
      (recvd : Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before opened.wire mid)
      (body : exchange (endpoint deadline) limits opened mid = .ok outcome last)
      (cleanup : Cleanup endpoint deadline opened.wire.upload_id last after) :
      Return endpoint deadline snapshot limits before outcome after

section
set_option experimental.vcgen true

/-- An ordinary return stops before acquiring a handle or invokes cleanup after the exchange. -/
public theorem run_return (ok : run endpoint deadline snapshot limits before = .ok outcome after) :
    Return endpoint deadline snapshot limits before outcome after := by
  unfold run at ok; apply of_exceptT_run ok
  vcgen <;> cases h : snapshot.validate ⟨snapshot.id, #[]⟩ <;> simp_all +zetaDelta [Except.mapError, EIO.pure_eq] <;> subst_vars
  all_goals first
    | exact .invalid ‹_› | exact .failed ‹_› ‹_› | exact .rejected ‹_› (ack_ok ‹_›) ‹_›
    | exact .attempted (opened := ‹_›) ‹_› (by rw [acceptBegin_ok ‹_›]; exact ack_ok ‹_›) ‹_› ⟨_, _, _, by rw [Hydra.WP.EIO.lift_BaseIO_eq, ‹IO.monoMsNow _ = _›], ‹_›⟩

/-- A successful caller has the entire input exchange, read loop, and cleanup attempt. -/
public theorem run_success (ok : run endpoint deadline snapshot limits before = .ok (.ok plan) after) :
    snapshot.validate ⟨snapshot.id, #[]⟩ = .ok () ∧
    ∃ token extent startRead last,
      Submitted (endpoint deadline) snapshot before token extent startRead ∧
      Read.readPlan (endpoint deadline) token snapshot extent startRead = .ok (.ok plan) last ∧
      Cleanup endpoint deadline token last after := by
  cases run_return ok with
  | @attempted opened mid last _ _ valid recvd body cleanup =>
    have ⟨extent, startRead, sub, read⟩ : ∃ extent startRead,
        Submitted (endpoint deadline) snapshot before opened.wire.upload_id extent startRead ∧
        Read.readPlan (endpoint deadline) opened.wire.upload_id snapshot extent startRead = .ok (.ok plan) last := by
      unfold exchange at body; apply Triple.of_ExceptT_ok body
      show Triple (ReaderT.run (do
        sendPagesM; let closed ← ack "Finish" (UploadPosition.mk opened.wire.upload_id (toString snapshot.requests.size)).encode
        let extent ← MonadExcept.ofExcept (finishExtent closed opened.wire.upload_id snapshot)
        monadLift (ExceptT.mk (Read.readPlan (endpoint deadline) opened.wire.upload_id snapshot extent))) _) _ _ _
      vcgen; simp_all
      obtain ⟨bound, echoed⟩ := finish_ok ‹finishExtent _ opened.wire.upload_id snapshot = .ok _›
      obtain ⟨pages, calls, assembled⟩ := sendPages_trace (call := endpoint deadline) (limits := limits) (token := opened.wire.upload_id) (snapshot := snapshot) ‹_›
      exact ⟨_, _, ⟨opened.shape, bound, mid, _, pages, by rw [← check_ok opened.matched]; exact recvd, calls, assembled,
        by rw [← echoed]; exact ack_ok ‹(ack "Finish" _ _).run _ = .ok (.ok _) _›⟩, ‹Read.readPlan (endpoint deadline) opened.wire.upload_id snapshot _ _ = .ok (.ok plan) last›⟩
    exact ⟨valid, opened.wire.upload_id, extent, startRead, last, sub, read, cleanup⟩

end

/-! ### Wire size bounds and Finish field checks -/

private theorem varint_size (a b : ByteArray) (n : UInt64) :
    (encodeVarint a n).size + b.size = a.size + (encodeVarint b n).size := by
  fun_induction encodeVarint a n generalizing b
  · rename_i _ _ small; rw [encodeVarint, dite_eq_left small]; simp [Nat.add_comm, Nat.add_left_comm]
  · rename_i _ v _ large ih
    conv_rhs => rw [encodeVarint, dite_eq_right large]
    have h := ih (b.push ((v.toUInt8 &&& 0x7f) ||| 0x80)); simp only [ByteArray.size_push] at h ⊢; omega

private theorem field_size (acc : ByteArray) (field : Nat) (bytes : ByteArray) :
    (Proto.Wire.encodeBytes acc field bytes).size = acc.size + Grpc.fieldBytes field bytes.size := by
  have key := varint_size acc ByteArray.empty ((field <<< 3) + Proto.Wire.WireType.lengthDelimited.toNat).toUInt64
  have len := varint_size (Proto.Wire.encodeKey acc field .lengthDelimited)
    (Proto.Wire.encodeKey ByteArray.empty field .lengthDelimited) bytes.size.toUInt64
  simp only [Proto.Wire.encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append, Grpc.fieldBytes,
    Proto.Wire.encodeKey, ByteArray.size_empty] at *; omega

/-- Generated Append encoder omits an empty requests field; nonempty batches add `fieldBytes 3`. -/
public theorem append_size (token : String) (offset : Nat) (packed : ByteArray) :
    (UploadInputPage.encode ⟨token, toString offset, packed⟩).size =
      overhead token offset + (if packed.isEmpty then 0 else Grpc.fieldBytes 3 packed.size) := by
  simp only [overhead, UploadInputPage.encode, Nat.toString_eq_repr,
    String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run,
    show ByteArray.empty.isEmpty = true from rfl, Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> cases packed.isEmpty <;> simp [pure, field_size]

/-- The Read budget wrapper attaches `field 3` with the client's reply ceiling. -/
public theorem withReadBudget_request (limits : Limits) (call : Call)
    (token : String) (offset : Nat) :
    withReadBudget limits call "Read" (UploadPosition.encode ⟨token, toString offset⟩) =
      call "Read" (UploadRead.encode ⟨token, toString offset, toString limits.replyBytes⟩) := by
  simp only [withReadBudget, ite_true, UploadPosition.encode, UploadRead.encode,
    Nat.toString_eq_repr, String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, Id.run]
  split <;> rfl

section
set_option experimental.vcgen true

/-! ### Client totality and cleanup preservation -/

private abbrev Checked (call : Call) : Prop :=
  ∀ m b e s t, call m b s = .error e t → False

end

/-! ### Client session, protocol refinement, and error classification -/

/-- Matching producer, codec, and same-generation Read evidence for a submission. -/
public def Matches (produces : Placement.Service.Producer) (call : Call) (snapshot : Snapshot)
    (before : World) : Prop :=
  ∀ token extent startRead, Submitted call snapshot before token extent startRead →
    ∃ retained time, produces snapshot retained ∧ retained.snapshotId = snapshot.id ∧
      Delivery.Codec snapshot retained ∧
      Delivery.Matched call token snapshot startRead extent
        ⟨⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩, time,
          .finished (.ok (Delivery.encodeRows retained))⟩ ∧
      (extent = 0 → retained.selected.size = 0)

/-- With producer and delivery evidence, the returned plan realizes the service exchange. -/
public theorem delivered {produces : Placement.Service.Producer}
    (ok : run endpoint deadline snapshot limits before = .ok (.ok plan) after)
    (source : Matches produces (endpoint deadline) snapshot before) :
    Placement.Service.Delivered produces snapshot plan := by
  obtain ⟨_, token, extent, startRead, _, submitted, read, _⟩ := run_success ok
  obtain ⟨_, _, produced, id, codec, matched, empty⟩ := source token extent startRead submitted
  exact (Delivery.delivered read produced id codec matched empty).2

variable {err : PlanError}

section
set_option experimental.vcgen true

end

/-- A prefix of the unsent input ending with a failed nonempty page. -/
public inductive AppendStopped (call : Call) (token : String) (snapshot : Snapshot) (err : PlanError) :
    Nat → List Snapshot.Request → World → World → Prop where
  /-- Appending the next nonempty page returned the error. -/
  | failed {offset before after rows tail}
      (positive : 0 < rows.length)
      (failed : call "Append"
        (UploadInputPage.encode ⟨token, toString offset, encode snapshot rows⟩) before =
        .ok (.error err) after) :
      AppendStopped call token snapshot err offset (rows ++ tail) before after
  /-- The client checked a page acknowledgement before a later error. -/
  | next {offset before mid after rows tail}
      (positive : 0 < rows.length)
      (accepted : Acknowledged call "Append"
        (UploadInputPage.encode ⟨token, toString offset, encode snapshot rows⟩) before
        ⟨token, snapshot.id, toString (offset + rows.length), toString snapshot.requests.size⟩ mid)
      (rest : AppendStopped call token snapshot err (offset + rows.length) tail mid after) :
      AppendStopped call token snapshot err offset (rows ++ tail) before after

/-- The first unsent row cannot fit even in a fresh buffer at its actual decimal offset. -/
public def PackingRefusal (call : Call) (limits : Limits) (token : String) (snapshot : Snapshot)
    (err : PlanError) (start : Nat) (rows : List Snapshot.Request) (before after : World) : Prop :=
  err = .invalidRequest "one complete placement request exceeds the upload page envelope" ∧
  ∃ pages row tail, Appends call token snapshot start before pages after ∧
    rows = pages.flatten ++ row :: tail ∧
    limits.requestBytes < overhead token (start + pages.flatten.length) +
      Grpc.fieldBytes 3 (Grpc.encodeRequestEntry snapshot.resources row).size

/-- The first refused request, even alone at its new offset, exceeds the generated protobuf limit. -/
public theorem PackingRefusal.encoded {rows : List Snapshot.Request}
    (refused : PackingRefusal call limits token snapshot err start rows before after) :
    ∃ pages row tail, Appends call token snapshot start before pages after ∧
      rows = pages.flatten ++ row :: tail ∧
      limits.requestBytes < (UploadInputPage.encode
        ⟨token, toString (start + pages.flatten.length), Grpc.encodeRequestEntry snapshot.resources row⟩).size := by
  obtain ⟨_, pages, row, tail, calls, order, large⟩ := refused
  have pos : 0 < (Grpc.encodeRequestEntry snapshot.resources row).size := by
    change 0 < (Proto.Wire.encodeBytes ByteArray.empty 1
      (Grpc.encodePlanningRequest (snapshot.resources.map (·.name)) row)).size
    simp only [Proto.Wire.encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) ((varint_grows _ _).trans_le (Nat.le_add_right _ _))
  exact ⟨pages, row, tail, calls, order, by rw [append_size, ite_eq_right (by simp [ByteArray.isEmpty, Nat.ne_of_gt pos])]; exact large⟩

private theorem PackingRefusal.cons {rows tail : List Snapshot.Request} {mid : World}
    (positive : 0 < rows.length)
    (accepted : Acknowledged call "Append"
      (UploadInputPage.encode ⟨token, toString start, encode snapshot rows⟩) before
      ⟨token, snapshot.id, toString (start + rows.length), toString snapshot.requests.size⟩ mid)
    (rest : PackingRefusal call limits token snapshot err (start + rows.length) tail mid after) :
    PackingRefusal call limits token snapshot err start (rows ++ tail) before after := by
  obtain ⟨cause, pages, row, suffix, calls, rfl, large⟩ := rest
  exact ⟨cause, rows :: pages, row, suffix, .cons positive accepted calls, by simp, by simpa [Nat.add_assoc] using large⟩

/-- The failing call after a checked Begin. -/
public inductive ExchangeStopped (call : Call) (token : String) (snapshot : Snapshot)
    (err : PlanError) (before after : World) : Prop where
  /-- Stopped while sending the requests. -/
  | append (failed : AppendStopped call token snapshot err 0 snapshot.requests.toList before after)
  /-- Finish failed after the full acknowledged input. -/
  | finish {pages sealed}
      (sent : Appends call token snapshot 0 before pages sealed)
      (assembled : Placement.Upload.assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩
        (Placement.Upload.position pages) = some snapshot)
      (failed : call "Finish" (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩)
        sealed = .ok (.error err) after)
  /-- Finish supplied an accepted result count before a Read failure. -/
  | read {pages sealed startRead extent}
      (sent : Appends call token snapshot 0 before pages sealed)
      (assembled : Placement.Upload.assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩
        (Placement.Upload.position pages) = some snapshot)
      (closed : Acknowledged call "Finish"
        (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed
        ⟨token, snapshot.id, toString 0, toString extent⟩ startRead)
      (bound : extent ≤ snapshot.requests.size)
      (failed : Read.Stopped call token snapshot extent err #[] startRead after)

section
set_option experimental.vcgen true

end

/-- A failure at Begin stops there; after a checked Begin, cleanup still runs for that handle. -/
public inductive Interruption (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot)
    (err : PlanError) (before after : World) : Prop where
  /-- Begin returned the error before the client obtained a checked handle. -/
  | beginCall (failed : endpoint deadline "Begin" (header snapshot).encode before =
      .ok (.error err) after)
  /-- After a checked Begin the client attempted cleanup for the same handle. -/
  | opened {opened : Opened snapshot} {mid last}
      (recvd : Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before
        opened.wire mid)
      (body : ExchangeStopped (endpoint deadline) opened.wire.upload_id snapshot err mid last)
      (cleanup : Cleanup endpoint deadline opened.wire.upload_id last after)

/-- After a checked Begin, the packing loop can refuse the next row without a network call. -/
public def Refusal (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot) (limits : Limits)
    (err : PlanError) (before after : World) : Prop :=
  ∃ (opened : Opened snapshot) (mid last : World),
    Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before opened.wire mid ∧
    PackingRefusal (endpoint deadline) limits opened.wire.upload_id snapshot err 0
      snapshot.requests.toList mid last ∧
    Cleanup endpoint deadline opened.wire.upload_id last after

/-! ### Finish retry semantics -/

section
set_option experimental.vcgen true
open scoped Hydra.WP

/-- Zero or one transport failure on Finish before the delivered attempt. -/
public def FinishGap (call : Call) (bytes : ByteArray) (a b : World) : Prop :=
  a = b ∨ ∃ cause, call "Finish" bytes a = .ok (.error (.transport cause)) b

/-- A successful retried Finish has a final attempt on the exact bytes and deadline. -/
public theorem retryFinish_ok {peer : Endpoint} {d : Nat} {bytes payload : ByteArray} {a b : World}
    (ok : retryFinish peer d "Finish" bytes a = .ok (.ok payload) b) :
    ∃ sent, FinishGap (peer d) bytes a sent ∧ peer d "Finish" bytes sent = .ok (.ok payload) b := by
  simp only [retryFinish, ↓reduceIte] at ok; apply Hydra.WP.Triple.of_ok ok; vcgen <;> simp_all [FinishGap]

end

private theorem appends_retry {peer : Endpoint} {d : Nat}
    (calls : Appends (retryFinish peer d) token snapshot start before inputs after) :
    Appends (peer d) token snapshot start before inputs after := by
  induction calls with | nil => exact .nil | cons p a _ ih => exact .cons p a ih

private theorem reads_retry (peer : Endpoint) (d : Nat) (token : String)
    (snapshot : Snapshot) (extent : Nat) :
    Read.readPlan (retryFinish peer d) token snapshot extent =
      Read.readPlan (peer d) token snapshot extent := by
  suffices ∀ fuel rows,
      (Read.loop extent rows fuel { call := retryFinish peer d, token, snapshot }).run =
      (Read.loop extent rows fuel { call := peer d, token, snapshot }).run from this extent #[]
  intro fuel; induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro rows
    conv_lhs => unfold Read.loop
    conv_rhs => unfold Read.loop
    dsimp only; split; · rfl
    simp only [Read.callMethod, ReaderT.bind, Bind.bind, show retryFinish peer d "Read" = peer d "Read" from funext fun _ => by simp [retryFinish]]
    have hOf {α} (e : Except PlanError α) : (MonadExcept.ofExcept e : Read.UploadM α) { call := retryFinish peer d, token, snapshot } =
        (MonadExcept.ofExcept e : Read.UploadM α) { call := peer d, token, snapshot } := by cases e <;> rfl
    congr 2; funext a; rw [hOf]; congr 2; funext pair; rw [hOf]; congr 2; funext next; exact ih next

end Client

/-! ## Server provenance, allocation uniqueness, receipts, budgets, and release -/

namespace Server

open _root_.Grpc (Status ServiceMethod)
open _root_.Grpc.Server (findHandler)
open Hydra.Transport.Grpc (oneRequest oneRequest_singleton)
open Hydra.Transport.Grpc.Routes (Ran Ran.of_unique registerUnaryList)
open Hydra.Transport.Proto.Size (varint_mono decimal_bytes_mono varint_grows)
open Proto.Wire (encodeString)

variable {planner : Planner} {header : Header} {pages : Array Page}
  {snapshot : Snapshot} {plan : Snapshot.Plan} {rows : Array ByteArray}
  {before after : World} {budget : Nat}

/-- Successful solving comprises planner execution on the assembled snapshot, validation, and encoding within budget. -/
public theorem solve_ok
    (ok : solve planner budget header pages before = .ok (.ok rows) after) :
    ∃ snapshot plan, assemble header pages.toList = some snapshot ∧
      planner snapshot before = .ok (.ok plan) after ∧
      snapshot.validate plan = .ok () ∧ rows = Delivery.encodeRows plan ∧
      rows.foldl (fun size row => size + row.size) 0 ≤ budget :=
  Routes.solve_ok ok

variable {token : String} {now offset : Nat} {entries next : Entries} {view : View}

private theorem position_ok {pos : Nat} (ok : position (toString offset) = .ok pos) : pos = offset := by
  unfold position at ok; split at ok <;> [split at ok; cases ok]
  · cases ok; exact Nat.repr_injective (beq_iff_eq.mp ‹_›)
  · cases ok

/-- A successful lookup copies the finished entry at the requested offset and refreshes its timestamp. -/
public theorem lookup_ok (ok : lookup ⟨token, toString offset⟩ now entries = .ok (view, next)) :
    ∃ header touched rows,
      entries[token]? = some ⟨header, touched, .finished (.ok rows)⟩ ∧
      offset ≤ rows.size ∧ view = (header, rows, offset) ∧
      next = entries.insert token ⟨header, now, .finished (.ok rows)⟩ := by
  obtain ⟨_, _, _, _, found, hpos, bound, rfl, rfl⟩ :=
    read_run_ok (wire := ⟨token, toString offset⟩) (policy := { idleMs := 0, retainedBytes := 0 }) (now := now) (table := entries) ok
  obtain rfl := position_ok hpos; exact ⟨_, _, _, found, bound, rfl, rfl⟩

variable {completed idle : Nat} {range : UploadAck} {encoded payload : ByteArray} {limit : Nat}

/-- Across any edits from one completion, a successful lookup after sweep sees the exact completed result. -/
public theorem lookup_stable
    (history : ReflTransGen Step (some ⟨header, completed, .finished (.ok rows)⟩) entries[token]?)
    (ok : lookup ⟨token, toString offset⟩ now (Lifetime.sweep entries now idle) = .ok (view, next)) :
    view = (header, rows, offset) ∧ offset ≤ rows.size ∧
      next[token]? = some ⟨header, now, .finished (.ok rows)⟩ := by
  obtain ⟨h, _, _, found, bound, copied, rfl⟩ := lookup_ok ok
  have steps := history.trans (Lifetime.sweep_steps entries token now idle); rw [found] at steps
  obtain ⟨same, equal⟩ := Lifetime.finished_stable steps; change h = header at same; subst h; cases equal; exact ⟨copied, bound, Std.HashMap.getElem?_insert_self⟩

/-- Rendering the copy packs from the copied rows and is independent of later table edits. -/
public theorem render_ok
    (ok : render token limit (header, rows, offset) = .ok (range, ⟨encoded, payload⟩)) :
    range = ack token header offset rows.size ∧ encoded = range.encode ∧
      ∃ overhead, payload = Delivery.pack rows offset overhead limit := by
  unfold render at ok; dsimp only at ok; split at ok <;> cases ok; exact ⟨rfl, rfl, _, rfl⟩

/-- Compatible Read lookup and render evidence for each step of a Read trace. -/
public def Served (call : Call) (token : String) (snapshot : Snapshot) (start : World)
    (extent : Nat) (initial : Entry) : Prop :=
  ∀ prior world, Read.Trace call token snapshot 0 start prior world →
  ∀ offset : Nat, offset < extent → offset = (prior.flatMap (·.rows.toList)).length →
  ∀ payload next range bytes,
    call "Read" (UploadPosition.encode ⟨token, toString offset⟩) world = .ok (.ok payload) next →
    Read.decode payload = .ok (range, bytes) →
    ∃ entries : Entries, ∃ now idle view updated limit encoded,
      ReflTransGen Step (some initial) entries[token]? ∧
      lookup ⟨token, toString offset⟩ now (Lifetime.sweep entries now idle) = .ok (view, updated) ∧
      render token limit view = .ok (range, ⟨encoded, bytes⟩)

/-- Successful Read handlers supply the byte and count witnesses for `Delivery.delivered`. -/
public theorem served_matched {call : Call} {extent : Nat}
    (served : Served call token snapshot before extent ⟨header, completed, .finished (.ok rows)⟩) :
    Delivery.Matched call token snapshot before extent ⟨header, completed, .finished (.ok rows)⟩ := by
  intro prior world trace index bound cursor body last heard bytes reply decoded
  obtain ⟨table, now, idle, copy, updated, limit, encoded, edits, looked, rendered⟩ :=
    served prior world trace index bound cursor body last heard bytes reply decoded
  obtain ⟨rfl, _, _⟩ := lookup_stable edits looked; obtain ⟨rfl, _, overhead, packed⟩ := render_ok rendered
  exact ⟨_, rows, overhead, limit, .refl, rfl, fun _ => rfl, packed⟩

/-- Recovery equals the solver's decision iff a declared zero count is truthful. -/
public theorem recovery_iff {first last : World} {extent : Nat}
    (assembled : assemble header pages.toList = some snapshot)
    (solved : solve planner budget header pages first = .ok (.ok rows) last)
    (read : Read.readPlan call token snapshot extent before = .ok (.ok plan) after)
    (served : Served call token snapshot before extent ⟨header, completed, .finished (.ok rows)⟩)
    (codec : ∀ candidate, planner snapshot first = .ok (.ok candidate) last →
      snapshot.Valid candidate → Delivery.Codec snapshot candidate) :
    planner snapshot first = .ok (.ok plan) last ↔ (extent = 0 → rows.size = 0) := by
  obtain ⟨_, retained, input, ran, checked, rfl, _⟩ := solve_ok solved; rw [assembled] at input; cases input
  refine ⟨fun actual empty => ?_, fun zero => ?_⟩
  · rw [ran] at actual; cases actual; simpa [Delivery.encodeRows, empty] using (Response.reconstruct_exact (Read.readPlan_trace read).choose_spec.2).2.2.1
  · have valid := (snapshot.validate_iff retained).mp checked
    exact (Delivery.delivered (produces := fun s p => planner s first = .ok (.ok p) last)
      read ran valid.2.1 (codec retained ran valid) (served_matched served) (fun empty => by simpa [Delivery.encodeRows] using zero empty)).1.symm ▸ ran

/-! ### Generation allocation uniqueness and Release semantics -/

/-- Handle bytes belong to a successful issue at some registration. -/
public def Drawn (token : String) (raw : ByteArray) : Prop :=
  token = Hydra.Hex.encode raw ∧ ∃ table first final, issue table first = .ok (.ok raw) final

section
set_option experimental.vcgen true
open scoped Hydra.WP

/-- Mutex helpers for registration and table proofs. -/
public noncomputable def mutexRef {α : Type} (m : Std.Mutex α) : IO.Ref α := Hydra.WP.Mutex.ref m
public noncomputable def mutexLock {α : Type} (m : Std.Mutex α) : BaseIO Unit := m.mutex.lock
public noncomputable def mutexUnlock {α : Type} (m : Std.Mutex α) : BaseIO Unit := m.mutex.unlock

end

/-- A live successor advances strictly without wraparound. -/
public theorem advances {n m : UInt64} (next : successor n = some m) : m.toNat = n.toNat + 1 := by
  unfold successor at next; split at next <;> try contradiction
  cases next; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt ‹_›

private theorem width (k n : Nat) : (prefixBytes k n).length = k := by
  induction k generalizing n <;> simp_all [prefixBytes]

/-- Serial reservation history of one registration's generation mutex. -/
public inductive Reservations : Option UInt64 → List ByteArray → Prop where
  /-- Empty reservation suffix at a cursor state. -/
  | done (cursor) : Reservations cursor []
  /-- A failed issuance that advanced the cursor without returning a token. -/
  | skip {n bytes} (later : Reservations (successor n) bytes) : Reservations (some n) bytes
  /-- A successful reservation at generation `n` with random `suffix`. -/
  | keep {n bytes} (suffix : ByteArray) (later : Reservations (successor n) bytes) :
      Reservations (some n) (handleBytes n suffix :: bytes)

/-- A successful atomic edit runs its operation on the swept table. -/
public theorem commit_ok {policy : Policy} {op : Edit α} {reply : α} {table : Entries}
    (ok : op.commit policy now table = (.ok reply, next)) :
    op.run policy now (Lifetime.sweep table now policy.idleMs) = .ok (reply, next) := by
  simp only [Edit.commit] at ok; split at ok <;> [cases ok; (cases ok; assumption)]

/-! ### Table history, input assembly, publication, and size bounds -/

/-- Input requests on the wire with the exact batch encoding used by the client. -/
public def batch (token : String) (snapshot : Snapshot) (offset : Nat) (rows : List Snapshot.Request) :
    UploadInputPage := ⟨token, toString offset, Client.encode snapshot rows⟩

/-- Common header carried by the client's Begin message. -/
public def common (snapshot : Snapshot) : Header :=
  ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩

private theorem stored_append {policy : Policy} {table : Entries} {reply : UploadAck}
    {bytes charged n touched : Nat} {rows : List Snapshot.Request} {ps : Array Page}
    (ok : (Edit.append (batch token snapshot offset rows) bytes).commit policy now table =
      (.ok reply, next))
    (codec : Grpc.decodeRequestBatch header.resources (Client.encode snapshot rows) = .ok rows.toArray)
    (found : next[token]? = some ⟨header, touched, .receiving charged n ps⟩) :
    (⟨offset, rows⟩ : Page) ∈ ps := by
  obtain ⟨_, _, _, _, _, _, _, _, hpos, data, _, hbr⟩ := append_run_ok (commit_ok ok)
  obtain rfl := position_ok hpos
  rcases hbr with ⟨_, rfl, replay⟩ | ⟨rfl, _, rfl⟩ <;>
    (dsimp only [batch] at found data; rw [Std.HashMap.getElem?_insert_self] at found
     cases found; rw [codec] at data; cases data)
  · obtain ⟨p, fnd, equal⟩ := (Option.any_eq_true _ _).mp replay
    simpa [of_decide_eq_true equal] using Array.mem_of_find?_eq_some fnd
  · simp

/-- Pair successive client partitions with committed Append edits across same-generation gaps. -/
public def Appended (policy : Policy) (token : String) (snapshot : Snapshot) :
    Nat → Entries → List (List Snapshot.Request) → Entries → Prop
  | _, first, [], last => ReflTransGen (Edit.Change policy token) first last
  | offset, first, rows :: rest, last =>
    let wire := batch token snapshot offset rows
    ∃ prior now next reply,
      ReflTransGen (Edit.Change policy token) first prior ∧
      (Edit.append wire wire.encode.size).commit policy now prior = (.ok reply, next) ∧
      Appended policy token snapshot (offset + rows.length) next rest last

/-- Matched input operations form an edit history without reallocating `token`. -/
public theorem Appended.changes {policy : Policy} {table : Entries}
    {inputs : List (List Snapshot.Request)}
    (paired : Appended policy token snapshot offset table inputs next) :
    ReflTransGen (Edit.Change policy token) table next := by
  induction inputs generalizing table offset with
  | nil => exact paired
  | cons rows rest ih => obtain ⟨_, _, _, _, prior, committed, more⟩ := paired; exact (prior.tail (.accepted _ (commit_ok committed) (fun h => h))).trans (ih more)

private theorem Appended.present {policy : Policy} {table : Entries}
    {inputs : List (List Snapshot.Request)} {charged n touched : Nat} {ps : Array Page}
    (paired : Appended policy token snapshot offset table inputs next)
    (codec : ∀ rows ∈ inputs, Grpc.decodeRequestBatch header.resources (Client.encode snapshot rows) =
      .ok rows.toArray)
    (found : next[token]? = some ⟨header, touched, .receiving charged n ps⟩) :
    positioned offset inputs ⊆ ps.toList := by
  induction inputs generalizing table offset with
  | nil => simp [positioned]
  | cons rows rest ih =>
    obtain ⟨_, _, _, _, _, committed, more⟩ := paired; obtain ⟨_, _, _, _, seen, kept⟩ := Edit.history_keeps more.changes _ _ _ _ _ found
    rw [positioned, List.cons_subset]; exact ⟨by simpa using kept _ (stored_append committed (codec rows (by simp)) seen), ih more (fun p hp => codec p (by simp [hp]))⟩

private theorem close_compute_entry {policy : Policy} {table held : Entries}
    (ok : (Edit.close ⟨token, toString snapshot.requests.size⟩).commit policy now table =
      (.ok (header, .compute pages), held)) :
    ∃ t cost, table[token]? = some ⟨header, t, .receiving cost header.requestCount pages⟩ := by
  obtain ⟨old, _, _, get, hpos, permit, rfl, _⟩ := close_run_ok (commit_ok ok)
  obtain rfl := position_ok hpos; obtain ⟨extentEq, ⟨cost, receiving⟩, _⟩ := Lifetime.finish_compute_iff.mp permit
  rw [extentEq] at receiving; rcases old with ⟨h, t, phase⟩
  change phase = .receiving cost h.requestCount pages at receiving; cases receiving
  rw [Lifetime.lookup_sweep] at get; cases key : table[token]? <;> simp [key, Option.filter] at get
  exact ⟨_, _, congrArg some get.2⟩

private theorem allocated_at {policy : Policy} {opened chargedAtBegin : Nat} {reply : UploadAck}
    {start table : Entries}
    (issued : (Edit.begin token header chargedAtBegin).commit policy opened start = (.ok reply, table)) :
    table[token]? = some ⟨header, opened, .receiving chargedAtBegin 0 #[]⟩ := by
  obtain ⟨_, rfl⟩ := begin_run_ok (commit_ok issued); exact Std.HashMap.getElem?_insert_self

/-- A Begin commit followed by paired Appends and a computing Close assembles back to `snapshot`. -/
public theorem Appended.assembled {policy : Policy} {opened chargedAtBegin : Nat} {reply : UploadAck}
    {start table held : Entries} {inputs : List (List Snapshot.Request)}
    (paired : Appended policy token snapshot 0 table inputs next)
    (order : inputs.flatten = snapshot.requests.toList)
    (codec : ∀ rows ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
      (Client.encode snapshot rows) = .ok rows.toArray)
    (issued : (Edit.begin token (common snapshot) chargedAtBegin).commit policy opened start =
      (.ok reply, table))
    (permit : (Edit.close ⟨token, toString snapshot.requests.size⟩).commit policy now next =
      (.ok (header, .compute pages), held)) :
    header = common snapshot ∧ pages.toList = Placement.Upload.position inputs ∧
      (∀ rows ∈ inputs, 0 < rows.length) ∧ assemble header pages.toList = some snapshot := by
  obtain ⟨_, _, found⟩ := close_compute_entry (snapshot := snapshot) permit
  obtain ⟨hdr, _, parts, stored, count, positive⟩ := Edit.history_aligned (allocated_at issued) paired.changes found
  have present := paired.present (by rw [hdr]; exact codec) found; rw [stored] at present
  have eq := positioned_unique (inputs := inputs) (parts := parts) (n := 0) positive (by simpa only [order, common, Array.length_toList, hdr] using count) present
  rw [← eq] at stored positive; exact ⟨hdr, stored, positive, by rw [hdr, stored]; exact Placement.Upload.assemble_position snapshot inputs (by rw [order, Array.toArray_toList])⟩

/-- From a computation permit through publication across arbitrary same-generation edits. -/
public theorem published {policy : Policy} {started completed : Nat}
    {start held next first : Entries} {positionText : String} {outcome : Outcome}
    (permit : (Edit.close ⟨token, positionText⟩).run policy started
      (Lifetime.sweep start started policy.idleMs) = .ok ((header, .compute pages), held))
    (edits : ReflTransGen (Edit.Change policy token) held next)
    (committed : (Edit.publish token outcome).run policy completed
      (Lifetime.sweep next completed policy.idleMs) = .ok (outcome, first)) :
    first[token]? = some ⟨header, completed, .finished outcome⟩ := by
  obtain ⟨_, _, _, _, _, close, rfl, rfl⟩ := close_run_ok permit
  obtain ⟨_, _, rfl⟩ := Lifetime.finish_compute_iff.mp close
  have steps := (Edit.history_steps edits).trans (Lifetime.sweep_steps next token completed policy.idleMs)
  rw [Std.HashMap.getElem?_insert_self] at steps
  obtain ⟨⟨_, _, phase⟩, _, get, complete, _, rfl⟩ := publish_run_ok committed; rw [get] at steps
  cases phase with
  | receiving | finished => simp [Lifetime.complete] at complete
  | planning =>
    rcases steps.cases_head with eq | ⟨_, firstStep, rest⟩
    · cases eq; cases complete; exact Std.HashMap.getElem?_insert_self
    · obtain ⟨_, _, rfl⟩ := Lifetime.planning_step firstStep; cases (Lifetime.finished_stable rest).2

/-! ### Registered handler receipts, refusals, and release ownership -/

private theorem server_method_receipt {α β : Type} {server : _root_.Grpc.Server}
    {policy : Policy} {limits : Limits} {planner : Planner} {u v : World}
    (name : String) (fields : Array (Proto.Wire.WireType × Bool))
    (decode : ByteArray → Except String α) (handle : State → α → Nat → Transfer β)
    (encode : β → ByteArray) {messages : Array ByteArray} {payload : ByteArray} {status : Status}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (mem : ∀ table : Registration, (Upload.service, name,
      handleMethod limits fields decode (handle ⟨policy, table, planner⟩) encode) ∈
      Routes.uploadEntries limits ⟨policy, table, planner⟩)
    (ran : Ran server s!"/{Upload.service}/{name}" messages payload status before after)
    (good : status.code = .ok) :
    ∃ table : Registration, ∃ input request reply,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (Grpc.checkFields input fields *> decode input) = .ok request ∧
      (handle ⟨policy, table, planner⟩ request input.size).run before = .ok (.ok reply) after ∧
      payload = encode reply := by
  obtain ⟨table, created, _⟩ := Routes.upload_register_ok registered
  obtain ⟨_, found, run⟩ := ran; rw [Routes.upload_lookup name registered created (mem table)] at found; cases found
  obtain ⟨input, req, reply, single, decoded, ok, rfl⟩ := Routes.method_ok run good
  exact ⟨table, input, req, reply, created, single, decoded, ok, rfl⟩

/-- A single serialized edit at the registration's mutex in IO order. -/
public def Applied (table : Registration) (policy : Policy) (op : Edit α)
    (value : α) (a b : World) (now : Nat) (next : Entries) : Prop :=
  let ref := Hydra.WP.Mutex.ref table.toMutex
  let time := IO.monoMsNow (table.mutex.lock a).state
  let previous := (ref.get : BaseIO _) time.state
  time.val = now ∧ op.commit policy now previous.val = (.ok value, next) ∧
    (table.mutex.unlock ((ref.set next : BaseIO Unit) previous.state).state).state = b

/-- Entries read at a mutex visit, after sweep, and world after sweep-only refusal. -/
public noncomputable def beforeEdit (table : Registration) (a : World) : Entries :=
  let time := IO.monoMsNow (table.mutex.lock a).state
  ((Hydra.WP.Mutex.ref table.toMutex).get : BaseIO _) time.state |>.val

public noncomputable def afterSweep (table : Registration) (policy : Policy) (a : World) : Entries :=
  Lifetime.sweep (beforeEdit table a) (IO.monoMsNow (table.mutex.lock a).state).val policy.idleMs

public noncomputable def afterRefusal (table : Registration) (policy : Policy) (a : World) : World :=
  let ref := Hydra.WP.Mutex.ref table.toMutex
  let time := IO.monoMsNow (table.mutex.lock a).state
  let previous := (ref.get : BaseIO _) time.state
  (table.mutex.unlock ((ref.set (afterSweep table policy a) : BaseIO Unit) previous.state).state).state

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem applied {table : Registration} {policy : Policy} {op : Edit α} {value : α}
    (ok : (edit (State.mk policy table planner) op).run before = .ok (.ok value) after) :
    ∃ now next, Applied table policy op value before after now next := by
  unfold edit ExceptT.run at ok; dsimp only [ExceptT.mk] at ok
  apply Hydra.WP.Triple.of_ok ok; vcgen; exact ⟨_, _, rfl, Prod.ext (by simp_all) rfl, by simp_all⟩

private theorem refused_edit {table : Registration} {policy : Policy} {op : Edit α} {cause : Status}
    (denied : ∀ now, op.run policy now (afterSweep table policy before) = .error cause) :
    (edit (State.mk policy table planner) op).run before =
      .ok (.error cause) (afterRefusal table policy before) := by
  unfold edit ExceptT.run; dsimp only [ExceptT.mk]
  apply Hydra.WP.Triple.ok_of; vcgen <;> (
    simp only [Edit.commit, beforeEdit, afterSweep, afterRefusal] at *
    have hfail := denied (IO.monoMsNow (table.mutex.lock before).state).val; simp_all)

end

private theorem refused_route {α β : Type} {server : _root_.Grpc.Server} {limits : Limits}
    {path : String} {fields : Array (Proto.Wire.WireType × Bool)}
    {decode : ByteArray → Except String α} {handle : α → Nat → Transfer β}
    {encode : β → ByteArray} {req : α} {errStatus : Status} {input : ByteArray} {stopped : World}
    (found : Hydra.Transport.Grpc.Routes.lookup server path =
      some (.clientStream (oneRequest (handleMethod limits fields decode handle encode))))
    (notOk : (errStatus.code == .ok) = false) (fits : input.size ≤ limits.requestBytes)
    (decoded : (Grpc.checkFields input fields *> decode input) = .ok req)
    (rejected : (handle req input.size).run before = .ok (.error errStatus) stopped) :
    Ran server path #[input] ByteArray.empty errStatus before stopped := by
  refine ⟨_, found, ?_⟩
  rw [oneRequest_singleton]; unfold handleMethod; simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  exact bind_ok_iff.mpr ⟨_, _, rejected, by simp only [notOk, Bool.false_eq_true, ↓reduceIte]; exact pure_eq _ _⟩

/-- The two possible sources of a successful native Finish response. -/
public inductive FinishReceipt (table : Registration) (policy : Policy) (planner : Planner)
    (wire : UploadPosition) (header : Header) (rows : Array ByteArray) (a b : World) : Prop where
  /-- A Finish call that replayed an already published success row set. -/
  | retained {closedAt : Nat} {afterClose : Entries}
      (close : Applied table policy (Edit.close wire) (header, .retained (.ok rows)) a b closedAt afterClose)
  /-- A closing Finish call that ran the planner and published its encoded rows. -/
  | computed {pages mid solved closedAt held completedAt published}
      (close : Applied table policy (Edit.close wire) (header, .compute pages) a mid closedAt held)
      (ran : solve planner policy.retainedBytes header pages mid = .ok (.ok rows) solved)
      (publish : Applied table policy (Edit.publish wire.upload_id (.ok rows)) (.ok rows)
        solved b completedAt published)

/-- Extract the registered table, request, Finish source, and encoded ack from an OK Finish. -/
public theorem finish_receipt {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {u v : World} {messages : Array ByteArray} {payload : ByteArray} {status : Status}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish" messages payload status before after)
    (good : status.code = .ok) :
    ∃ table : Registration, ∃ input wire header rows,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (Grpc.checkFields input #[text, text] *> UploadPosition.decode input) = .ok wire ∧
      FinishReceipt table policy planner wire header rows before after ∧
      payload = (ack wire.upload_id header 0 rows.size).encode := by
  obtain ⟨table, input, wire, reply, created, single, decoded, ok, rfl⟩ :=
    server_method_receipt "Finish" #[text, text] UploadPosition.decode (fun st req _ => finish st req)
      UploadAck.encode registered (fun _ => by simp only [Routes.uploadEntries, List.mem_cons]; tauto) ran good
  obtain ⟨header, rows, rfl, branch⟩ := Routes.finish_ok ok
  refine ⟨table, input, wire, header, rows, created, single, decoded, ?_, rfl⟩
  rcases branch with replay | ⟨pages, mid, solved, _, closed, computed, pub⟩
  · exact .retained (applied (op := .close wire) replay).choose_spec.choose_spec
  · obtain ⟨_, _, permit⟩ := applied (op := .close wire) closed; obtain ⟨_, _, written⟩ := applied pub
    obtain ⟨_, _, _, _, storedEq, _⟩ := publish_run_ok (commit_ok written.2.1); cases storedEq; exact .computed permit computed written

private theorem finished_close {policy : Policy} {initial before next : Entries}
    {h : Header} {original : Outcome} {wire : UploadPosition} {action}
    (old : initial[wire.upload_id]? = some ⟨h, completed, .finished original⟩)
    (edits : ReflTransGen (Edit.Change policy wire.upload_id) initial before)
    (closed : (Edit.close wire).run policy now (Lifetime.sweep before now policy.idleMs) =
      .ok ((header, action), next)) :
    header = h ∧ action = .retained original := by
  have steps := (Edit.history_steps edits).trans (Lifetime.sweep_steps before wire.upload_id now policy.idleMs)
  rw [old] at steps; obtain ⟨⟨_, _, ph⟩, _, _, get, _, close, rfl, _⟩ := close_run_ok closed; rw [get] at steps
  obtain ⟨_, hphase⟩ := Lifetime.finished_stable steps; cases hphase; simp [Lifetime.finish] at close; split at close <;> simp_all

/-- Both successful and failed outcomes are replayed identically within one generation. -/
public theorem retained_exact {policy : Policy} {initial before next : Entries}
    {h : Header} {original result : Outcome} {text : String}
    (old : initial[token]? = some ⟨header, completed, .finished original⟩)
    (edits : ReflTransGen (Edit.Change policy token) initial before)
    (closed : (Edit.close ⟨token, text⟩).run policy now (Lifetime.sweep before now policy.idleMs) =
      .ok ((h, .retained result), next)) :
    h = header ∧ result = original := by
  obtain ⟨rfl, eq⟩ := finished_close old edits closed; exact ⟨rfl, by cases eq; rfl⟩

/-- In a serialized generation without reallocation, a prior finished entry forces the retained branch. -/
public theorem FinishReceipt.replay {table : Registration} {policy : Policy}
    {wire : UploadPosition} {h : Header} {initial : Entries} {original : Outcome}
    (receipt : FinishReceipt table policy planner wire header rows before after)
    (prior : initial[wire.upload_id]? = some ⟨h, completed, .finished original⟩)
    (edits : ReflTransGen (Edit.Change policy wire.upload_id) initial (beforeEdit table before)) :
    header = h ∧ original = .ok rows ∧
      ∃ now next, Applied table policy (Edit.close wire) (h, .retained original) before after now next := by
  cases receipt with
  | retained closed => obtain ⟨rfl, rfl⟩ := retained_exact prior edits (commit_ok closed.2.1); exact ⟨rfl, rfl, _, _, closed⟩
  | @computed _ _ _ _ _ _ _ closed _ _ => exact absurd (finished_close prior edits (commit_ok closed.2.1)).2 (by intro h; cases h)

/-- A successful Release removes the decoded token at its commit. -/
public theorem release_receipt {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {u v : World} {messages : Array ByteArray} {payload : ByteArray} {status : Status}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Ran server "/hydra.scheduler.v1.SnapshotUpload/Release" messages payload status before after)
    (good : status.code = .ok) :
    ∃ table : Registration, ∃ input wire reply now next,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (Grpc.checkFields input #[text] *> UploadId.decode input) = .ok wire ∧
      Applied table policy (Edit.release wire.upload_id) reply before after now next ∧
      payload = UploadAck.encode reply ∧ next[wire.upload_id]? = none := by
  obtain ⟨table, input, wire, reply, created, single, decoded, ok, rfl⟩ :=
    server_method_receipt "Release" #[text] UploadId.decode (fun st req _ => release st req)
      UploadAck.encode registered (fun _ => by simp only [Routes.uploadEntries, List.mem_cons, List.not_mem_nil]; tauto) ran good
  obtain ⟨now, _, committed⟩ := applied (op := .release wire.upload_id) ok
  obtain ⟨_, _, _, _, rfl⟩ := release_run_ok (commit_ok committed.2.1)
  exact ⟨table, input, wire, reply, now, _, created, single, decoded, committed, rfl, Std.HashMap.getElem?_erase_self⟩

private theorem refused_edit_route {α β γ : Type} {server : _root_.Grpc.Server} {limits : Limits}
    {name : String} {fields : Array (Proto.Wire.WireType × Bool)}
    {decode : ByteArray → Except String α} {handle : α → Nat → Transfer β}
    {encode : β → ByteArray} {req : α} {errStatus : Status} {input : ByteArray}
    {table : Registration} {policy : Policy} {op : Edit γ} {k : γ → Transfer β}
    (found : Hydra.Transport.Grpc.Routes.lookup server s!"/{Upload.service}/{name}" =
      some (.clientStream (oneRequest (handleMethod limits fields decode handle encode))))
    (hbind : (handle req input.size).run before =
      (edit ⟨policy, table, planner⟩ op >>= k).run before)
    (notOk : (errStatus.code == .ok) = false) (fits : input.size ≤ limits.requestBytes)
    (decoded : (Grpc.checkFields input fields *> decode input) = .ok req)
    (denied : ∀ now, op.run policy now (afterSweep table policy before) = .error errStatus) :
    Ran server s!"/{Upload.service}/{name}" #[input] ByteArray.empty errStatus before (afterRefusal table policy before) := by
  refine refused_route found notOk fits decoded ?_
  rw [hbind, Hydra.WP.ExceptT.run_bind]; exact bind_ok_iff.mpr ⟨_, _, refused_edit denied, pure_eq _ _⟩

private theorem step_absent {a : Option Entry} (history : ReflTransGen Step none a) : a = none := by
  induction history with | refl => rfl | tail _ step ih => rw [ih] at step; cases step

/-- Once a token is absent from a table, no non-allocating `Edit.Change` history can resurrect it. -/
public theorem absent_of_changes {policy : Policy} {table next : Entries}
    (gone : table[token]? = none) (edits : ReflTransGen (Edit.Change policy token) table next) :
    next[token]? = none := by
  have h := Edit.history_steps edits; rw [gone] at h; exact step_absent h

/-- Until reallocation, an absent token causes Finish, Read, and Release to return `NOT_FOUND`. -/
public theorem missing_after_changes {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {u v : World} {table : Registration} {initial : Entries} {input : ByteArray}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v)
    (gone : initial[token]? = none)
    (edits : ReflTransGen (Edit.Change policy token) initial (beforeEdit table before))
    (fits : input.size ≤ limits.requestBytes) :
    (∀ extent, (Grpc.checkFields input #[text, text] *> UploadPosition.decode input) =
        .ok ⟨token, extent⟩ →
      Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish" #[input] ByteArray.empty
        ⟨.notFound, "unknown or expired placement upload", none⟩ before
        (afterRefusal table policy before)) ∧
    (∀ offset hint, (Grpc.checkFields input #[text, text, text] *> decodeRead input) =
        .ok (⟨token, offset⟩, hint) →
      Ran server "/hydra.scheduler.v1.SnapshotUpload/Read" #[input] ByteArray.empty
        ⟨.notFound, "unknown or expired placement upload", none⟩ before
        (afterRefusal table policy before)) ∧
    ((Grpc.checkFields input #[text] *> UploadId.decode input) = .ok ⟨token⟩ →
      Ran server "/hydra.scheduler.v1.SnapshotUpload/Release" #[input] ByteArray.empty
        ⟨.notFound, "unknown or expired placement upload", none⟩ before
        (afterRefusal table policy before)) := by
  have swept : (afterSweep table policy before)[token]? = none := by simp [afterSweep, Lifetime.lookup_sweep, absent_of_changes gone edits]
  exact ⟨fun _ decoded => refused_edit_route (planner := planner) (Routes.upload_lookup "Finish" registered allocated
        (handler := handleMethod limits #[text, text] UploadPosition.decode (fun req _ => finish ⟨policy, table, planner⟩ req) UploadAck.encode)
        (by simp only [Routes.uploadEntries, List.mem_cons]; tauto)) rfl rfl fits decoded fun _ => by simp [Edit.run, entry, swept, bind, Except.bind]; rfl,
    fun _ _ decoded => refused_edit_route (planner := planner) (Routes.upload_lookup "Read" registered allocated
        (handler := handleMethod limits #[text, text, text] decodeRead (fun req _ => read ⟨policy, table, planner⟩ limits req) UploadOutputPage.encode)
        (by simp only [Routes.uploadEntries, List.mem_cons]; tauto)) rfl rfl fits decoded fun _ => by simp [Edit.run, lookup, entry, swept, bind, Except.bind]; rfl,
    fun decoded => refused_route (Routes.upload_lookup "Release" registered allocated (handler := handleMethod limits #[text] UploadId.decode (fun req _ => release ⟨policy, table, planner⟩ req) UploadAck.encode)
      (by simp only [Routes.uploadEntries, List.mem_cons, List.not_mem_nil]; tauto)) rfl fits decoded (refused_edit (op := .release token) fun _ => by simp [Edit.run, entry, swept, bind, Except.bind]; rfl)⟩

end Server

/-! ## Direct end-to-end client-server correspondence -/

open Hydra.Transport.Grpc.Routes (Ran)

/-- Registered Read invocations matching a client `Read.Trace` along one non-reallocating table history. -/
public inductive RegisteredReads (server : _root_.Grpc.Server) (table : Registration) (policy : Policy)
    (call : Call) (token : String) (snapshot : Snapshot) :
    Nat → World → Entries → List Response.Page → World → Prop where
  /-- No further Read pages remain. -/
  | nil {offset world entries} :
      RegisteredReads server table policy call token snapshot offset world entries [] world
  /-- One client Read matched to a registered Read invocation, codec, copy, and render. -/
  | cons {offset before middle after payload range bytes rows tail entries a b view now updated limit encoded}
      (recvd : call "Read" (UploadPosition.encode ⟨token, toString offset⟩) before =
        .ok (.ok payload) middle)
      (decoded : Read.decode payload = .ok (range, bytes))
      (batch : Grpc.decodeSelectionBatch snapshot bytes = .ok rows)
      (gap : ReflTransGen (Edit.Change policy token) entries (Server.beforeEdit table a))
      (ran : ∃ status, Ran server "/hydra.scheduler.v1.SnapshotUpload/Read"
        #[UploadPosition.encode ⟨token, toString offset⟩] payload status a b ∧ status.code = .ok)
      (requestCodec : UploadPosition.decode (UploadPosition.encode ⟨token, toString offset⟩) =
        .ok ⟨token, toString offset⟩)
      (replyCodec : ∀ r : UploadAck, ∀ data, payload = UploadOutputPage.encode ⟨r.encode, data⟩ →
        Read.decode payload = .ok (r, data))
      (copied : Server.Applied table policy (Edit.read ⟨token, toString offset⟩) view a b now updated)
      (rendered : Server.render token limit view = .ok (range, ⟨encoded, bytes⟩))
      (rest : RegisteredReads server table policy call token snapshot (offset + rows.size) middle updated tail after) :
      RegisteredReads server table policy call token snapshot offset before entries (⟨range, rows⟩ :: tail) after

private theorem registeredReads_served_aux {server : _root_.Grpc.Server} {table : Registration}
    {policy : Policy} {call : Call} {token : String} {snapshot : Snapshot}
    {extent off : Nat} {start world : World} {entries : Entries}
    {pages prior : List Response.Page} {lastRead : World}
    {header : Header} {completed : Nat} {rows : Array ByteArray} {initial : Entries}
    (hist : ReflTransGen (Edit.Change policy token) initial entries)
    (stored : initial[token]? = some ⟨header, completed, .finished (.ok rows)⟩)
    (reads : RegisteredReads server table policy call token snapshot off start entries pages lastRead)
    (aligned : Response.Contiguous token snapshot.id extent off pages)
    (prefixTrace : Read.Trace call token snapshot off start prior world)
    (offset : Nat) (bound : offset < extent) (cursor : offset = off + (prior.flatMap (·.rows.toList)).length)
    {payload : ByteArray} {next : World} {range : UploadAck} {bytes : ByteArray}
    (got : call "Read" (UploadPosition.encode ⟨token, toString offset⟩) world = .ok (.ok payload) next)
    (dec : Read.decode payload = .ok (range, bytes)) :
    ∃ (entries' : Entries) (now idle : Nat) (view : Server.View) (updated : Entries) (limit : Nat) (encoded : ByteArray),
      ReflTransGen Step (some ⟨header, completed, .finished (.ok rows)⟩) entries'[token]? ∧
      Server.lookup ⟨token, toString offset⟩ now (Lifetime.sweep entries' now idle) = .ok (view, updated) ∧
      Server.render token limit view = .ok (range, ⟨encoded, bytes⟩) := by
  induction prefixTrace generalizing entries pages with
  | nil =>
    cases reads with
    | nil => rw [Response.Contiguous] at aligned; simp at cursor; omega
    | cons rec2 dec2 _ gap _ _ _ copied rendered _ =>
      simp only [List.flatMap_nil, List.length_nil, Nat.add_zero] at cursor; subst offset
      cases got.symm.trans rec2; cases dec.symm.trans dec2
      have fullHist := Edit.history_steps (hist.trans gap); rw [stored] at fullHist
      exact ⟨_, _, policy.idleMs, _, _, _, _, fullHist, Server.commit_ok copied.2.1, rendered⟩
  | @cons _ _ _ _ pay1 rng1 bts1 rws1 _ rec1 dec1 bat1 _ ih =>
    cases reads with
    | nil => rw [Response.Contiguous] at aligned; omega
    | cons rec2 dec2 bat2 gap _ _ _ copied _ rest2 =>
      cases rec1.symm.trans rec2; cases dec1.symm.trans dec2; cases bat1.symm.trans bat2
      simp only [List.flatMap_cons, List.length_append, Array.length_toList] at cursor
      exact ih ((hist.trans gap).tail (.accepted _ (Server.commit_ok copied.2.1) (fun h => h)))
        rest2 aligned.2.2 (by omega) got

/-- Direct pairing between a registered listener and a successful upload call trace.
The caller's `Begin`, `Appends`, original `Finish` (or its same-generation `Finish` replay),
and `Read`s execute against one registration's table without reallocating `token`. -/
public structure RegisteredCorrespondence (server : _root_.Grpc.Server) (table : Registration)
    (policy : Policy) (limits : Limits) (planner : Server.Planner)
    (call : Call) (token : String) (snapshot : Snapshot) (inputs : List (List Snapshot.Request))
    (pages : List Response.Page) (startRead lastRead : World)
    (extent : Nat) (first last : World) (published : Entries) : Prop where
  /-- Server route registration and upload table allocation at startup. -/
  installed : ∃ u v, register (nativeServer planner limits) policy limits planner u = .ok server v ∧
    (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v
  /-- Faithfulness of decoding each encoded Append request batch. -/
  inputCodec : ∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
    (Client.encode snapshot part) = .ok part.toArray
  /-- Serialized Begin, Append, Close, Solve, Publish, and Finish-reply history. -/
  beginAndFinish : ∃ (opened chargedAtBegin : Nat) (startTbl ready : Entries)
      (finishA midF : World) (pagesIn : Array Page) (nowHeld : Nat) (held : Entries)
      (pubA pubB : World) (completed : Nat) (rows : Array ByteArray) (completedAt : Nat),
    (Edit.begin token (Server.common snapshot) chargedAtBegin).commit policy opened startTbl =
      (.ok (Server.ack token (Server.common snapshot) 0 snapshot.requests.size), ready) ∧
    Server.Appended policy token snapshot 0 ready inputs (Server.beforeEdit table finishA) ∧
    Server.Applied table policy (Edit.close ⟨token, toString snapshot.requests.size⟩)
      (Server.common snapshot, .compute pagesIn) finishA midF nowHeld held ∧
    Server.solve planner policy.retainedBytes (Server.common snapshot) pagesIn first =
      .ok (.ok rows) last ∧
    ReflTransGen (Edit.Change policy token) held (Server.beforeEdit table pubA) ∧
    Server.Applied table policy (Edit.publish token (.ok rows)) (.ok rows) pubA pubB completed published ∧
    (let resp := Server.ack token (Server.common snapshot) 0 rows.size
     Client.decodeAck resp.encode = .ok resp) ∧
    (extent = rows.size ∨
      ∃ u v pay status,
        Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish"
          #[UploadPosition.encode ⟨token, toString snapshot.requests.size⟩] pay status u v ∧
        status.code = .ok ∧
        UploadPosition.decode (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) =
          .ok ⟨token, toString snapshot.requests.size⟩ ∧
        ReflTransGen (Edit.Change policy token) published (Server.beforeEdit table u) ∧
        Client.decodeAck pay = .ok ⟨token, snapshot.id, toString 0, toString extent⟩) ∧
    published[token]? = some ⟨Server.common snapshot, completedAt, .finished (.ok rows)⟩
  /-- Matched Read invocations along the published history. -/
  reads : RegisteredReads server table policy call token snapshot 0 startRead published pages lastRead
  /-- Selection batch codec assumption for nonempty results. -/
  outputCodec : 0 < extent → ∀ candidate, planner snapshot first = .ok (.ok candidate) last →
    snapshot.Valid candidate → Delivery.Codec snapshot candidate

private theorem empty_plan_eq {snapshot : Snapshot} {p : Snapshot.Plan}
    (id : p.snapshotId = snapshot.id) (size : p.selected.size = 0) : p = ⟨snapshot.id, #[]⟩ := by
  rcases p; simp_all [Array.eq_empty_of_size_eq_zero]

/-- Core refinement theorem: any successful client `Read.readPlan` paired with a
`RegisteredCorrespondence` on one listener proves that the server's planner produced the
reconstructed plan on the assembled snapshot and realizes the global protocol session. -/
public theorem registered_correspondence {server : _root_.Grpc.Server} {table : Registration}
    {policy : Policy} {limits : Limits} {planner : Server.Planner}
    {call : Call} {token : String} {snapshot : Snapshot} {inputs : List (List Snapshot.Request)}
    {pages : List Response.Page} {startRead lastRead : World} {extent : Nat}
    {first last : World} {published : Entries} {plan : Snapshot.Plan}
    (inputsOrder : inputs.flatten = snapshot.requests.toList)
    (inputsPos : ∀ rows ∈ inputs, 0 < rows.length)
    (bound : extent ≤ snapshot.requests.size)
    (_trace : Read.Trace call token snapshot 0 startRead pages lastRead)
    (reconstructed : Response.reconstruct token snapshot extent pages = .ok plan)
    (read : Read.readPlan call token snapshot extent startRead = .ok (.ok plan) lastRead)
    (corr : RegisteredCorrespondence server table policy limits planner call token snapshot inputs
      pages startRead lastRead extent first last published) :
    planner snapshot first = .ok (.ok plan) last ∧
    (Placement.Upload.Global.service (fun s p => planner s first = .ok (.ok p) last)
      snapshot plan).MTr .ready
      (Placement.Upload.Session.history snapshot token extent inputs (pages.map (·.rows.toList)) plan)
      (.done plan) ∧
    Placement.Upload.Global.Projects snapshot
      (Placement.Upload.Session.history snapshot token extent inputs (pages.map (·.rows.toList)) plan) := by
  obtain ⟨u, v, registered, allocated⟩ := corr.installed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, completedAt, issued, appended, permit, solved, _, _, roundtrip, extentEvidence, stored⟩ := corr.beginAndFinish
  obtain ⟨_, _, _, assembled⟩ := appended.assembled inputsOrder corr.inputCodec issued permit.2.1
  obtain ⟨s, retained, inEq, ran, valid, rfl, _⟩ := Server.solve_ok solved; rw [assembled] at inEq; cases inEq
  have countEq : extent = (Delivery.encodeRows retained).size := by
    rcases extentEvidence with eq | ⟨fu, fv, pay, status, fran, good, reqDec, hist, ackDec⟩
    · exact eq
    · obtain ⟨_, input, wire, _, _, created, single, parsed, receipt, _⟩ := Server.finish_receipt registered fran good
      rw [allocated] at created; cases created; cases (by simpa using single : UploadPosition.encode _ = input)
      cases fields : Grpc.checkFields (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) #[text, text] <;> simp_all [SeqRight.seqRight, Except.bind]
      subst wire; obtain ⟨rfl, okEq, _⟩ := receipt.replay stored hist; cases okEq; rw [roundtrip] at ackDec
      exact Nat.repr_injective (congrArg UploadAck.total (Except.ok.inj ackDec)).symm
  obtain ⟨aligned, ordered, sizeEq, idEq, validPlan⟩ := Response.reconstruct_exact reconstructed
  have served : Server.Served call token snapshot startRead extent ⟨Server.common snapshot, completedAt, .finished (.ok (Delivery.encodeRows retained))⟩ :=
    fun _ _ ptrace _ hbound hcursor _ _ _ _ got dec => registeredReads_served_aux .refl stored corr.reads aligned ptrace _ hbound (by simpa using hcursor) got dec
  have planEq : planner snapshot first = .ok (.ok plan) last := by
    by_cases zero : extent = 0
    · rw [empty_plan_eq idEq (sizeEq.trans zero)]
      rw [empty_plan_eq ((snapshot.validate_iff retained).mp valid).2.1 (by simpa [Delivery.encodeRows] using countEq.symm.trans zero)] at ran
      exact ran
    · exact (Server.recovery_iff assembled solved read served (corr.outputCodec (Nat.pos_of_ne_zero zero))).mpr (fun h => (zero h).elim)
  have globalTrace := (Placement.Upload.Global.lift_trace (produces := fun s p => planner s first = .ok (.ok p) last)
    (retained := plan) (Placement.Upload.Session.history_trace (token := token)
      (Placement.Upload.assemble_position snapshot inputs (by rw [inputsOrder, Array.toArray_toList]))
      inputsPos bound (Client.reads_positive aligned) (by simpa only [List.flatMap_def] using ordered)
      sizeEq idEq validPlan) ⟨planEq, rfl⟩).1
  exact ⟨planEq, globalTrace, (Placement.Upload.Global.exchange_trace globalTrace).2.2⟩

private theorem correspondence_epilogue {server : _root_.Grpc.Server} {table : Registration}
    {policy : Policy} {limits : Limits} {planner : Server.Planner}
    {call : Call} {token : String} {snapshot : Snapshot} {inputs : List (List Snapshot.Request)}
    {pages : List Response.Page} {startRead lastRead : World} {first last : World}
    {published : Entries} {plan : Snapshot.Plan}
    (assembled : Placement.Upload.assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩
      (Placement.Upload.position inputs) = some snapshot)
    (appsPos : ∀ rows ∈ inputs, 0 < rows.length)
    (bound : plan.selected.size ≤ snapshot.requests.size)
    (trace : Read.Trace call token snapshot 0 startRead pages lastRead)
    (recon : Response.reconstruct token snapshot plan.selected.size pages = .ok plan)
    (rd : Read.readPlan call token snapshot plan.selected.size startRead = .ok (.ok plan) lastRead)
    (corr : RegisteredCorrespondence server table policy limits planner call token snapshot inputs
      pages startRead lastRead plan.selected.size first last published) :
    planner snapshot first = .ok (.ok plan) last ∧
    (planner = firstFitPlanner → Placement.Service.Delivered Placement.Service.firstFit snapshot plan) ∧
    (Placement.Upload.Global.service (fun s p => planner s first = .ok (.ok p) last) snapshot plan).MTr .ready
      (Placement.Upload.Session.history snapshot token plan.selected.size inputs (pages.map (·.rows.toList)) plan) (.done plan) ∧
    Placement.Upload.Global.Projects snapshot
      (Placement.Upload.Session.history snapshot token plan.selected.size inputs (pages.map (·.rows.toList)) plan) := by
  obtain ⟨ran, glob, proj⟩ := registered_correspondence (Placement.Upload.Session.input_order assembled) appsPos bound trace recon rd corr
  exact ⟨ran, fun ref => (Placement.Service.firstFit_iff ..).mpr (by
    rw [ref] at ran; apply Hydra.WP.Triple.of_ok ran; unfold firstFitPlanner
    open scoped Hydra.WP in set_option experimental.vcgen true in vcgen
    cases planned : snapshot.plan <;> simp_all [Except.mapError]), glob, proj⟩

/-- Unified correspondence for both `planBefore` and `planWithFinishRetryBefore`. -/
public theorem plan_correspondence {name : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Limits} {snapshot : Snapshot} {plan : Snapshot.Plan}
    {before after : World} {withRetry : Bool}
    (ok : (if withRetry then planWithFinishRetryBefore name address deadline snapshot limits before
        else planBefore name address deadline snapshot limits before) = .ok (.ok plan) after) :
    let peer : Client.Endpoint := fun d => Grpc.unaryPayloadBefore name address d limits service
    let call := peer deadline
    ∃ token inputs pages opened sealed sent startRead lastRead,
      Client.Acknowledged call "Begin" (Client.header snapshot).encode before
        ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened ∧
      Client.Appends call token snapshot 0 opened inputs sealed ∧
      inputs.flatten = snapshot.requests.toList ∧
      (if withRetry then Client.FinishGap call
        (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed sent
        else sealed = sent) ∧
      Client.Acknowledged call "Finish"
        (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sent
        ⟨token, snapshot.id, toString 0, toString plan.selected.size⟩ startRead ∧
      Read.Trace call token snapshot 0 startRead pages lastRead ∧
      Response.reconstruct token snapshot plan.selected.size pages = .ok plan ∧
      Client.Cleanup peer deadline token lastRead after ∧
      ∀ server table policy planner first last published,
        RegisteredCorrespondence server table policy limits planner call token snapshot inputs
          pages startRead lastRead plan.selected.size first last published →
        planner snapshot first = .ok (.ok plan) last ∧
        (planner = firstFitPlanner →
          Placement.Service.Delivered Placement.Service.firstFit snapshot plan) ∧
        (Placement.Upload.Global.service (fun s p => planner s first = .ok (.ok p) last)
          snapshot plan).MTr .ready
          (Placement.Upload.Session.history snapshot token plan.selected.size inputs
            (pages.map (·.rows.toList)) plan) (.done plan) ∧
        Placement.Upload.Global.Projects snapshot
          (Placement.Upload.Session.history snapshot token plan.selected.size inputs
            (pages.map (·.rows.toList)) plan) := by
  cases withRetry <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok ⊢
  · unfold planBefore at ok; split at ok; · cases (pure_ok ok).1
    obtain ⟨_, token, extent, startRead, lastRead, ⟨_, bound, opened, sealed, inputs, began, apps, assembled, closed⟩, rd, cln⟩ := Client.run_success ok
    obtain ⟨pages, trace, recon⟩ := Read.readPlan_trace rd; obtain ⟨_, _, sizeEq, _⟩ := Response.reconstruct_exact recon; subst extent
    exact ⟨token, inputs, pages, opened, sealed, sealed, startRead, lastRead, began, apps,
      Placement.Upload.Session.input_order assembled, rfl, closed, trace, recon, cln, fun _ _ _ _ _ _ _ => correspondence_epilogue assembled apps.positive bound trace recon rd⟩
  · unfold planWithFinishRetryBefore at ok; split at ok; · cases (pure_ok ok).1
    obtain ⟨_, token, extent, startRead, lastRead, ⟨_, bound, opened, sealed, inputs, began, apps, assembled, payFin, callFin, decFin⟩, rd, cln⟩ := Client.run_success ok
    obtain ⟨sent, gapOk, lastFin⟩ := Client.retryFinish_ok callFin; rw [Client.reads_retry] at rd
    obtain ⟨pages, trace, recon⟩ := Read.readPlan_trace rd; obtain ⟨_, _, sizeEq, _⟩ := Response.reconstruct_exact recon; subst extent
    exact ⟨token, inputs, pages, opened, sealed, sent, startRead, lastRead, began, Client.appends_retry apps,
      Placement.Upload.Session.input_order assembled, gapOk, ⟨payFin, lastFin, decFin⟩, trace, recon, cln,
      fun _ _ _ _ _ _ _ => correspondence_epilogue assembled (Client.appends_retry apps).positive bound trace recon rd⟩

/-- Delivering `Release` to the same registration after publication (without reallocation)
recovers the header's release acknowledgment, erases the entry, and makes subsequent
`Finish`, `Read`, and `Release` return `NOT_FOUND`. -/
public theorem cleanup_after_publish {server : _root_.Grpc.Server} {table : Registration}
    {policy : Policy} {limits : Limits} {planner : Server.Planner} {u v a b attempt : World}
    {token : String} {header : Header} {completed : Nat} {outcome : Outcome}
    {published next : Entries} {payload input : ByteArray} {status : Status}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v)
    (stored : published[token]? = some ⟨header, completed, .finished outcome⟩)
    (beforeRelease : ReflTransGen (Edit.Change policy token) published (Server.beforeEdit table a))
    (ran : Ran server "/hydra.scheduler.v1.SnapshotUpload/Release"
      #[(UploadId.mk token).encode] payload status a b)
    (good : status.code = .ok)
    (codec : (Grpc.checkFields (UploadId.mk token).encode #[text] *>
      UploadId.decode (UploadId.mk token).encode) = .ok ⟨token⟩)
    (released : Server.Applied table policy (Edit.release token)
      (Server.ack token header 0 0) a b (IO.monoMsNow (table.mutex.lock a).state).val next)
    (afterRelease : ReflTransGen (Edit.Change policy token) next (Server.beforeEdit table attempt))
    (fits : input.size ≤ limits.requestBytes) :
    payload = (Server.ack token header 0 0).encode ∧
    next[token]? = none ∧
    (∀ extent, (Grpc.checkFields input #[text, text] *> UploadPosition.decode input) =
        .ok ⟨token, extent⟩ →
      Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish" #[input] ByteArray.empty
        ⟨.notFound, "unknown or expired placement upload", none⟩ attempt
        (Server.afterRefusal table policy attempt)) ∧
    (∀ offset hint, (Grpc.checkFields input #[text, text, text] *> Server.decodeRead input) =
        .ok (⟨token, offset⟩, hint) →
      Ran server "/hydra.scheduler.v1.SnapshotUpload/Read" #[input] ByteArray.empty
        ⟨.notFound, "unknown or expired placement upload", none⟩ attempt
        (Server.afterRefusal table policy attempt)) ∧
    ((Grpc.checkFields input #[text] *> UploadId.decode input) = .ok ⟨token⟩ →
      Ran server "/hydra.scheduler.v1.SnapshotUpload/Release" #[input] ByteArray.empty
        ⟨.notFound, "unknown or expired placement upload", none⟩ attempt
        (Server.afterRefusal table policy attempt)) := by
  obtain ⟨_, _, _, _, now, _, created, single, parsed, app, encoded, gone⟩ := Server.release_receipt registered ran good
  rw [allocated] at created; cases created; cases (by simpa using single : (UploadId.mk token).encode = _); rw [codec] at parsed; cases parsed
  obtain ⟨⟨h', _, ph⟩, get, rel, rfl, _⟩ := release_run_ok (Server.commit_ok app.2.1)
  have steps := (Edit.history_steps beforeRelease).trans (Lifetime.sweep_steps (Server.beforeEdit table a) token now policy.idleMs)
  rw [stored] at steps; dsimp only [Server.beforeEdit] at steps; rw [get] at steps
  obtain ⟨hHdr, hPhase⟩ := Lifetime.finished_stable steps; dsimp only at hHdr hPhase; subst h' hPhase; cases rel
  obtain rfl := app.1; obtain ⟨_, rfl⟩ := Prod.mk.inj (released.2.1.symm.trans app.2.1)
  exact ⟨encoded, gone, Server.missing_after_changes registered allocated gone afterRelease fits⟩

end Hydra.Scheduler.Grpc.Upload


