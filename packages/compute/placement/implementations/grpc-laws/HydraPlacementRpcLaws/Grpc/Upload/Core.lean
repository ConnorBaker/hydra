module

public import HydraPlacementRpc.Grpc.Upload
public import HydraPlacementRpcLaws.Grpc
public import HydraPlacementRpcLaws.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
public import HydraPlacementRpcLaws.Grpc.Upload.History
public import HydraPlacementLaws.Protocol.PlacementUpload
public import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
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
private theorem reads_positive {pages : List Response.Page} {extent offset : Nat}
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
private theorem sendPages_trace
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
private theorem run_return (ok : run endpoint deadline snapshot limits before = .ok outcome after) :
    Return endpoint deadline snapshot limits before outcome after := by
  unfold run at ok; apply Triple.of_ExceptT_run ok
  vcgen <;> cases h : snapshot.validate ⟨snapshot.id, #[]⟩ <;> simp_all +zetaDelta [Except.mapError, EIO.pure_eq] <;> subst_vars
  all_goals first
    | exact .invalid ‹_› | exact .failed ‹_› ‹_› | exact .rejected ‹_› (ack_ok ‹_›) ‹_›
    | exact .attempted (opened := ‹_›) ‹_› (by rw [acceptBegin_ok ‹_›]; exact ack_ok ‹_›) ‹_› ⟨_, _, _, by rw [Hydra.WP.EIO.lift_BaseIO_eq, ‹IO.monoMsNow _ = _›], ‹_›⟩

/-- A successful caller has the entire input exchange, read loop, and cleanup attempt. -/
private theorem run_success (ok : run endpoint deadline snapshot limits before = .ok (.ok plan) after) :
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
private theorem append_size (token : String) (offset : Nat) (packed : ByteArray) :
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

end Hydra.Scheduler.Grpc.Upload
