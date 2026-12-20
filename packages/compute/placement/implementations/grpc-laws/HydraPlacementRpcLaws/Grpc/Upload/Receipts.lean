module

public import HydraPlacementRpcLaws.Grpc.Routes
public import HydraPlacementRpcLaws.Grpc.Upload.Input
public import HydraPlacementRpcLaws.Grpc.Upload.ReceiptSize
import HydraTransportLaws.Proto.Size
import all HydraPlacementLaws.Protocol.PlacementUpload.Session
import all HydraPlacementRpc.Envelope
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpc.Grpc.Upload
import all HydraPlacementRpc.Grpc.Upload.Delivery
import all HydraPlacementRpc.Grpc.Upload.Server
import all HydraPlacementRpcLaws.Grpc
import all HydraPlacementRpcLaws.Grpc.Routes
import all HydraPlacementRpcLaws.Grpc.Upload.Allocation
import all HydraPlacementRpcLaws.Grpc.Upload.ReceiptSize
import all HydraPlacementRpcLaws.Grpc.Upload.Trace
import all Grpc.Server
import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex

/-! Begin admits only allocations whose Finish and acknowledgment fit the listener.
A cut after allocation can still hide the handle from the caller. Read
copies a page source before rendering it outside the lock. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol.Placement.Upload (Header)
open hydra_scheduler_v1 (UploadAck UploadHeader UploadPosition UploadId)
open Envelope (Limits)
open Read (World)
open Lifetime (Entries)
open Hydra.Transport.Grpc (oneRequest oneRequest_singleton)
open Hydra.Transport.Grpc.Routes (Ran.of_unique registerUnaryList)
open Hydra.Scheduler.Grpc.Routes (method_ok uploadEntries upload_register_ok upload_unique)
open _root_.Grpc (ServiceMethod)

variable {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
  {planner : Server.Planner} {u v a b : World} {input payload : ByteArray}
  {messages : Array ByteArray} {status : _root_.Grpc.Status}

private theorem route
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v) :
    ∃ table : Registration,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      Hydra.Transport.Grpc.Routes.lookup server "/hydra.scheduler.v1.SnapshotUpload/Begin" =
        some (.clientStream (oneRequest (handleMethod limits #[nested, text] UploadHeader.decode
          (begin (State.mk policy table planner) limits) UploadAck.encode))) := by
  have uniq := upload_unique registered
  obtain ⟨table, created, rfl⟩ := upload_register_ok registered
  let state : State := ⟨policy, table, planner⟩
  let entry : ServiceMethod := ⟨Upload.service, "Begin", .clientStream (oneRequest
    (handleMethod limits #[nested, text] UploadHeader.decode (begin state limits) UploadAck.encode))⟩
  have installed : entry ∈ (registerUnaryList (nativeServer planner limits)
      (uploadEntries limits state)).methods := by
    rw [← Array.mem_toList_iff]
    simp [entry, state, uploadEntries, registerUnaryList, Hydra.Transport.Grpc.registerUnary,
      _root_.Grpc.Server.registerClientStream]
  have pathEq : Hydra.Transport.Grpc.Routes.path entry = "/hydra.scheduler.v1.SnapshotUpload/Begin" := rfl
  exact ⟨table, created, pathEq ▸ Hydra.Transport.Grpc.Routes.Unique.resolves uniq installed⟩

private theorem Server.begin_refused_aux {wire : UploadHeader} {header : Header} {token : String}
    {errStatus : _root_.Grpc.Status}
    (notOk : (errStatus.code == .ok) = false)
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (checkFields input #[nested, text] *> UploadHeader.decode input) = .ok wire)
    (checked : openHeader wire = .ok header)
    {table : Registration}
    (allocated : (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v)
    (drawn : draw table a = .ok (.ok token) b)
    (body : (if (Server.ack token header header.requestCount header.requestCount).encode.size > limits.replyBytes then
        (ExceptT.mk (pure (.error (.resourceExhausted "scheduler upload reply is too large"))) : Transfer UploadAck)
      else if (⟨token, toString header.requestCount⟩ : UploadPosition).encode.size > limits.requestBytes then
        ExceptT.mk (pure (.error (.resourceExhausted "scheduler upload Finish is too large")))
      else
        edit (State.mk policy table planner) (.begin token header input.size)).run b =
      .ok (.error errStatus) b) :
    Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Begin" #[input] ByteArray.empty
      errStatus a b := by
  obtain ⟨_, created, path⟩ := route registered
  rw [allocated] at created
  cases created
  refine ⟨_, path, ?_⟩
  rw [oneRequest_singleton]
  unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  refine Hydra.WP.EIO.bind_ok_iff.mpr ⟨.error errStatus, b, ?_, by
    simp only [notOk, Bool.false_eq_true, ↓reduceIte]
    exact Hydra.WP.EIO.pure_eq _ _⟩
  unfold begin
  rw [checked]
  dsimp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.mk]
  refine Hydra.WP.EIO.bind_ok_iff.mpr ⟨.ok header, a, Hydra.WP.EIO.pure_eq _ _, ?_⟩
  exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨_, _, drawn, body⟩

/-- Once the draw completes, a final cursor receipt too
large for the reply budget returns at the draw's output world. -/
public theorem Server.begin_refused {wire : UploadHeader} {header : Header} {token : String}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (checkFields input #[nested, text] *> UploadHeader.decode input) = .ok wire)
    (checked : openHeader wire = .ok header)
    {table : Registration}
    (allocated : (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v)
    (drawn : draw table a = .ok (.ok token) b)
    (large : limits.replyBytes < (ack token header header.requestCount header.requestCount).encode.size) :
    Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Begin" #[input] ByteArray.empty
      (.resourceExhausted "scheduler upload reply is too large") a b :=
  Server.begin_refused_aux rfl registered fits decoded checked allocated drawn (by
    simp only [ite_eq_left large]
    exact Hydra.WP.EIO.pure_eq _ _)

/-- Even when the reply fits, a Finish outside the request envelope
ends Begin at the draw, before taking the table lock. -/
public theorem Server.begin_finish_refused {wire : UploadHeader} {header : Header} {token : String}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (checkFields input #[nested, text] *> UploadHeader.decode input) = .ok wire)
    (checked : openHeader wire = .ok header)
    {table : Registration}
    (allocated : (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v)
    (drawn : draw table a = .ok (.ok token) b)
    (reply : (ack token header header.requestCount header.requestCount).encode.size ≤ limits.replyBytes)
    (large : limits.requestBytes < (UploadPosition.encode ⟨token, toString header.requestCount⟩).size) :
    Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Begin" #[input] ByteArray.empty
      (.resourceExhausted "scheduler upload Finish is too large") a b :=
  Server.begin_refused_aux rfl registered fits decoded checked allocated drawn (by
    simp only [ite_eq_right (Nat.not_lt.mpr reply), ite_eq_left large]
    exact Hydra.WP.EIO.pure_eq _ _)

open Hydra.Transport.Proto.Size (varint_grows)

namespace Client

open hydra_scheduler_v1 (UploadInputPage)
open Hydra.Scheduler.Grpc (encodePlanningRequest)

/-- The first refused request, even alone in an Append at the actual new
offset, would exceed the request limit after generated protobuf encoding. -/
public theorem PackingRefusal.encoded {rows : List Snapshot.Request} {call : Read.Call}
    {token : String} {snapshot : Snapshot} {err : PlanError} {start : Nat} {before after : World}
    (refused : PackingRefusal call limits token snapshot err start rows before after) :
    ∃ pages row tail, Appends call token snapshot start before pages after ∧
      rows = pages.flatten ++ row :: tail ∧
      limits.requestBytes < (UploadInputPage.encode
        ⟨token, toString (start + pages.flatten.length), Grpc.encodeRequestEntry snapshot.resources row⟩).size := by
  obtain ⟨_, pages, row, tail, calls, order, large⟩ := refused
  refine ⟨pages, row, tail, calls, order, ?_⟩
  let item := encodePlanningRequest (snapshot.resources.map (·.name)) row
  have pos : 0 < (Grpc.encodeRequestEntry snapshot.resources row).size := by
    change 0 < (Proto.Wire.encodeBytes ByteArray.empty 1 item).size
    simp only [Proto.Wire.encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) ((varint_grows _ _).trans_le (Nat.le_add_right _ _))
  rw [append_size, ite_eq_right (by simp [ByteArray.isEmpty, Nat.ne_of_gt pos])]
  exact large

end Client

private theorem release_le_finish (token : String) (count : Nat) :
    (UploadId.encode ⟨token⟩).size ≤ (UploadPosition.encode ⟨token, toString count⟩).size := by
  have grows (acc : ByteArray) : acc.size ≤ (Proto.Wire.encodeString acc 2 count.repr).size := by
    simp only [Proto.Wire.encodeString, Bytes.Pool.pushBytes, ByteArray.size_append]
    exact (Nat.le_of_lt (varint_grows _ _)).trans
      ((Nat.le_of_lt (varint_grows _ _)).trans (Nat.le_add_right _ _))
  simp only [UploadId.encode, UploadPosition.encode, Nat.toString_eq_repr,
    String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run]
  split <;> exact grows _

/-- A single serialized edit at the table allocated by registration.
This records the reference read, transition and reference write in IO order. -/
public def Edit.Applied (table : Registration) (policy : Policy) (op : Edit α)
    (value : α) (a b : World) (now : Nat) (next : Entries) : Prop :=
  let ref := Hydra.WP.Mutex.ref table.toMutex
  let time := IO.monoMsNow (table.mutex.lock a).state
  let previous := (ref.get : BaseIO _) time.state
  time.val = now ∧ op.commit policy now previous.val = (.ok value, next) ∧
    (table.mutex.unlock ((ref.set next : BaseIO Unit) previous.state).state).state = b

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem applied {table : Registration} {op : Edit α} {value : α}
    (ok : (edit (State.mk policy table planner) op).run a = .ok (.ok value) b) :
    ∃ now next, op.Applied table policy value a b now next := by
  unfold edit ExceptT.run at ok
  dsimp only [ExceptT.mk] at ok
  apply Hydra.WP.Triple.of_ok ok
  vcgen
  exact ⟨_, _, rfl, Prod.ext (by simp_all) rfl, by simp_all⟩

end

/-- An OK Begin at the native path is backed by one draw and one table
allocation. The receipt names that exact entry and fits the reply budget.
The server also has room for the corresponding Finish and Release requests. -/
public theorem Server.begin_receipt
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Begin" messages payload status a b)
    (good : status.code = .ok) (native : limits.replyBytes ≤ Envelope.nativeMaxBytes) :
    ∃ table : Registration, ∃ input wire header token raw middle now next,
      let reply := ack token header 0 header.requestCount
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (checkFields input #[nested, text] *> UploadHeader.decode input) = .ok wire ∧
      openHeader wire = .ok header ∧ issue table a = .ok (.ok raw) middle ∧ Drawn token raw ∧
      (Edit.begin token header input.size).Applied table policy reply middle b now next ∧
      next[token]? = some ⟨header, now, .receiving input.size 0 #[]⟩ ∧
      payload = reply.encode ∧ payload.size ≤ limits.replyBytes ∧
      (UploadPosition.encode ⟨token, toString header.requestCount⟩).size ≤ limits.requestBytes ∧
      (UploadId.encode ⟨token⟩).size ≤ limits.requestBytes ∧
      ∀ i j, i ≤ header.requestCount → j ≤ header.requestCount →
        (ack token header i j).encode.size ≤ limits.replyBytes := by
  obtain ⟨table, created, path⟩ := route registered
  obtain ⟨handle, found, run⟩ := ran
  rw [path] at found
  cases found
  obtain ⟨input, wire, reply, single, decoded, ok, rfl⟩ := method_ok run good
  unfold begin at ok
  cases parsed : openHeader wire with
  | error =>
    rw [parsed] at ok
    dsimp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.mk] at ok
    obtain ⟨_, _, h1, h2⟩ := Hydra.WP.EIO.bind_ok ok
    obtain ⟨rfl, rfl⟩ := Hydra.WP.EIO.pure_ok h1
    dsimp only [ExceptT.bindCont] at h2
    cases (Hydra.WP.EIO.pure_ok h2).1
  | ok header =>
    rw [parsed] at ok
    dsimp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.mk] at ok
    obtain ⟨_, _, h1, ok⟩ := Hydra.WP.EIO.bind_ok ok
    obtain ⟨rfl, rfl⟩ := Hydra.WP.EIO.pure_ok h1
    dsimp only [ExceptT.bindCont] at ok
    obtain ⟨result, middle, drawn, action⟩ := Hydra.WP.EIO.bind_ok ok
    rcases result with _ | token
    · cases (Hydra.WP.EIO.pure_ok action).1
    dsimp only [ExceptT.bindCont] at action
    split at action
    · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at action
      cases (Hydra.WP.EIO.pure_ok action).1
    rename_i fits
    split at action
    · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at action
      cases (Hydra.WP.EIO.pure_ok action).1
    rename_i request
    have accepted := Nat.le_of_not_gt request
    obtain ⟨now, next, appliedOp⟩ := applied action
    have committed := appliedOp.2.1
    obtain ⟨raw, source, attributed, visible⟩ := begin_ok drawn committed
    have same : reply = ack token header 0 header.requestCount := by
      have hit := commit_ok committed
      simp only [Edit.run, bind, Except.bind] at hit
      repeat' first | contradiction | split at hit
      cases hit
      rfl
    subst reply
    have bounded := native.trans_lt (by decide : Envelope.nativeMaxBytes < UInt64.size)
    refine ⟨table, input, wire, header, token, raw, middle, now, next, created, single,
      decoded, parsed, source, attributed, appliedOp, visible, rfl, ?_, accepted,
      (release_le_finish token header.requestCount).trans accepted, ?_⟩
    · exact ack_fits bounded (Nat.le_of_not_gt fits) (Nat.zero_le _) (Nat.le_refl _)
    · exact fun _ _ => ack_fits bounded (Nat.le_of_not_gt fits)

/-- An error returned by the Begin endpoint ends the caller immediately,
without identifying whether the server allocated an entry. -/
public theorem Client.begin_failed {snapshot : Snapshot} {err : PlanError}
    {endpoint : Endpoint} {deadline : Nat}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (failed : endpoint deadline "Begin" (header snapshot).encode a = .ok (.error err) b) :
    run endpoint deadline snapshot limits a = .ok (.error err) b := by
  unfold run
  simp only [valid, Except.mapError, MonadExcept.ofExcept, ExceptT.mk]
  dsimp only [Bind.bind, ExceptT.bind]
  have unavailable : (ack "Begin" (header snapshot).encode
      { call := endpoint deadline, limits, snapshot }).run a = .ok (.error err) b :=
    Hydra.WP.EIO.bind_ok_iff.mpr ⟨_, _, failed, Hydra.WP.EIO.pure_eq _ _⟩
  refine Hydra.WP.EIO.bind_ok_iff.mpr ⟨_, _, Hydra.WP.EIO.pure_eq _ _, ?_⟩
  dsimp only [ExceptT.bindCont]
  exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨_, _, unavailable, Hydra.WP.EIO.pure_eq _ _⟩

open hydra_scheduler_v1 (UploadOutputPage)
open Hydra.WP.ExceptT (bind_ok)

/-- The optional hint cannot change the lookup position. -/
public theorem Server.decodeRead_position {wire : UploadPosition} {hint : Option Nat}
    (ok : (checkFields input #[text, text, text] *> decodeRead input) = .ok (wire, hint)) :
    UploadPosition.decode input = .ok wire := by
  simp only [decodeRead, SeqRight.seqRight, bind, Except.bind, pure, Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; assumption

/-- The final encoded-size check covers the end cursor as well as data pages. -/
public theorem Server.renderRead_ok {token : String} {limit : Nat} {view : View}
    {range : UploadAck} {page : UploadOutputPage}
    (ok : renderRead token limit view = .ok (range, page)) :
    render token limit view = .ok (range, page) ∧ page.encode.size ≤ limit := by
  simp only [renderRead, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · contradiction
  · split at ok
    · cases ok
    · cases ok
      exact ⟨by assumption, Nat.le_of_not_gt (by assumption)⟩

/-- An OK Read at the registered path copies from the listener's mutex,
refreshes the table and renders the copy. The key need not survive delivery. -/
public theorem Server.read_receipt
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Read" messages payload status a b)
    (good : status.code = .ok) :
    ∃ table : Registration, ∃ input wire hint view now next range encoded bytes,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (checkFields input #[text, text, text] *> decodeRead input) = .ok (wire, hint) ∧
      (Edit.read wire).Applied table policy view a b now next ∧
      render wire.upload_id (readLimit limits.replyBytes hint) view = .ok (range, ⟨encoded, bytes⟩) ∧
      payload.size ≤ limits.replyBytes ∧ (∀ n, hint = some n → payload.size ≤ n) ∧
      payload = UploadOutputPage.encode ⟨encoded, bytes⟩ := by
  have uniq := upload_unique registered
  obtain ⟨table, created, rfl⟩ := upload_register_ok registered
  let state : State := State.mk policy table planner
  let readHandle := handleMethod limits #[text, text, text] Server.decodeRead
    (fun request _ => read state limits request) UploadOutputPage.encode
  have installed : (⟨Upload.service, "Read", .clientStream (oneRequest readHandle)⟩ :
      ServiceMethod) ∈ (registerUnaryList (nativeServer planner limits)
        (uploadEntries limits state)).methods := by
    rw [← Array.mem_toList_iff]
    simp [readHandle, uploadEntries, registerUnaryList, Hydra.Transport.Grpc.registerUnary,
      _root_.Grpc.Server.registerClientStream]
  have run := (Ran.of_unique uniq installed (messages := messages) (payload := payload)
    (status := status) (s := a) (t := b)).mp ran
  obtain ⟨input, ⟨wire, hint⟩, reply, single, decoded, ok, rfl⟩ := method_ok run good
  obtain ⟨view, mid, copied, step⟩ := bind_ok ok
  obtain ⟨⟨range, page⟩, _, rendered, final⟩ := bind_ok step
  obtain ⟨hf, rfl⟩ := Hydra.WP.EIO.pure_ok final
  cases hf
  obtain ⟨packed, rfl⟩ := Hydra.WP.EIO.pure_ok rendered
  obtain ⟨now, next, committed⟩ := applied copied
  obtain ⟨raw, fits⟩ := renderRead_ok packed
  obtain ⟨listener, caller⟩ := le_min_iff.mp fits
  refine ⟨table, input, wire, hint, view, now, next, range, reply.range, reply.selected,
    created, single, decoded, committed, raw, listener, ?_, rfl⟩
  rintro n rfl
  exact caller

open hydra_scheduler_v1 (UploadRead)

/-- The optional caller sends exactly the generated Read request for its
current position. The underlying endpoint retains the hard receive bound. -/
public theorem Client.withReadBudget_request (limits : Limits) (call : Read.Call)
    (token : String) (offset : Nat) :
    withReadBudget limits call "Read" (UploadPosition.encode ⟨token, toString offset⟩) =
      call "Read" (UploadRead.encode ⟨token, toString offset, toString limits.replyBytes⟩) := by
  simp only [withReadBudget, ite_true, UploadPosition.encode, UploadRead.encode,
    Nat.toString_eq_repr, String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, Id.run]
  split <;> rfl

/-- Given the codec round trip on this caller's request, a successful
registered Read looks up that cursor and returns a complete page within
both bounds. This also covers requests at the exact end. -/
public theorem Server.hinted_read {caller : Limits} {token : String} {offset : Nat}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Read" #[input] payload status a b)
    (good : status.code = .ok)
    (sent : input = UploadRead.encode ⟨token, toString offset, toString caller.replyBytes⟩)
    (codec : decodeRead (UploadRead.encode ⟨token, toString offset, toString caller.replyBytes⟩) =
      .ok (⟨token, toString offset⟩, some caller.replyBytes)) :
    payload.size ≤ min limits.replyBytes caller.replyBytes ∧
    ∃ table : Registration, ∃ view now next range page,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      (Edit.read ⟨token, toString offset⟩).Applied table policy view a b now next ∧
      render token (min limits.replyBytes caller.replyBytes) view = .ok (range, page) ∧
      payload = page.encode := by
  obtain ⟨table, bytes, wire, hint, view, now, next, range, encoded, data,
    created, single, parsed, copied, rendered, listener, client, output⟩ :=
    read_receipt registered ran good
  have same : input = bytes := by simpa using single
  subst bytes
  rw [← sent] at codec
  cases fields : checkFields input #[text, text, text] with
  | error => rw [fields] at parsed; cases parsed
  | ok result =>
    cases result
    rw [fields] at parsed
    cases Prod.mk.inj (Except.ok.inj (codec.symm.trans parsed)) with
    | intro left right =>
      subst wire hint
      exact ⟨le_min listener (client _ rfl), table, view, now, next, range, ⟨encoded, data⟩,
        created, copied, rendered, output⟩

open Hydra.Protocol.Placement.Upload
open Server (Log)

/-- One accepted page of a paired Read extends the actual client trace and
the table log at the same cursor. The caller advances by the decoded rows.
The two codec premises concern the request and reply envelope only. -/
public theorem Client.read_step {call : Read.Call} {before after : World} {token : String}
    {snapshot : Snapshot} {selected updated : Response.Rows} {extent : Nat}
    {range : UploadAck} {bytes : ByteArray}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (received : call "Read" (UploadPosition.encode ⟨token, toString selected.size⟩) before =
      .ok (.ok payload) after)
    (decoded : Read.decode payload = .ok (range, bytes))
    (accepted : Response.push token snapshot extent selected range
      (fun _ => decodeSelectionBatch snapshot bytes) = .ok updated)
    (sent : messages[0]? = some (UploadPosition.encode ⟨token, toString selected.size⟩))
    (ran : Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Read" messages payload status a b)
    (good : status.code = .ok)
    (request : UploadPosition.decode (UploadPosition.encode ⟨token, toString selected.size⟩) =
      .ok ⟨token, toString selected.size⟩)
    (reply : ∀ ack : UploadAck, ∀ data, payload = UploadOutputPage.encode ⟨ack.encode, data⟩ →
      Read.decode payload = .ok (ack, data)) :
    ∃ table : Registration, ∃ view now next rows,
      let time := IO.monoMsNow (Server.mutexLock table.toMutex a).state
      let prior := ((Server.mutexRef table.toMutex).get : BaseIO Entries) time.state
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[UploadPosition.encode ⟨token, toString selected.size⟩] ∧
      (Edit.read ⟨token, toString selected.size⟩).Applied table policy view a b now next ∧
      (∀ draws tail last, Log policy token next draws tail last →
        Log policy token prior.val draws ((selected.size, range, bytes) :: tail) last) ∧
      decodeSelectionBatch snapshot bytes = .ok rows ∧ updated = selected ++ rows ∧
      (∀ tail last, Read.Trace call token snapshot updated.size after tail last →
        Read.Trace call token snapshot selected.size before (⟨range, rows⟩ :: tail) last) ∧
      (Session.caller snapshot).Tr (.reading token extent selected.toList)
        (.read token snapshot.id selected.size extent rows.toList)
        (.reading token extent updated.toList) := by
  obtain ⟨table, input, wire, _, view, now, next, ack, encoded, data,
    created, single, parsed, copied, rendered, _, _, output⟩ := Server.read_receipt registered ran good
  subst messages
  have same : input = UploadPosition.encode ⟨token, toString selected.size⟩ := Option.some.inj sent
  subst input
  cases request.symm.trans (Server.decodeRead_position parsed)
  have commit := copied.2.1
  obtain ⟨header, _, retained, _, _, same, _⟩ := Server.lookup_ok (Server.commit_ok commit)
  subst view
  obtain ⟨_, encoding, _⟩ := Server.render_ok rendered
  subst encoded
  obtain ⟨ackEq, dataEq⟩ := Prod.mk.inj (Except.ok.inj (decoded.symm.trans (reply ack data output)))
  rw [← ackEq, ← dataEq] at rendered
  obtain ⟨rows, batch, pushed⟩ := Response.push_decoded accepted
  obtain ⟨_, positive, rfl⟩ := Response.push_exact (page := ⟨range, rows⟩) pushed
  have bound : selected.size + rows.size ≤ extent := by
    by_contra over
    cases h : Response.checkAck range token snapshot.id selected.size extent <;>
      simp [Response.push, h, bind, Except.bind, over] at pushed
  refine ⟨table, _, now, next, rows, created, rfl, copied,
    fun _ _ _ rest => .observed commit rendered rest, batch, rfl, ?_, ?_⟩
  · intro tail last rest
    rw [Array.size_append] at rest
    exact .cons received decoded batch rest
  · simp only [Array.toList_append, ← Array.length_toList (xs := selected)]
    exact ⟨.read token extent selected.toList rows.toList (by simpa using positive)
      (by simpa using bound), rfl⟩

open Delivery (gather)
open Hydra.Scheduler.Grpc.Upload.Client (field_size)
open Hydra.Scheduler.Grpc.Unary (received)

private theorem output_size (range bytes : ByteArray) (nonempty : bytes.isEmpty = false) :
    (UploadOutputPage.encode ⟨range, bytes⟩).size =
      (UploadOutputPage.encode ⟨range, ByteArray.empty⟩).size + Grpc.fieldBytes 2 bytes.size := by
  simp only [UploadOutputPage.encode, nonempty, show ByteArray.empty.isEmpty = true from rfl,
    Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, Id.run]
  split <;> exact field_size _ _ _

private theorem gathered (rows : Array ByteArray) (overhead limit offset : Nat)
    (acc : ByteArray) (fuel : Nat) (positive : 0 < acc.size)
    (fits : overhead + Grpc.fieldBytes 2 acc.size ≤ limit) :
    let data := gather rows overhead limit offset acc fuel
    0 < data.size ∧ overhead + Grpc.fieldBytes 2 data.size ≤ limit := by
  induction fuel generalizing offset acc with
  | zero => exact ⟨positive, fits⟩
  | succ fuel ih =>
    rw [gather]
    split
    · dsimp only
      split
      · exact ⟨positive, fits⟩
      · rename_i ok
        apply ih
        · rw [ByteArray.size_append]; omega
        · rw [ByteArray.size_append]; exact Nat.le_of_not_gt ok
    · exact ⟨positive, fits⟩

/-- At a nonterminal cursor, the exact one-row page decides whether the
server can return a nonempty batch. A successful batch may contain more
rows, but its full generated envelope still fits the listener's limit. -/
public theorem Server.read_budget (token : String) (header : Header) (rows : Array ByteArray)
    (offset limit : Nat) (inside : offset < rows.size) (row : 0 < rows[offset].size) :
    let range := ack token header offset rows.size
    if (UploadOutputPage.encode ⟨range.encode, rows[offset]⟩).size ≤ limit then
      ∃ bytes, render token limit (header, rows, offset) = .ok (range, ⟨range.encode, bytes⟩) ∧
        0 < bytes.size ∧ (UploadOutputPage.encode ⟨range.encode, bytes⟩).size ≤ limit
    else render token limit (header, rows, offset) =
      .error (.resourceExhausted "one placement selection exceeds the reply envelope") := by
  let range := ack token header offset rows.size
  let overhead := (UploadOutputPage.encode ⟨range.encode, ByteArray.empty⟩).size
  have present : ∀ b : ByteArray, 0 < b.size → b.isEmpty = false := by
    intro b pos
    simp [ByteArray.isEmpty, Nat.ne_of_gt pos]
  dsimp only
  rw [output_size _ _ (present _ row)]
  have fuel : rows.size - offset = (rows.size - (offset + 1)) + 1 := by omega
  unfold render Delivery.pack
  dsimp only
  rw [fuel, gather, dite_eq_left inside]
  simp only [ByteArray.size_empty, Nat.zero_add]
  split
  · rename_i fits
    rw [ite_eq_right (Nat.not_lt_of_le fits)]
    obtain ⟨positive, bounded⟩ := gathered rows overhead limit (offset + 1)
      (ByteArray.empty ++ rows[offset]) (rows.size - (offset + 1)) (by simpa using row) (by simpa using fits)
    rw [present _ positive]
    simp only [Bool.and_false, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, positive, ?_⟩
    rw [output_size _ _ (present _ positive)]
    exact bounded
  · rename_i over
    rw [ite_eq_left (Nat.lt_of_not_ge over)]
    simp [inside, ByteArray.isEmpty]
    rfl

/-- At the exact end there is no next row. Rendering succeeds with just
the range, leaving its encoded size check to the outer handler. -/
public theorem Server.render_end (token : String) (header : Header) (rows : Array ByteArray) (limit : Nat) :
    let range := ack token header rows.size rows.size
    render token limit (header, rows, rows.size) = .ok (range, ⟨range.encode, ByteArray.empty⟩) := by
  simp [render, Delivery.pack, gather]
  rfl

/-- Applying the smaller budget before packing still makes progress
whenever the first complete row fits. A smaller limit refuses the Read. -/
public theorem Server.hinted_progress (token : String) (header : Header) (rows : Array ByteArray)
    (offset serverLimit callerLimit : Nat) (inside : offset < rows.size) (row : 0 < rows[offset].size) :
    let range := ack token header offset rows.size
    let limit := readLimit serverLimit (some callerLimit)
    if (UploadOutputPage.encode ⟨range.encode, rows[offset]⟩).size ≤ limit then
      ∃ page, renderRead token limit (header, rows, offset) = .ok (range, page) ∧
        0 < page.selected.size ∧ page.encode.size ≤ limit
    else renderRead token limit (header, rows, offset) =
      .error (.resourceExhausted "one placement selection exceeds the reply envelope") := by
  have budget := read_budget token header rows offset (readLimit serverLimit (some callerLimit)) inside row
  dsimp only at budget ⊢
  split <;> rename_i bound
  · rw [ite_eq_left bound] at budget
    obtain ⟨bytes, packed, positive, fits⟩ := budget
    refine ⟨_, ?_, positive, fits⟩
    simp only [renderRead, packed, bind, Except.bind, ite_eq_right (Nat.not_lt.mpr fits)]
    rfl
  · rw [ite_eq_right bound] at budget
    simp only [renderRead, budget, bind, Except.bind]

/-- At the end cursor the range alone determines whether the response fits. -/
public theorem Server.hinted_end (token : String) (header : Header) (rows : Array ByteArray)
    (serverLimit callerLimit : Nat) :
    let range := ack token header rows.size rows.size
    let page := UploadOutputPage.mk range.encode ByteArray.empty
    let limit := readLimit serverLimit (some callerLimit)
    renderRead token limit (header, rows, rows.size) =
      if page.encode.size > limit then
        .error (.resourceExhausted "scheduler upload reply is too large")
      else .ok (range, page) := by
  simp only [renderRead, render_end, bind, Except.bind]
  split <;> rfl

/-- At a live cursor, a rendered page already fits any client whose reply
limit covers the server budget. This requires no receipt or network trace. -/
public theorem Server.render_fits {offset limit clientLimit : Nat} {token : String}
    {header : Header} {plan : Snapshot.Plan} {range : UploadAck} {page : UploadOutputPage}
    (compatible : limit ≤ clientLimit)
    (inside : offset < (Delivery.encodeRows plan).size)
    (rendered : render token limit (header, Delivery.encodeRows plan, offset) = .ok (range, page)) :
    range = ack token header offset (Delivery.encodeRows plan).size ∧
      page.range = range.encode ∧ 0 < page.selected.size ∧ page.encode.size ≤ clientLimit := by
  have positive : 0 < (Delivery.encodeRows plan)[offset].size := by
    simp only [Delivery.encodeRows, Array.getElem_map, Proto.Wire.encodeBytes,
      Bytes.Pool.pushBytes, ByteArray.size_append]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) ((varint_grows _ _).trans_le (Nat.le_add_right _ _))
  have bound := Server.read_budget token header _ offset limit inside positive
  dsimp only at bound
  split at bound
  case isFalse => rw [bound] at rendered; cases rendered
  obtain ⟨bytes, ok, progress, fits⟩ := bound
  cases rendered.symm.trans ok
  exact ⟨rfl, rfl, progress, fits.trans compatible⟩

/-- When the native caller receives the bytes computed by rendering
this plan at this cursor, the entire batch fits both peers. Equal bytes
alone do not establish the plan's origin or the handler invocation. -/
public theorem Client.read_limits {host : String} {address : Std.Net.SocketAddressV4}
    {deadline offset limit : Nat} {limits : Envelope.Limits} {token : String}
    {header : Header} {plan : Snapshot.Plan} {range : UploadAck} {page : UploadOutputPage}
    {before after : World}
    (inside : offset < (Delivery.encodeRows plan).size)
    (rendered : Server.render token limit (header, Delivery.encodeRows plan, offset) = .ok (range, page))
    (got : unaryPayloadBefore host address deadline limits service "Read"
      (UploadPosition.encode ⟨token, toString offset⟩) before = .ok (.ok page.encode) after) :
    range = Server.ack token header offset (Delivery.encodeRows plan).size ∧
      page.range = range.encode ∧ 0 < page.selected.size ∧
      page.encode.size ≤ min limit limits.replyBytes := by
  obtain ⟨sameRange, encoded, progress, fits⟩ := Server.render_fits (le_refl _) inside rendered
  dsimp only [unaryPayloadBefore] at got
  split at got
  · cases (Hydra.WP.EIO.pure_ok got).1
  obtain ⟨reply, _, _, _, small, same⟩ := received got
  rw [same] at small
  exact ⟨sameRange, encoded, progress, le_min fits small⟩

end Hydra.Scheduler.Grpc.Upload
