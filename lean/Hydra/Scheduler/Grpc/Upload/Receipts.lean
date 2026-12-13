import Hydra.Scheduler.Grpc.Routes
import Hydra.Scheduler.Grpc.Upload.Input
import Hydra.Scheduler.Grpc.Upload.ReceiptSize

/-! Begin admits only allocations whose acknowledgment fits the listener.
A cut after allocation can still hide the handle from the caller. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol.Placement.Upload (Header)
open hydra_scheduler_v1 (UploadAck UploadHeader)
open Envelope (Limits)
open Read (World)
open Lifetime (Entries)
open Hydra.Transport.Grpc (oneRequest oneRequest_singleton)
open private State begin append registerMethod text nested State.mk in register
open private edit in append
open private handleMethod in registerMethod
open private Std.Mutex.ref in Std.Mutex.atomically
open private findHandler in _root_.Grpc.Server.handlerFor
open private method_ok from Hydra.Scheduler.Grpc.Routes

variable {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
  {planner : Server.Planner} {u v a b : World} {input payload : ByteArray}
  {messages : Array ByteArray} {status : _root_.Grpc.Status}

private theorem route
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v) :
    ∃ table : Std.Mutex Entries,
      (liftM (m := BaseIO) (Std.Mutex.new (∅ : Entries)) : IO (Std.Mutex Entries)) u = .ok table v ∧
      findHandler server "/hydra.scheduler.v1.SnapshotUpload/Begin" =
        some (.clientStream (oneRequest (handleMethod limits #[nested, text] UploadHeader.decode
          (begin (State.mk policy table planner) limits) UploadAck.encode))) := by
  unfold register at registered
  dsimp only at registered
  split at registered
  · obtain ⟨table, _, created, rest⟩ := EST.bind_ok.mp registered
    cases rest
    exact ⟨table, created, rfl⟩
  · obtain ⟨_, _, thrown, _⟩ := EST.bind_ok.mp registered
    cases thrown

/-- Once the draw completes, a final cursor receipt too
large for the reply budget returns at the draw's output world. -/
theorem Server.begin_refused {wire : UploadHeader} {header : Header} {token : String}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (checkFields input #[nested, text] *> UploadHeader.decode input) = .ok wire)
    (checked : openHeader wire = .ok header)
    (drawn : draw a = .ok token b)
    (large : limits.replyBytes < (ack token header header.requestCount header.requestCount).encode.size) :
    Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Begin" #[input] ByteArray.empty
      (.resourceExhausted "scheduler upload reply is too large") a b := by
  obtain ⟨_, _, path⟩ := route registered
  refine ⟨_, path, ?_⟩
  rw [oneRequest_singleton]
  unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  refine EST.bind_ok.mpr ⟨.error (.resourceExhausted "scheduler upload reply is too large"), b, ?_, rfl⟩
  unfold begin
  rw [checked]
  exact EST.bind_ok.mpr ⟨_, _, drawn, by simp only [ite_eq_left large]; rfl⟩

/-- A single serialized edit at the table allocated by registration.
This records the reference read, transition and reference write in IO order. -/
def Edit.Applied (table : Std.Mutex Entries) (policy : Policy) (op : Edit α)
    (value : α) (a b : World) (now : Nat) (next : Entries) : Prop :=
  let ref := Std.Mutex.ref table
  let time := IO.monoMsNow (table.mutex.lock a).state
  let previous := (ref.get : BaseIO _) time.state
  time.val = now ∧ op.commit policy now previous.val = (.ok value, next) ∧
    (table.mutex.unlock ((ref.set next : BaseIO Unit) previous.state).state).state = b

private theorem applied {table : Std.Mutex Entries} {op : Edit α} {value : α}
    (ok : (edit (State.mk policy table planner) op).run a = .ok (.ok value) b) :
    ∃ now next, op.Applied table policy value a b now next := by
  let ref := Std.Mutex.ref table
  let time := IO.monoMsNow (table.mutex.lock a).state
  let previous := (ref.get : BaseIO _) time.state
  let result := op.commit policy time.val previous.val
  change EST.Out.ok result.1
    (table.mutex.unlock ((ref.set result.2 : BaseIO Unit) previous.state).state).state = _ at ok
  obtain ⟨same, final⟩ := EST.Out.ok.inj ok
  exact ⟨time.val, result.2, rfl, congrArg (·, result.2) same, final⟩

/-- An OK Begin at the native path is backed by one draw and one table
allocation. The receipt names that exact entry and fits the reply budget. -/
theorem Server.begin_receipt
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Begin" messages payload status a b)
    (good : status.code = .ok) (native : limits.replyBytes ≤ Envelope.nativeMaxBytes) :
    ∃ table : Std.Mutex Entries, ∃ input wire header token raw middle now next,
      let reply := ack token header 0 header.requestCount
      (liftM (m := BaseIO) (Std.Mutex.new (∅ : Entries)) : IO (Std.Mutex Entries)) u = .ok table v ∧
      messages = #[input] ∧
      (checkFields input #[nested, text] *> UploadHeader.decode input) = .ok wire ∧
      openHeader wire = .ok header ∧ IO.getRandomBytes 32 a = .ok raw middle ∧ Drawn token raw ∧
      (Edit.begin token header input.size).Applied table policy reply middle b now next ∧
      next[token]? = some ⟨header, now, .receiving input.size 0 #[]⟩ ∧
      payload = reply.encode ∧ payload.size ≤ limits.replyBytes ∧
      ∀ i j, i ≤ header.requestCount → j ≤ header.requestCount →
        (ack token header i j).encode.size ≤ limits.replyBytes := by
  obtain ⟨table, created, path⟩ := route registered
  obtain ⟨handle, found, run⟩ := ran
  rw [path] at found
  cases found
  obtain ⟨input, wire, reply, single, decoded, ok, rfl⟩ := method_ok run good
  unfold begin at ok
  cases parsed : openHeader wire with
  | error => rw [parsed] at ok; cases ok
  | ok header =>
    rw [parsed] at ok
    obtain ⟨token, middle, drawn, action⟩ := EST.bind_ok.mp ok
    split at action
    · cases action
    rename_i fits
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
      decoded, parsed, source, attributed, appliedOp, visible, rfl, ?_, ?_⟩
    · exact ack_fits bounded (Nat.le_of_not_gt fits) (Nat.zero_le _) (Nat.le_refl _)
    · exact fun _ _ => ack_fits bounded (Nat.le_of_not_gt fits)

/-- An error returned by the Begin endpoint ends the caller immediately,
without identifying whether the server allocated an entry. -/
theorem Client.begin_failed {snapshot : Snapshot} {err : PlanError}
    {endpoint : Endpoint} {deadline : Nat}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (failed : endpoint deadline "Begin" (header snapshot).encode a = .ok (.error err) b) :
    run endpoint deadline snapshot limits a = .ok (.error err) b := by
  unfold run
  rw [valid]
  have unavailable : ack (endpoint deadline) "Begin" (header snapshot).encode a =
      .ok (.error err) b := EST.bind_ok.mpr ⟨_, _, failed, rfl⟩
  exact EST.bind_ok.mpr ⟨_, _, unavailable, rfl⟩

end Hydra.Scheduler.Grpc.Upload
