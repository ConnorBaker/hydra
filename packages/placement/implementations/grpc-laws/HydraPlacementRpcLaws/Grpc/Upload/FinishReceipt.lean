import HydraPlacementRpcLaws.Grpc.Routes
import HydraPlacementRpcLaws.Grpc.Upload.Finish
import HydraPlacementRpcLaws.Grpc.Upload.Receipts

/-! Match the registered Finish route to its close and, on a fresh
computation, its publication. The two edits need separate mutex visits. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol.Placement.Upload (Header Page)
open hydra_scheduler_v1 (UploadAck UploadPosition)
open Envelope (Limits)
open Read (World)
open Lifetime (Entries Outcome)
open Relation (ReflTransGen)
open Hydra.Transport.Grpc (oneRequest)
open private State finish registerMethod text State.mk in register
open private close edit in finish
open private handleMethod in registerMethod
open private method_ok finish_ok from HydraPlacementRpcLaws.Grpc.Routes
open private applied from HydraPlacementRpcLaws.Grpc.Upload.Receipts

namespace Server

variable {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
  {planner : Planner} {u v a b : World} {payload : ByteArray}
  {messages : Array ByteArray} {status : _root_.Grpc.Status}
  {table : Std.Mutex Entries} {wire : UploadPosition} {header : Header}
  {rows : Array ByteArray}

private theorem publish_value {token : String} {stored : Outcome} {now : Nat}
    {before next : Entries}
    (ran : (Edit.publish token (.ok rows)).run policy now before = .ok (stored, next)) :
    stored = .ok rows := by
  cases found : entry before token with
  | error => simp [Edit.run, found, bind, Except.bind] at ran
  | ok e =>
    cases done : Lifetime.complete now e (.ok rows) <;>
      simp [Edit.run, found, done, bind, Except.bind] at ran
    cases ran
    rfl

/-- The two possible sources of a successful native Finish response.
Only the computing branch invokes the solver and publishes its result. -/
inductive FinishReceipt (table : Std.Mutex Entries) (policy : Policy) (planner : Planner)
    (wire : UploadPosition) (header : Header) (rows : Array ByteArray) (a b : World) : Prop
  /-- A single close returned the previously retained success. -/
  | retained {now next}
      (close : (Edit.close wire).Applied table policy (header, .retained (.ok rows)) a b now next)
  /-- A fresh close authorized a solve between two mutex visits. -/
  | computed {pages mid solved now held completed published}
      (close : (Edit.close wire).Applied table policy (header, .compute pages) a mid now held)
      (ran : solve planner policy.retainedBytes header pages mid = .ok (.ok rows) solved)
      (publish : (Edit.publish wire.upload_id (.ok rows)).Applied table policy (.ok rows)
        solved b completed published)

/-- Extract the actual registered table, request and encoded row count. -/
theorem finish_receipt
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish" messages payload status a b)
    (good : status.code = .ok) :
    ∃ table : Std.Mutex Entries, ∃ input wire header rows,
      (liftM (m := BaseIO) (Std.Mutex.new (∅ : Entries)) : IO (Std.Mutex Entries)) u = .ok table v ∧
      messages = #[input] ∧
      (checkFields input #[text, text] *> UploadPosition.decode input) = .ok wire ∧
      FinishReceipt table policy planner wire header rows a b ∧
      payload = (ack wire.upload_id header 0 rows.size).encode := by
  unfold register at registered
  dsimp only at registered
  split at registered
  · obtain ⟨table, _, created, rest⟩ := EST.bind_ok.mp registered
    cases rest
    obtain ⟨handle, found, run⟩ := ran
    let state : State := State.mk policy table planner
    change some (_root_.Grpc.MethodHandler.clientStream (oneRequest (handleMethod limits
      #[text, text] UploadPosition.decode (fun request _ => finish state request)
      UploadAck.encode))) = _ at found
    cases found
    obtain ⟨input, wire, reply, single, decoded, ok, rfl⟩ := method_ok run good
    obtain ⟨header, rows, rfl, branch⟩ := finish_ok ok
    refine ⟨table, input, wire, header, rows, created, single, decoded, ?_, rfl⟩
    rcases branch with replay | ⟨pages, mid, solved, stored, closed, computed, published⟩
    · obtain ⟨_, _, applied⟩ := applied (op := .close wire) replay
      exact .retained applied
    obtain ⟨_, _, permit⟩ := applied (op := .close wire) closed
    obtain ⟨_, _, written⟩ := applied published
    obtain rfl := publish_value (commit_ok written.2.1)
    exact .computed permit computed written
  · obtain ⟨_, _, thrown, _⟩ := EST.bind_ok.mp registered
    cases thrown

open private Std.Mutex.ref in Std.Mutex.atomically

/-- Entries actually read by an edit after locking and reading the clock. -/
def beforeEdit (table : Std.Mutex Entries) (a : World) : Entries :=
  let time := IO.monoMsNow (table.mutex.lock a).state
  ((Std.Mutex.ref table).get : BaseIO _) time.state |>.val

/-- The table after the idle sweep, before the requested change. -/
def afterSweep (table : Std.Mutex Entries) (policy : Policy) (a : World) : Entries :=
  Lifetime.sweep (beforeEdit table a) (IO.monoMsNow (table.mutex.lock a).state).val policy.idleMs

/-- The world after committing only the sweep and unlocking. -/
def afterRefusal (table : Std.Mutex Entries) (policy : Policy) (a : World) : World :=
  let ref := Std.Mutex.ref table
  let time := IO.monoMsNow (table.mutex.lock a).state
  let previous := (ref.get : BaseIO _) time.state
  (table.mutex.unlock ((ref.set (afterSweep table policy a) : BaseIO Unit) previous.state).state).state

private theorem refused {op : Edit α} {cause : _root_.Grpc.Status}
    (denied : ∀ now, op.run policy now (afterSweep table policy a) = .error cause) :
    (edit (State.mk policy table planner) op).run a =
      .ok (.error cause) (afterRefusal table policy a) := by
  let ref := Std.Mutex.ref table
  let time := IO.monoMsNow (table.mutex.lock a).state
  let previous := (ref.get : BaseIO _) time.state
  let result := op.commit policy time.val previous.val
  have failed : result = (.error cause, afterSweep table policy a) := by
    change op.commit policy time.val (beforeEdit table a) = _
    unfold Edit.commit
    dsimp only
    rw [show op.run policy time.val (Lifetime.sweep (beforeEdit table a) time.val policy.idleMs) =
      .error cause from denied _]
    rfl
  change EST.Out.ok result.1
    (table.mutex.unlock ((ref.set result.2 : BaseIO Unit) previous.state).state).state = _
  rw [failed]
  rfl

open private read in register
open private findHandler in _root_.Grpc.Server.handlerFor
open hydra_scheduler_v1 (UploadOutputPage)

private theorem position_routes
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) (Std.Mutex.new (∅ : Entries)) :
      IO (Std.Mutex Entries)) u = .ok table v) :
    let state := State.mk policy table planner
    findHandler server "/hydra.scheduler.v1.SnapshotUpload/Finish" =
      some (.clientStream (oneRequest (handleMethod limits #[text, text] UploadPosition.decode
        (fun request _ => finish state request) UploadAck.encode))) ∧
    findHandler server "/hydra.scheduler.v1.SnapshotUpload/Read" =
      some (.clientStream (oneRequest (handleMethod limits #[text, text] UploadPosition.decode
        (fun request _ => read state limits request) UploadOutputPage.encode))) := by
  unfold register at registered
  dsimp only at registered
  split at registered
  · obtain ⟨_, _, created, rest⟩ := EST.bind_ok.mp registered
    rw [allocated] at created
    cases created
    cases rest
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, thrown, _⟩ := EST.bind_ok.mp registered
    cases thrown

/-- A valid Finish at the advertised extent cannot substitute for a
missing suffix. The handler returns at the first unlock, with only the
sweep committed, before any planner or publication step. -/
theorem finish_incomplete {input : ByteArray} {stamp bytes next : Nat} {pages : Array Page}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) (Std.Mutex.new (∅ : Entries)) :
      IO (Std.Mutex Entries)) u = .ok table v)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (checkFields input #[text, text] *> UploadPosition.decode input) = .ok wire)
    (extent : position wire.position = .ok header.requestCount)
    (live : (afterSweep table policy a)[wire.upload_id]? =
      some ⟨header, stamp, .receiving bytes next pages⟩)
    (missing : next < header.requestCount) :
    Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish" #[input] ByteArray.empty
      (failedPrecondition "placement upload closed before its exact extent") a
      (afterRefusal table policy a) := by
  let cause := failedPrecondition "placement upload closed before its exact extent"
  let state := State.mk policy table planner
  have closed : (close state wire).run a = .ok (.error cause) (afterRefusal table policy a) := by
    apply refused (op := .close wire)
    intro now
    simp [Edit.run, entry, live, extent, Lifetime.finish, missing.ne, bind, Except.bind, pure, Except.pure]
    rfl
  have rejected : (finish state wire).run a = .ok (.error cause) (afterRefusal table policy a) := by
    unfold finish
    change ((close state wire).run >>= ExceptT.bindCont _) a = _
    exact EST.bind_ok.mpr ⟨_, _, closed, rfl⟩
  refine ⟨_, (position_routes registered allocated).1, ?_⟩
  rw [Hydra.Transport.Grpc.oneRequest_singleton]
  unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  exact EST.bind_ok.mpr ⟨_, _, rejected, rfl⟩

/-- Even a complete cursor in the receiving phase supplies no rows.
A Read needs an outcome published by Finish. -/
theorem read_receiving {input : ByteArray} {stamp bytes next offset : Nat} {pages : Array Page}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) (Std.Mutex.new (∅ : Entries)) :
      IO (Std.Mutex Entries)) u = .ok table v)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (checkFields input #[text, text] *> UploadPosition.decode input) = .ok wire)
    (parsed : position wire.position = .ok offset)
    (live : (afterSweep table policy a)[wire.upload_id]? =
      some ⟨header, stamp, .receiving bytes next pages⟩) :
    Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Read" #[input] ByteArray.empty
      (failedPrecondition "placement upload has no sealed plan") a (afterRefusal table policy a) := by
  let cause := failedPrecondition "placement upload has no sealed plan"
  let state := State.mk policy table planner
  have lookupFailed : (edit state (.read wire)).run a =
      .ok (.error cause) (afterRefusal table policy a) := by
    apply refused (op := .read wire)
    intro now
    simp [Edit.run, lookup, entry, live, parsed, bind, Except.bind, pure, Except.pure]
    rfl
  have rejected : (read state limits wire).run a = .ok (.error cause) (afterRefusal table policy a) := by
    change ((edit state (.read wire)).run >>= ExceptT.bindCont _) a = _
    exact EST.bind_ok.mpr ⟨_, _, lookupFailed, rfl⟩
  refine ⟨_, (position_routes registered allocated).2, ?_⟩
  rw [Hydra.Transport.Grpc.oneRequest_singleton]
  unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  exact EST.bind_ok.mpr ⟨_, _, rejected, rfl⟩

variable {initial : Entries} {original : Outcome} {completed : Nat} {h : Header}

private theorem cannot_compute {pages : Array Page} {now : Nat} {held : Entries}
    (prior : initial[wire.upload_id]? = some ⟨h, completed, .finished original⟩)
    (edits : ReflTransGen (Edit.Change policy wire.upload_id) initial (beforeEdit table a))
    (permit : (Edit.close wire).run policy now
      (Lifetime.sweep (beforeEdit table a) now policy.idleMs) =
        .ok ((header, .compute pages), held)) : False := by
  have steps := (Edit.history_steps edits).trans
    (Lifetime.sweep_steps (beforeEdit table a) wire.upload_id now policy.idleMs)
  rw [prior] at steps
  generalize Lifetime.sweep (beforeEdit table a) now policy.idleMs = next at steps permit
  cases found : next[wire.upload_id]? with
  | none => simp [Edit.run, entry, found, bind, Except.bind] at permit
  | some e =>
    rw [found] at steps
    obtain ⟨_, phase⟩ := Lifetime.finished_stable steps
    have get : entry next wire.upload_id = .ok e := by simp [entry, found]; rfl
    cases pos : position wire.position with
    | error => simp [Edit.run, get, pos, bind, Except.bind] at permit
    | ok n =>
      by_cases valid : n = e.header.requestCount <;>
        simp [Edit.run, get, pos, Lifetime.finish, valid, phase, bind, Except.bind] at permit
      cases permit

/-- In a serialized generation, a prior finished entry forces the retained
branch. In particular, a failed outcome cannot turn into a successful retry. -/
theorem FinishReceipt.replay
    (receipt : FinishReceipt table policy planner wire header rows a b)
    (prior : initial[wire.upload_id]? = some ⟨h, completed, .finished original⟩)
    (edits : ReflTransGen (Edit.Change policy wire.upload_id) initial (beforeEdit table a)) :
    header = h ∧ original = .ok rows ∧
      ∃ now next, (Edit.close wire).Applied table policy (h, .retained original) a b now next := by
  cases receipt with
  | retained closed =>
    obtain ⟨rfl, rfl⟩ := retained_exact prior edits (commit_ok closed.2.1)
    exact ⟨rfl, rfl, _, _, closed⟩
  | computed closed _ _ => exact (cannot_compute prior edits (commit_ok closed.2.1)).elim

/-- Pair a decoded Finish count with a native invocation on the same
registered table. A successful retry of a stored answer reports its exact
row count. In particular, an unrelated zero cannot stand in for it. -/
theorem replay_count {input : ByteArray} {extent : Nat}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) (Std.Mutex.new (∅ : Entries)) :
      IO (Std.Mutex Entries)) u = .ok table v)
    (ran : Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish" #[input] payload status a b)
    (good : status.code = .ok)
    (request : (checkFields input #[text, text] *> UploadPosition.decode input) = .ok wire)
    (prior : initial[wire.upload_id]? = some ⟨header, completed, .finished (.ok rows)⟩)
    (edits : ReflTransGen (Edit.Change policy wire.upload_id) initial (beforeEdit table a))
    (roundtrip : let response := ack wire.upload_id header 0 rows.size
      Client.decodeAck response.encode = .ok response)
    (received : Client.decodeAck payload = .ok (ack wire.upload_id header 0 extent)) :
    extent = rows.size ∧ (extent = 0 ↔ rows = #[]) := by
  obtain ⟨_, message, _, _, _, created, sent, decoded, receipt, emitted⟩ :=
    finish_receipt registered ran good
  rw [allocated] at created
  cases created
  have same : input = message := by simpa using sent
  subst message
  rw [request] at decoded
  cases decoded
  obtain ⟨rfl, same, _⟩ := receipt.replay prior edits
  cases same
  dsimp only at roundtrip
  rw [emitted, roundtrip] at received
  have count : extent = rows.size := Nat.repr_injective
    (congrArg UploadAck.total (Except.ok.inj received)).symm
  exact ⟨count, by simp [count]⟩

end Server
end Hydra.Scheduler.Grpc.Upload
