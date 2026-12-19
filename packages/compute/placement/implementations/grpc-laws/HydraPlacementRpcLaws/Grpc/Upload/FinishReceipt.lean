module

public import HydraPlacementRpcLaws.Grpc.Routes
public import HydraPlacementRpcLaws.Grpc.Upload.Finish
public import HydraPlacementRpcLaws.Grpc.Upload.Receipts
import all HydraPlacementRpc.Grpc.Upload
import all HydraPlacementRpc.Grpc.Upload.Transaction
import all HydraPlacementRpcLaws.Grpc.Routes
import all HydraPlacementRpcLaws.Grpc.Upload.Receipts
import all Grpc.Server
import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex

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
open Hydra.Scheduler.Grpc.Routes (method_ok finish_ok)

namespace Server

variable {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
  {planner : Planner} {u v a b : World} {payload : ByteArray}
  {messages : Array ByteArray} {status : _root_.Grpc.Status}
  {table : Registration} {wire : UploadPosition} {header : Header}
  {rows : Array ByteArray}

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

private theorem eio_pure_refl {ε α : Type} (a : α) (s : Hydra.WP.World) :
    (Pure.pure a : EIO ε α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals assumption

private theorem eio_throw_ne_ok {ε α : Type} {e : ε} {a : α} {s t : Hydra.WP.World}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen

end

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
public inductive FinishReceipt (table : Registration) (policy : Policy) (planner : Planner)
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
public theorem finish_receipt
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish" messages payload status a b)
    (good : status.code = .ok) :
    ∃ table : Registration, ∃ input wire header rows,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (checkFields input #[text, text] *> UploadPosition.decode input) = .ok wire ∧
      FinishReceipt table policy planner wire header rows a b ∧
      payload = (ack wire.upload_id header 0 rows.size).encode := by
  unfold register at registered
  dsimp only at registered
  split at registered
  · obtain ⟨table, _, created, rest⟩ := io_bind_ok.mp registered
    obtain ⟨hr, rfl⟩ := eio_pure_ok rest
    cases hr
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
  · obtain ⟨_, _, thrown, _⟩ := io_bind_ok.mp registered
    exact (eio_throw_ne_ok thrown).elim


/-- Entries actually read by an edit after locking and reading the clock. -/
public noncomputable def beforeEdit (table : Registration) (a : World) : Entries :=
  let time := IO.monoMsNow (table.mutex.lock a).state
  ((Hydra.WP.Mutex.ref table.toMutex).get : BaseIO _) time.state |>.val

/-- The table after the idle sweep, before the requested change. -/
public noncomputable def afterSweep (table : Registration) (policy : Policy) (a : World) : Entries :=
  Lifetime.sweep (beforeEdit table a) (IO.monoMsNow (table.mutex.lock a).state).val policy.idleMs

/-- The world after committing only the sweep and unlocking. -/
public noncomputable def afterRefusal (table : Registration) (policy : Policy) (a : World) : World :=
  let ref := Hydra.WP.Mutex.ref table.toMutex
  let time := IO.monoMsNow (table.mutex.lock a).state
  let previous := (ref.get : BaseIO _) time.state
  (table.mutex.unlock ((ref.set (afterSweep table policy a) : BaseIO Unit) previous.state).state).state

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem refused {op : Edit α} {cause : _root_.Grpc.Status}
    (denied : ∀ now, op.run policy now (afterSweep table policy a) = .error cause) :
    (edit (State.mk policy table planner) op).run a =
      .ok (.error cause) (afterRefusal table policy a) := by
  unfold edit ExceptT.run
  dsimp only [ExceptT.mk]
  apply Hydra.WP.Triple.ok_of
  vcgen
  all_goals
    simp only [Edit.commit, beforeEdit, afterSweep, afterRefusal] at *
    have hfail : op.run policy (IO.monoMsNow (table.mutex.lock a).state).val
        (Lifetime.sweep (((Hydra.WP.Mutex.ref table.toMutex).get : BaseIO _)
          (IO.monoMsNow (table.mutex.lock a).state).state).val
          (IO.monoMsNow (table.mutex.lock a).state).val policy.idleMs) = .error cause :=
      denied _
    simp_all

end

open _root_.Grpc.Server (findHandler)
open hydra_scheduler_v1 (UploadOutputPage)

private theorem position_routes
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new :
      IO Registration) u = .ok table v) :
    let state := State.mk policy table planner
    findHandler server "/hydra.scheduler.v1.SnapshotUpload/Finish" =
      some (.clientStream (oneRequest (handleMethod limits #[text, text] UploadPosition.decode
        (fun request _ => finish state request) UploadAck.encode))) ∧
    findHandler server "/hydra.scheduler.v1.SnapshotUpload/Read" =
      some (.clientStream (oneRequest (handleMethod limits #[text, text, text] Server.decodeRead
        (fun request _ => read state limits request) UploadOutputPage.encode))) := by
  unfold register at registered
  dsimp only at registered
  split at registered
  · obtain ⟨_, _, created, rest⟩ := io_bind_ok.mp registered
    rw [allocated] at created
    cases created
    obtain ⟨hr, _⟩ := eio_pure_ok rest
    cases hr
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, thrown, _⟩ := io_bind_ok.mp registered
    exact (eio_throw_ne_ok thrown).elim

/-- A valid Finish at the advertised extent cannot substitute for a
missing suffix. The handler returns at the first unlock, with only the
sweep committed, before any planner or publication step. -/
public theorem finish_incomplete {input : ByteArray} {stamp bytes next : Nat} {pages : Array Page}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new :
      IO Registration) u = .ok table v)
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
    exact io_bind_ok.mpr ⟨_, _, closed, eio_pure_refl _ _⟩
  refine ⟨_, (position_routes registered allocated).1, ?_⟩
  rw [Hydra.Transport.Grpc.oneRequest_singleton]
  unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  exact io_bind_ok.mpr ⟨_, _, rejected, eio_pure_refl _ _⟩

/-- Even a complete cursor in the receiving phase supplies no rows.
A Read needs an outcome published by Finish. -/
public theorem read_receiving {hint : Option Nat} {input : ByteArray} {stamp bytes next offset : Nat} {pages : Array Page}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new :
      IO Registration) u = .ok table v)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (checkFields input #[text, text, text] *> decodeRead input) = .ok (wire, hint))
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
  have rejected : (read state limits (wire, hint)).run a = .ok (.error cause) (afterRefusal table policy a) := by
    change ((edit state (.read wire)).run >>= ExceptT.bindCont _) a = _
    exact io_bind_ok.mpr ⟨_, _, lookupFailed, eio_pure_refl _ _⟩
  refine ⟨_, (position_routes registered allocated).2, ?_⟩
  rw [Hydra.Transport.Grpc.oneRequest_singleton]
  unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  exact io_bind_ok.mpr ⟨_, _, rejected, eio_pure_refl _ _⟩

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
public theorem FinishReceipt.replay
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
public theorem replay_count {input : ByteArray} {extent : Nat}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new :
      IO Registration) u = .ok table v)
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
