import HydraPlacementRpcLaws.Grpc.Upload.Edits
import HydraPlacementRpcLaws.Grpc.Upload.Reconnect

/-! Relate a cleanup attempt to a registered Release after the producing
Finish. Losing the response and losing the request have different effects. -/

namespace Hydra.Scheduler.Grpc.Upload

open hydra_scheduler_v1 (UploadId UploadAck)
open Read (World)
open Lifetime (Entries)
open Relation (ReflTransGen)
open private text in register

namespace Server

variable {host : Listener} {token : String} {snapshot : Snapshot}
  {link : Link} {sent received first last a b : World} {payload : ByteArray}
  {rows : Array ByteArray}

/-- The registered Release erased the same rows that Finish published.
The table immediately before erasure includes the mandatory idle sweep. -/
def Removed (host : Listener) (token : String) (snapshot : Snapshot)
    (rows : Array ByteArray) (a b : World) (next : Entries) : Prop :=
  ∃ now stamp,
    (Lifetime.sweep (beforeEdit host.table a) now host.policy.idleMs)[token]? =
      some ⟨common snapshot, stamp, .finished (.ok rows)⟩ ∧
    (Edit.release token).Applied host.table host.policy (ack token (common snapshot) 0 0)
      a b now next ∧ next[token]? = none

/-- Until reallocation, retries preserve absence but cannot repeat the
success status. A new Read cannot copy even the first row. Both operations
still perform the idle sweep on other keys. -/
theorem Removed.stale {next final : Entries} {events : List Observation}
    (removed : Removed host token snapshot rows a b next)
    (later : History host.policy token next events final) (time offset : Nat) :
    let swept := Lifetime.sweep final time host.policy.idleMs
    let missing : _root_.Grpc.Status := ⟨.notFound, "unknown or expired placement upload", none⟩
    events = [] ∧
    (Edit.release token).commit host.policy time final = (.error missing, swept) ∧
    (Edit.read ⟨token, toString offset⟩).commit host.policy time final = (.error missing, swept) := by
  obtain ⟨_, _, _, _, gone⟩ := removed
  obtain ⟨absent, rfl⟩ := later.absent gone
  have miss : (Lifetime.sweep final time host.policy.idleMs)[token]? = none := by
    simp [Lifetime.lookup_sweep, absent]
  simp [Edit.commit, Edit.run, lookup, entry, miss, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Follow a successful registered Release back to the exact publication
of the associated producer. The order premise excludes reallocation
between that publication and this handler's mutex visit. -/
theorem Computed.removed {reply : ByteArray} {status : _root_.Grpc.Status}
    (computed : Computed host link token snapshot sent received payload first last rows)
    (ran : Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Release"
      #[(UploadId.mk token).encode] reply status a b)
    (good : status.code = .ok)
    (codec : (checkFields (UploadId.mk token).encode #[text] *>
      UploadId.decode (UploadId.mk token).encode) = .ok ⟨token⟩)
    (order : ∀ endAt time table,
      (Edit.publish token (.ok rows)).Applied host.table host.policy (.ok rows) last endAt time table →
      ReflTransGen (Edit.Change host.policy token) table (beforeEdit host.table a)) :
    reply = (ack token (common snapshot) 0 0).encode ∧
    ∃ next, Removed host token snapshot rows a b next := by
  obtain ⟨_, _, registered, allocated⟩ := host.installed
  obtain ⟨_, input, _, acked, now, next, created, single, parsed, applied, encoded, gone⟩ :=
    release_receipt registered ran good
  rw [allocated] at created
  cases created
  have same : (UploadId.mk token).encode = input := by simpa using single
  subst input
  rw [codec] at parsed
  cases parsed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, published, stored, _⟩ := computed
  have steps := (Edit.history_steps (order _ _ _ published)).trans
    (Lifetime.sweep_steps (beforeEdit host.table a) token now host.policy.idleMs)
  rw [stored] at steps
  have commit : (Edit.release token).commit host.policy now (beforeEdit host.table a) =
      (.ok acked, next) := applied.2.1
  have ok := commit_ok commit
  generalize sweepEq : Lifetime.sweep (beforeEdit host.table a) now host.policy.idleMs = table at steps ok
  cases found : table[token]? with
  | none => simp [Edit.run, entry, found, bind, Except.bind] at ok
  | some e =>
    rw [found] at steps
    obtain ⟨header, outcome⟩ := Lifetime.finished_stable steps
    rcases e with ⟨h, stamp, phase⟩
    dsimp only at header outcome
    subst h phase
    simp [Edit.run, entry, found, Lifetime.release, bind, Except.bind, pure, Except.pure] at ok
    obtain ⟨rfl, _⟩ := ok
    exact ⟨encoded, next, now, stamp, sweepEq ▸ found, applied, gone⟩

open hydra_scheduler_v1 (UploadPosition)
open Hydra.Transport.Grpc (oneRequest)
open private State State.mk finish read release registerMethod in register
open private close edit in finish
open private handleMethod in registerMethod
open private refused position_routes from HydraPlacementRpcLaws.Grpc.Upload.FinishReceipt

variable {next : Entries} {events : List Observation} {attempt : World} {input : ByteArray}

private theorem Removed.absent_after_sweep (removed : Removed host token snapshot rows a b next)
    (later : History host.policy token next events (beforeEdit host.table attempt)) :
    (afterSweep host.table host.policy attempt)[token]? = none := by
  obtain ⟨_, _, _, _, gone⟩ := removed
  simp [afterSweep, Lifetime.lookup_sweep, (later.absent gone).1]

/-- A Finish on this generation stops at the first unlock. The handler
looks up the handle before parsing the position or calling the planner. -/
theorem Removed.finish_missing {extent : String}
    (removed : Removed host token snapshot rows a b next)
    (later : History host.policy token next events (beforeEdit host.table attempt))
    (fits : input.size ≤ host.limits.requestBytes)
    (decoded : (checkFields input #[text, text] *> UploadPosition.decode input) =
      .ok ⟨token, extent⟩) :
    Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Finish" #[input] ByteArray.empty
      ⟨.notFound, "unknown or expired placement upload", none⟩ attempt
      (afterRefusal host.table host.policy attempt) := by
  obtain ⟨_, _, registered, allocated⟩ := host.installed
  let state := State.mk host.policy host.table host.planner
  let wire : UploadPosition := ⟨token, extent⟩
  let missing : _root_.Grpc.Status := ⟨.notFound, "unknown or expired placement upload", none⟩
  have closed : (close state wire).run attempt =
      .ok (.error missing) (afterRefusal host.table host.policy attempt) := by
    apply refused (op := .close wire)
    intro now
    simp [Edit.run, wire, entry, removed.absent_after_sweep later, bind, Except.bind]
    rfl
  have rejected : (finish state wire).run attempt =
      .ok (.error missing) (afterRefusal host.table host.policy attempt) := by
    unfold finish
    change ((close state wire).run >>= ExceptT.bindCont _) attempt = _
    exact EST.bind_ok.mpr ⟨_, _, closed, rfl⟩
  refine ⟨_, (position_routes registered allocated).1, ?_⟩
  rw [Hydra.Transport.Grpc.oneRequest_singleton]
  unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  exact EST.bind_ok.mpr ⟨_, _, rejected, rfl⟩

/-- A later Read cannot copy a page. A response copied before Release
may still be delivered independently of this refusal. -/
theorem Removed.read_missing {hint : Option Nat} {offset : String}
    (removed : Removed host token snapshot rows a b next)
    (later : History host.policy token next events (beforeEdit host.table attempt))
    (fits : input.size ≤ host.limits.requestBytes)
    (decoded : (checkFields input #[text, text, text] *> decodeRead input) =
      .ok (⟨token, offset⟩, hint)) :
    Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Read" #[input] ByteArray.empty
      ⟨.notFound, "unknown or expired placement upload", none⟩ attempt
      (afterRefusal host.table host.policy attempt) := by
  obtain ⟨_, _, registered, allocated⟩ := host.installed
  let state := State.mk host.policy host.table host.planner
  let wire : UploadPosition := ⟨token, offset⟩
  let missing : _root_.Grpc.Status := ⟨.notFound, "unknown or expired placement upload", none⟩
  have failed : (edit state (.read wire)).run attempt =
      .ok (.error missing) (afterRefusal host.table host.policy attempt) := by
    apply refused (op := .read wire)
    intro now
    simp [Edit.run, lookup, wire, entry, removed.absent_after_sweep later, bind, Except.bind]
    rfl
  have rejected : (read state host.limits (wire, hint)).run attempt =
      .ok (.error missing) (afterRefusal host.table host.policy attempt) := by
    change ((edit state (.read wire)).run >>= ExceptT.bindCont _) attempt = _
    exact EST.bind_ok.mpr ⟨_, _, failed, rfl⟩
  refine ⟨_, (position_routes registered allocated).2, ?_⟩
  rw [Hydra.Transport.Grpc.oneRequest_singleton]
  unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  exact EST.bind_ok.mpr ⟨_, _, rejected, rfl⟩

open private findHandler in _root_.Grpc.Server.handlerFor
open private Std.Mutex.ref in Std.Mutex.atomically

private theorem release_route (host : Listener) :
    let state := State.mk host.policy host.table host.planner
    findHandler host.server "/hydra.scheduler.v1.SnapshotUpload/Release" =
      some (.clientStream (oneRequest (handleMethod host.limits #[text] UploadId.decode
        (fun request _ => release state request) UploadAck.encode))) := by
  obtain ⟨_, _, registered, allocated⟩ := host.installed
  generalize host.server = server at registered ⊢
  unfold register at registered
  dsimp only at registered
  split at registered
  · obtain ⟨_, _, created, rest⟩ := EST.bind_ok.mp registered
    rw [allocated] at created
    cases created
    cases rest
    rfl
  · obtain ⟨_, _, thrown, _⟩ := EST.bind_ok.mp registered
    cases thrown

private theorem release_absent
    (gone : (afterSweep host.table host.policy attempt)[token]? = none)
    (fits : input.size ≤ host.limits.requestBytes)
    (decoded : (checkFields input #[text] *> UploadId.decode input) = .ok ⟨token⟩) :
    Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Release" #[input] ByteArray.empty
      ⟨.notFound, "unknown or expired placement upload", none⟩ attempt
      (afterRefusal host.table host.policy attempt) := by
  let state := State.mk host.policy host.table host.planner
  let missing : _root_.Grpc.Status := ⟨.notFound, "unknown or expired placement upload", none⟩
  have rejected : (release state ⟨token⟩).run attempt =
      .ok (.error missing) (afterRefusal host.table host.policy attempt) := by
    apply refused (op := .release token)
    intro now
    simp [Edit.run, entry, gone, bind, Except.bind]
    rfl
  refine ⟨_, release_route host, ?_⟩
  rw [Hydra.Transport.Grpc.oneRequest_singleton]
  unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  exact EST.bind_ok.mpr ⟨_, _, rejected, rfl⟩

/-- Release cannot replay the earlier acknowledgement. Its only table
effect is the idle sweep, which may remove other handles. -/
theorem Removed.release_missing
    (removed : Removed host token snapshot rows a b next)
    (later : History host.policy token next events (beforeEdit host.table attempt))
    (fits : input.size ≤ host.limits.requestBytes)
    (decoded : (checkFields input #[text] *> UploadId.decode input) = .ok ⟨token⟩) :
    Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Release" #[input] ByteArray.empty
      ⟨.notFound, "unknown or expired placement upload", none⟩ attempt
      (afterRefusal host.table host.policy attempt) := by
  exact release_absent (removed.absent_after_sweep later) fits decoded

/-- A delayed Release does not target a later upload at this registration.
The ordinary idle sweep can still expire it.
Account for the original and all intervening successful Begins by
distinct reservation events, independently of their table edit order. -/
theorem Removed.release_reserved {raw : ByteArray} {start stop : World}
    {cursor issued} {kept draws : List ByteArray}
    (removed : Removed host token snapshot rows a b next)
    (original : issue host.table start = .ok (.ok raw) stop)
    (encoded : token = Hydra.Hex.encode raw)
    (later : Log host.policy token next draws events (beforeEdit host.table attempt))
    (serial : Reservations cursor issued)
    (subset : kept.Sublist issued) (commits : kept.Perm (raw :: draws))
    (fits : input.size ≤ host.limits.requestBytes)
    (decoded : (checkFields input #[text] *> UploadId.decode input) = .ok ⟨token⟩) :
    Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Release" #[input] ByteArray.empty
      ⟨.notFound, "unknown or expired placement upload", none⟩ attempt
      (afterRefusal host.table host.policy attempt) :=
  removed.release_missing
    (later.reserved ⟨encoded, _, _, _, original⟩ serial subset commits) fits decoded

/-- A replacement registration also refuses Release if its own history
from empty has no committed Begin for this token. The original listener's
history imposes no condition on this separate table. -/
theorem release_unallocated
    (history : History host.policy token ∅ events (beforeEdit host.table attempt))
    (fits : input.size ≤ host.limits.requestBytes)
    (decoded : (checkFields input #[text] *> UploadId.decode input) = .ok ⟨token⟩) :
    Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Release" #[input] ByteArray.empty
      ⟨.notFound, "unknown or expired placement upload", none⟩ attempt
      (afterRefusal host.table host.policy attempt) := by
  apply release_absent _ fits decoded
  simp [afterSweep, Lifetime.lookup_sweep, (history.absent (by simp)).1]

/-- Release addresses the current entry at the selected listener, even
when the request was originally made for an earlier allocation. A
receiving or finished entry that survived the sweep is erased. -/
theorem release_current {row : Lifetime.Entry}
    (found : (afterSweep host.table host.policy attempt)[token]? = some row)
    (ready : Lifetime.release row = .ok ())
    (fits : input.size ≤ host.limits.requestBytes)
    (decoded : (checkFields input #[text] *> UploadId.decode input) = .ok ⟨token⟩)
    (room : (ack token row.header 0 0).encode.size ≤ host.limits.replyBytes) :
    let reply := ack token row.header 0 0
    let erased := (afterSweep host.table host.policy attempt).erase token
    ∃ stop now, Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Release" #[input]
      reply.encode .ok attempt stop ∧
      (Edit.release token).Applied host.table host.policy reply attempt stop now erased ∧
      erased[token]? = none := by
  let ref := Std.Mutex.ref host.table.toMutex
  let time := IO.monoMsNow (host.table.mutex.lock attempt).state
  let prior := (ref.get : BaseIO _) time.state
  let erased := (afterSweep host.table host.policy attempt).erase token
  let stop := (host.table.mutex.unlock ((ref.set erased : BaseIO Unit) prior.state).state).state
  let reply := ack token row.header 0 0
  let op := Edit.release token
  have success : op.run host.policy time.val (afterSweep host.table host.policy attempt) =
      .ok (reply, erased) := by
    simp [op, Edit.run, entry, found, ready, pure, Except.pure, bind, Except.bind, reply, erased]
  let result := op.commit host.policy time.val prior.val
  have saved : result = (.ok reply, erased) := by
    unfold result Edit.commit
    dsimp only
    rw [show op.run host.policy time.val (Lifetime.sweep prior.val time.val host.policy.idleMs) =
      .ok (reply, erased) from success]
  let state := State.mk host.policy host.table host.planner
  have answer : (release state ⟨token⟩).run attempt = .ok (.ok reply) stop := by
    change EST.Out.ok result.1
      (host.table.mutex.unlock ((ref.set result.2 : BaseIO Unit) prior.state).state).state = _
    rw [saved]
  refine ⟨stop, time.val, ⟨_, release_route host, ?_⟩, ⟨rfl, saved, rfl⟩, by simp⟩
  rw [Hydra.Transport.Grpc.oneRequest_singleton]
  unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  refine EST.bind_ok.mpr ⟨_, _, answer, ?_⟩
  simp only [reply, ite_eq_right (Nat.not_lt.mpr room)]
  rfl

open private allocated_at from HydraPlacementRpcLaws.Grpc.Upload.Input

/-- A committed Begin reusing the handle and snapshot after removal can
make a delayed Release erase the new receiving entry with the old reply.
This assumes the repeated handle, without asserting a repeated draw. -/
theorem Removed.release_reallocated {opened charge : Nat} {started : UploadAck}
    (removed : Removed host token snapshot rows a b next)
    (fresh : (Edit.begin token (common snapshot) charge).commit host.policy opened next =
      (.ok started, beforeEdit host.table attempt))
    (live : (IO.monoMsNow (host.table.mutex.lock attempt).state).val - opened <
      host.policy.idleMs)
    (fits : input.size ≤ host.limits.requestBytes)
    (decoded : (checkFields input #[text] *> UploadId.decode input) = .ok ⟨token⟩)
    (room : (ack token (common snapshot) 0 0).encode.size ≤ host.limits.replyBytes) :
    let reply := ack token (common snapshot) 0 0
    let swept := afterSweep host.table host.policy attempt
    (∃ now, (Edit.release token).Applied host.table host.policy reply a b now next) ∧
    swept[token]? = some ⟨common snapshot, opened, .receiving charge 0 #[]⟩ ∧
    ∃ stop now, Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Release" #[input]
      reply.encode .ok attempt stop ∧
      (Edit.release token).Applied host.table host.policy reply attempt stop now (swept.erase token) := by
  obtain ⟨now, _, _, original, _⟩ := removed
  have present : (afterSweep host.table host.policy attempt)[token]? =
      some ⟨common snapshot, opened, .receiving charge 0 #[]⟩ := by
    simp [afterSweep, Lifetime.lookup_sweep, allocated_at fresh, Lifetime.retain, live]
  obtain ⟨stop, time, ran, applied, _⟩ := release_current present rfl fits decoded room
  exact ⟨⟨now, original⟩, present, stop, time, ran, applied⟩

end Server

namespace Client

/-- After the exchange, an ordinary cleanup result leaves the plan or
error unchanged. This includes a reported transport cut. A thrown IO
exception does not witness an ordinary cleanup result. -/
theorem run_after_exchange {endpoint : Endpoint} {deadline : Nat} {snapshot : Snapshot}
    {limits : Envelope.Limits} {before middle last after : World} {wire : UploadAck}
    {opened : Opened snapshot} {outcome observed : Except PlanError Snapshot.Plan}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (began : ack (endpoint deadline) "Begin" (header snapshot).encode before = .ok (.ok wire) middle)
    (selected : acceptBegin snapshot wire = .ok opened)
    (exchanged : exchange (endpoint deadline) limits opened middle = .ok outcome last) :
    run endpoint deadline snapshot limits before = .ok observed after ↔
      observed = outcome ∧ Cleanup endpoint deadline opened.wire.upload_id last after := by
  unfold run
  simp only [valid]
  erw [EST.bind_of_ok _ began]
  simp only [selected]
  erw [EST.bind_of_ok _ exchanged]
  constructor
  · intro returned
    obtain ⟨now, start, clock, rest⟩ := EST.bind_ok.mp returned
    obtain ⟨reply, stop, attempted, done⟩ := EST.bind_ok.mp rest
    cases done
    exact ⟨rfl, now, start, reply, clock, attempted⟩
  · rintro ⟨rfl, now, start, reply, clock, attempted⟩
    exact EST.bind_ok.mpr ⟨now, start, clock, EST.bind_ok.mpr ⟨reply, after, attempted, rfl⟩⟩

open Read (Call)
open Envelope (Limits)
open private loop in Read.readPlan
open private receive in unaryPayloadBefore

private def Returns {α : Type} (action : IO α) : Prop :=
  ∀ start, ∃ value stop, action start = .ok value stop

private theorem pure_returns {α : Type} {x : α} : Returns (pure x) :=
  fun start => ⟨x, start, rfl⟩

private theorem base_returns {α : Type} (x : BaseIO α) : Returns (liftM x) :=
  fun start => ⟨(x start).val, (x start).state, rfl⟩

private theorem bind_returns {α β : Type} {x : IO α} {f : α → IO β}
    (first : Returns x) (rest : ∀ value, Returns (f value)) : Returns (x >>= f) := by
  intro start
  obtain ⟨value, mid, ran⟩ := first start
  obtain ⟨result, stop, returned⟩ := rest value mid
  exact ⟨result, stop, EST.bind_ok.mpr ⟨value, mid, ran, returned⟩⟩

private def Checked (call : Call) : Prop := ∀ method bytes, Returns (call method bytes)

private theorem native_checked (host : String) (address : Std.Net.SocketAddressV4)
    (deadline : Nat) (limits : Limits) :
    Checked (unaryPayloadBefore host address deadline limits service) := by
  intro method bytes
  unfold unaryPayloadBefore
  split
  · exact pure_returns
  unfold receive
  apply bind_returns (base_returns _)
  rintro (cause | (cause | response)) <;> dsimp only
  · exact pure_returns
  · exact pure_returns
  split <;> try exact pure_returns
  split <;> try exact pure_returns
  split <;> exact pure_returns

variable {call : Call} {snapshot : Snapshot} {token : String} {limits : Limits}

private theorem ack_returns (checked : Checked call) (method : String) (bytes : ByteArray) :
    Returns (ack call method bytes) :=
  bind_returns (checked _ _) fun _ => pure_returns

private theorem append_returns (checked : Checked call) (start next : Nat) (packed : ByteArray) :
    Returns (appendPage call token snapshot start next packed) :=
  bind_returns (ack_returns checked _ _) fun _ => pure_returns

private theorem send_returns (checked : Checked call) (start next envelope : Nat)
    (packed : ByteArray) (fuel : Nat) :
    Returns (send call limits token snapshot start next envelope packed fuel) := by
  induction fuel generalizing start next envelope packed with
  | zero =>
    rw [send]
    split
    · exact append_returns checked _ _ _
    · exact pure_returns
  | succ fuel ih =>
    rw [send]
    split
    · dsimp only
      split
      · exact ih _ _ _ _
      split
      · apply bind_returns (append_returns checked _ _ _)
        rintro (err | ⟨⟩)
        · exact pure_returns
        dsimp only
        split
        · exact ih _ _ _ _
        · exact pure_returns
      · exact pure_returns
    · exact pure_returns

private theorem read_returns (checked : Checked call) (extent : Nat) (rows : Response.Rows)
    (fuel : Nat) : Returns (loop call token snapshot extent rows fuel) := by
  induction fuel generalizing rows with
  | zero => rw [loop]; exact pure_returns
  | succ fuel ih =>
    rw [loop]
    split
    · exact pure_returns
    apply bind_returns (checked _ _)
    rintro (err | payload)
    · exact pure_returns
    dsimp only
    split
    · exact pure_returns
    split
    · exact pure_returns
    · exact ih _

private theorem exchange_returns (checked : Checked call) (opened : Opened snapshot) :
    Returns (exchange call limits opened) := by
  unfold exchange sendPages
  apply bind_returns (send_returns checked _ _ _ _ _)
  rintro (err | ⟨⟩)
  · exact pure_returns
  apply bind_returns (ack_returns checked _ _)
  rintro (err | wire)
  · exact pure_returns
  dsimp only
  split
  · exact pure_returns
  · exact read_returns checked _ _ _

/-- In the Lean IO model the native upload adapter wraps even thrown transport
errors as ordinary outcomes. This gives no network progress guarantee. -/
theorem planBefore_returns (host : String) (address : Std.Net.SocketAddressV4)
    (deadline : Nat) (snapshot : Snapshot) (limits : Limits) (before : World) :
    ∃ outcome after, planBefore host address deadline snapshot limits before = .ok outcome after := by
  suffices Returns (planBefore host address deadline snapshot limits) from this before
  unfold planBefore
  split
  · exact pure_returns
  unfold run
  split
  · exact pure_returns
  apply bind_returns (ack_returns (native_checked host address deadline limits) _ _)
  rintro (err | wire)
  · exact pure_returns
  dsimp only
  split
  · exact pure_returns
  apply bind_returns (exchange_returns (native_checked host address deadline limits) _)
  intro outcome
  apply bind_returns (base_returns IO.monoMsNow)
  intro now
  exact bind_returns (native_checked host address _ limits _ _) fun _ => pure_returns

/-- Once the native upload caller has checked Begin, even a transport failure in
Release leaves the exchange result unchanged. The cleanup witness records
a call with the checked token, without claiming that it reached the table. -/
theorem planBefore_cleanup {host : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {before middle : World} {wire : UploadAck} {opened : Opened snapshot}
    (fits : finishBytes snapshot.requests.size ≤ limits.requestBytes)
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (began : ack (unaryPayloadBefore host address deadline limits service) "Begin"
      (header snapshot).encode before = .ok (.ok wire) middle)
    (selected : acceptBegin snapshot wire = .ok opened) :
    let peer : Endpoint := fun d => unaryPayloadBefore host address d limits service
    ∃ outcome last after,
      exchange (peer deadline) limits opened middle = .ok outcome last ∧
      Cleanup peer deadline opened.wire.upload_id last after ∧
      planBefore host address deadline snapshot limits before = .ok outcome after := by
  intro peer
  obtain ⟨outcome, last, exchanged⟩ :=
    exchange_returns (limits := limits) (native_checked host address deadline limits) opened middle
  obtain ⟨observed, after, returned⟩ := planBefore_returns host address deadline snapshot limits before
  have ran := returned
  rw [planBefore, ite_eq_right (Nat.not_lt.mpr fits)] at ran
  obtain ⟨rfl, cleanup⟩ := (run_after_exchange (endpoint := peer) (deadline := deadline)
    valid began selected exchanged).mp ran
  exact ⟨_, last, after, exchanged, cleanup, returned⟩

/-- The native upload adapter matters. A replacement that throws during Release
can hide either a validated plan or an earlier exchange error. -/
theorem run_release_exception {endpoint : Endpoint} {deadline now : Nat}
    {before middle last start after : World} {wire : UploadAck}
    {opened : Opened snapshot} {outcome : Except PlanError Snapshot.Plan} {cause : IO.Error}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (began : ack (endpoint deadline) "Begin" (header snapshot).encode before = .ok (.ok wire) middle)
    (selected : acceptBegin snapshot wire = .ok opened)
    (exchanged : exchange (endpoint deadline) limits opened middle = .ok outcome last)
    (clock : (liftM IO.monoMsNow : IO Nat) last = .ok now start)
    (thrown : endpoint (min deadline (now + 250)) "Release"
      (UploadId.encode ⟨opened.wire.upload_id⟩) start = .error cause after) :
    run endpoint deadline snapshot limits before = .error cause after := by
  unfold run
  simp only [valid]
  erw [EST.bind_of_ok _ began]
  simp only [selected]
  erw [EST.bind_of_ok _ exchanged, EST.bind_of_ok _ clock]
  exact EST.bind_error.mpr (.inl thrown)

end Client
end Hydra.Scheduler.Grpc.Upload
