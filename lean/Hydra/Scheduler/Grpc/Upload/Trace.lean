import Hydra.Scheduler.Grpc.Upload.Client
import Hydra.Scheduler.Grpc.Upload.Delivery

/-! Invert the native caller on the IO worlds of its unary adapter.
Call witnesses alone do not imply server action or even network delivery. -/

namespace Hydra.Scheduler.Grpc.Upload.Client

open Hydra.Protocol
open Hydra.Scheduler.Envelope (Limits)
open hydra_scheduler_v1 (UploadInputPage UploadPosition UploadAck UploadId)
open Read (World Call)

variable {call : Call} {token : String} {snapshot : Snapshot} {limits : Limits}
  {before after : World} {start next : Nat} {plan : Snapshot.Plan}

private theorem bind_ok {α β : Type} {action : IO α} {k : α → IO β} {result : β}
    (ok : (action >>= k : IO β) before = .ok result after) :
    ∃ value middle, action before = .ok value middle ∧ k value middle = .ok result after := by
  change EST.bind action k before = _ at ok
  unfold EST.bind at ok
  split at ok
  · exact ⟨_, _, by assumption, ok⟩
  · contradiction

/-- One unary call and its decoded acknowledgment. -/
def Acknowledged (call : Call) (method : String) (bytes : ByteArray)
    (before : World) (wire : UploadAck) (after : World) : Prop :=
  ∃ payload, call method bytes before = .ok (.ok payload) after ∧ decodeAck payload = .ok wire

private theorem ack_ok {method : String} {bytes : ByteArray} {wire : UploadAck}
    (ok : ack call method bytes before = .ok (.ok wire) after) :
    Acknowledged call method bytes before wire after := by
  obtain ⟨result, middle, received, step⟩ := bind_ok ok
  cases result with
  | error => cases step
  | ok payload =>
    change EST.Out.ok (decodeAck payload) middle = EST.Out.ok (.ok wire) after at step
    exact ⟨payload, (EST.Out.ok.inj step).2 ▸ received, (EST.Out.ok.inj step).1⟩

private theorem check_ok {wire : UploadAck} {offset total : Nat}
    (ok : check wire token snapshot offset total = .ok ()) :
    wire = ⟨token, snapshot.id, toString offset, toString total⟩ := by
  cases wire
  simp [check, Response.checkAck, Except.mapError] at ok
  split at ok <;> simp_all

/-- Encoding in request order, independent of where the client flushes its buffer. -/
def encode (snapshot : Snapshot) (rows : List Snapshot.Request) : ByteArray :=
  rows.foldl (fun acc row => acc ++ Grpc.encodeRequestEntry snapshot.resources row) ByteArray.empty

/-- Successful Append calls are indexed by the offset of the first unsent
request and the partition sent from there. -/
inductive Appends (call : Call) (token : String) (snapshot : Snapshot) :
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

private theorem append_ok {rows : List Snapshot.Request}
    (ok : appendPage call token snapshot start next (encode snapshot rows) before =
      .ok (.ok ()) after) :
    Acknowledged call "Append" (UploadInputPage.encode ⟨token, toString start, encode snapshot rows⟩)
      before ⟨token, snapshot.id, toString next, toString snapshot.requests.size⟩ after := by
  obtain ⟨result, middle, received, step⟩ := bind_ok ok
  cases result with
  | error => cases step
  | ok wire =>
    change EST.Out.ok (check wire token snapshot next snapshot.requests.size) middle =
      EST.Out.ok (.ok ()) after at step
    obtain ⟨checked, rfl⟩ := EST.Out.ok.inj step
    rw [← check_ok checked]
    exact ack_ok received

private theorem send_trace {rows : List Snapshot.Request} {fuel envelope : Nat}
    (cursor : next = start + rows.length) (remaining : next + fuel = snapshot.requests.size)
    (ok : send call limits token snapshot start next envelope (encode snapshot rows) fuel before =
      .ok (.ok ()) after) :
    ∃ pages, Appends call token snapshot start before pages after ∧
      pages.flatten = rows ++ snapshot.requests.toList.drop next := by
  induction fuel generalizing rows before start next envelope with
  | zero =>
    rw [send] at ok
    simp only [Nat.add_zero] at remaining
    split at ok
    · subst next
      exact ⟨[rows], .cons (by omega) (append_ok ok) .nil, by simp [remaining]⟩
    · have empty : rows = [] := List.length_eq_zero_iff.mp (by omega)
      cases ok
      exact ⟨[], .nil, by simp [empty, remaining]⟩
  | succ fuel ih =>
    have lt : next < snapshot.requests.size := by omega
    have remaining' : (next + 1) + fuel = snapshot.requests.size := by omega
    have suffix := List.drop_eq_getElem_cons
      (show next < snapshot.requests.toList.length by simpa using lt)
    rw [suffix, Array.getElem_toList]
    rw [send, dite_eq_left lt] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨pages, calls, eq⟩ := ih (rows := rows ++ [snapshot.requests[next]])
        (start := start) (by simp [cursor, Nat.add_assoc]) remaining' (by simpa [encode] using ok)
      exact ⟨pages, calls, by simpa using eq⟩
    · split at ok
      · obtain ⟨result, middle, received, step⟩ := bind_ok ok
        cases result with
        | error => cases step
        | ok u =>
          cases u
          dsimp only at step
          split at step
          · obtain ⟨pages, calls, eq⟩ := ih (rows := [snapshot.requests[next]])
              (start := next) rfl remaining' (by simpa [encode] using step)
            subst next
            exact ⟨rows :: pages, .cons (by omega) (append_ok received) calls, by simp [eq]⟩
          · cases step
      · cases ok

/-- The acknowledged request sequence assembles back to the offered snapshot. -/
theorem sendPages_trace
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
  unfold finishExtent at ok
  cases parsed : closed.total.toNat? with
  | none => simp [parsed] at ok
  | some n =>
    by_cases le : n ≤ snapshot.requests.size
    · cases h : check closed token snapshot 0 n with
      | error => simp [parsed, le, h] at ok
      | ok =>
        simp [parsed, le, h] at ok
        cases ok
        exact ⟨le, check_ok h⟩
    · simp [parsed, le] at ok
      cases ok

/-- A successfully acknowledged input and Finish leading to the first Read
world. No input decoder or peer is assumed. -/
def Submitted (call : Call) (snapshot : Snapshot) (before : World)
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

/-- The cleanup invocation can report a failure. No acknowledgment is required. -/
def Cleanup (endpoint : Endpoint) (deadline : Nat) (token : String) (before after : World) : Prop :=
  ∃ now middle reply, (liftM IO.monoMsNow : IO Nat) before = .ok now middle ∧
    endpoint (min deadline (now + 250)) "Release" (UploadId.encode ⟨token⟩) middle =
      .ok reply after

/-- Ordinary client returns. Failures before a well-formed token stop at
that point. After one, even a rejected Begin range goes through cleanup. -/
inductive Return (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot) (limits : Limits)
    (before : World) : Except PlanError Snapshot.Plan → World → Prop where
  /-- Reject invalid input locally. -/
  | invalid {cause}
      (rejected : snapshot.validate ⟨snapshot.id, #[]⟩ = .error cause) :
      Return endpoint deadline snapshot limits before (.error (.invalidRequest cause)) before
  /-- Begin did not return a decoded acknowledgment. -/
  | failed {cause after}
      (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
      (failure : ack (endpoint deadline) "Begin" (header snapshot).encode before =
        .ok (.error cause) after) :
      Return endpoint deadline snapshot limits before (.error cause) after
  /-- A malformed token is never used for cleanup. -/
  | malformed {opened after}
      (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
      (received : Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before opened after)
      (bad : tokenShape opened.upload_id = false) :
      Return endpoint deadline snapshot limits before
        (.error (.invalidReply "invalid placement upload token")) after
  /-- Cleanup runs with the issued token regardless of the exchange result. -/
  | attempted {opened mid last outcome after}
      (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
      (received : Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before opened mid)
      (good : tokenShape opened.upload_id = true)
      (body : exchange (endpoint deadline) limits opened snapshot mid = .ok outcome last)
      (cleanup : Cleanup endpoint deadline opened.upload_id last after) :
      Return endpoint deadline snapshot limits before outcome after

/-- An ordinary return stops before acquiring a handle or invokes cleanup after the exchange. -/
theorem run_return (ok : run endpoint deadline snapshot limits before = .ok outcome after) :
    Return endpoint deadline snapshot limits before outcome after := by
  unfold run at ok
  cases hv : snapshot.validate ⟨snapshot.id, #[]⟩ with
  | error =>
    simp only [hv] at ok
    cases ok
    exact .invalid hv
  | ok u =>
    cases u
    simp only [hv] at ok
    obtain ⟨result, mid, received, step⟩ := bind_ok ok
    cases result with
    | error => cases step; exact .failed (by assumption) received
    | ok opened =>
      dsimp only at step
      split at step
      · obtain ⟨value, last, body, step⟩ := bind_ok step
        obtain ⟨now, middle, clock, step⟩ := bind_ok step
        obtain ⟨reply, final, release, step⟩ := bind_ok step
        cases step
        exact .attempted (by assumption) (ack_ok received) (by assumption) body
          ⟨now, middle, reply, clock, release⟩
      · cases step
        exact .malformed (by assumption) (ack_ok received) (by simp_all)

/-- A successful caller has the entire input exchange, the actual read
loop on the acknowledged extent, and one cleanup attempt in IO order. -/
theorem run_success (ok : run endpoint deadline snapshot limits before = .ok (.ok plan) after) :
    snapshot.validate ⟨snapshot.id, #[]⟩ = .ok () ∧
    ∃ token extent startRead last,
      Submitted (endpoint deadline) snapshot before token extent startRead ∧
      Read.readPlan (endpoint deadline) token snapshot extent startRead = .ok (.ok plan) last ∧
      Cleanup endpoint deadline token last after := by
  cases run_return ok with
  | @attempted opened mid last _ _ valid received good body cleanup =>
    unfold exchange at body
    cases h : check opened opened.upload_id snapshot 0 snapshot.requests.size with
    | error => simp only [h] at body; cases body
    | ok u =>
      cases u
      simp only [h] at body
      obtain ⟨sent, sealed, sentOk, step⟩ := bind_ok body
      cases sent with
      | error => cases step
      | ok u =>
        cases u
        obtain ⟨closed, startRead, closeOk, step⟩ := bind_ok step
        cases closed with
        | error => cases step
        | ok wire =>
          cases finish : finishExtent wire opened.upload_id snapshot with
          | error => simp only [finish] at step; cases step
          | ok extent =>
            simp only [finish] at step
            obtain ⟨bound, echoed⟩ := finish_ok finish
            obtain ⟨pages, calls, assembled⟩ := sendPages_trace sentOk
            exact ⟨valid, opened.upload_id, extent, startRead, last,
              ⟨good, bound, mid, sealed, pages, by rw [← check_ok h]; exact received,
                calls, assembled, by rw [← echoed]; exact ack_ok closeOk⟩, step, cleanup⟩

/-- No provenance is needed for the caller's advisory observation. -/
theorem planBefore_trace {host : String} {address : Std.Net.SocketAddressV4}
    (ok : planBefore host address deadline snapshot limits before = .ok (.ok plan) after) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    (Placement.caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) ∧
    ∃ token extent startRead last pages,
      Submitted (peer deadline) snapshot before token extent startRead ∧
      Read.Trace (peer deadline) token snapshot 0 startRead pages last ∧
      Response.reconstruct token snapshot extent pages = .ok plan ∧
      Cleanup peer deadline token last after := by
  unfold planBefore at ok
  obtain ⟨_, token, extent, startRead, last, submitted, read, cleanup⟩ := run_success ok
  obtain ⟨pages, calls, reconstructed⟩ := Read.readPlan_trace read
  exact ⟨Response.caller_trace reconstructed, token, extent, startRead, last, pages,
    submitted, calls, reconstructed, cleanup⟩

/-- A matching service has a retained result for the submitted snapshot,
successful codecs, and same-generation Read evidence. The independent zero
check is needed because then the caller never requests a result page. -/
def Matches (produces : Placement.Service.Producer) (call : Call) (snapshot : Snapshot)
    (before : World) : Prop :=
  ∀ token extent startRead, Submitted call snapshot before token extent startRead →
    ∃ retained time, produces snapshot retained ∧ retained.snapshotId = snapshot.id ∧
      Delivery.Codec snapshot retained ∧
      Delivery.Matched call token snapshot startRead extent
        ⟨⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩, time,
          .finished (.ok (Delivery.encodeRows retained))⟩ ∧
      (extent = 0 → retained.selected.size = 0)

/-- With producer and delivery evidence for the acknowledged submission,
the returned plan realizes that service exchange. -/
theorem delivered {produces : Placement.Service.Producer}
    (ok : run endpoint deadline snapshot limits before = .ok (.ok plan) after)
    (source : Matches produces (endpoint deadline) snapshot before) :
    Placement.Service.Delivered produces snapshot plan := by
  obtain ⟨_, token, extent, startRead, _, submitted, read, _⟩ := run_success ok
  obtain ⟨_, _, produced, id, codec, matched, empty⟩ := source token extent startRead submitted
  exact (Delivery.delivered read produced id codec matched empty).2

end Hydra.Scheduler.Grpc.Upload.Client
