import HydraFoundation.EST
import HydraPlacementRpc.Grpc.Upload.Client
import HydraPlacementRpc.Grpc.Upload.Delivery

/-! Invert the native caller on the IO worlds of its unary adapter.
Call witnesses alone do not imply server action or even network delivery. -/

namespace Hydra.Scheduler.Grpc.Upload.Client

open Hydra.Protocol
open Hydra.Scheduler.Envelope (Limits)
open hydra_scheduler_v1 (UploadInputPage UploadPosition UploadAck UploadId)
open Read (World Call)

variable {call : Call} {token : String} {snapshot : Snapshot} {limits : Limits}
  {before after : World} {start next : Nat} {plan : Snapshot.Plan}

/-- One unary call and its decoded acknowledgment. -/
def Acknowledged (call : Call) (method : String) (bytes : ByteArray)
    (before : World) (wire : UploadAck) (after : World) : Prop :=
  ∃ payload, call method bytes before = .ok (.ok payload) after ∧ decodeAck payload = .ok wire

private theorem ack_ok {method : String} {bytes : ByteArray} {wire : UploadAck}
    (ok : ack call method bytes before = .ok (.ok wire) after) :
    Acknowledged call method bytes before wire after := by
  obtain ⟨result, middle, received, step⟩ := EST.bind_ok.mp ok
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
  obtain ⟨result, middle, received, step⟩ := EST.bind_ok.mp ok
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
      · obtain ⟨result, middle, received, step⟩ := EST.bind_ok.mp ok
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

/-- A successful Begin check retains exactly the decoded reply. -/
private theorem acceptBegin_ok {wire : UploadAck} {opened : Opened snapshot}
    (ok : acceptBegin snapshot wire = .ok opened) : opened.wire = wire := by
  unfold acceptBegin at ok
  split at ok
  · split at ok <;> cases ok
    rfl
  · contradiction

/-- Begin checks all four fields before any use of the returned token. -/
theorem acceptBegin_iff {wire : UploadAck} :
    (∃ opened, acceptBegin snapshot wire = .ok opened) ↔
      tokenShape wire.upload_id = true ∧ wire.snapshot_id = snapshot.id ∧
      wire.position = "0" ∧ wire.total = toString snapshot.requests.size := by
  constructor
  · rintro ⟨opened, accepted⟩
    rw [← acceptBegin_ok accepted]
    have canonical := check_ok opened.matched
    exact ⟨opened.shape, congrArg UploadAck.snapshot_id canonical,
      congrArg UploadAck.position canonical, congrArg UploadAck.total canonical⟩
  · rintro ⟨shape, id, position, total⟩
    have matched : check wire wire.upload_id snapshot 0 snapshot.requests.size = .ok () := by
      simp [check, Response.checkAck, id, position, total, Except.mapError,
        show Nat.repr 0 = "0" from rfl]
    unfold acceptBegin
    split
    · split
      · rename_i failed
        rw [matched] at failed
        contradiction
      · exact ⟨_, rfl⟩
    · contradiction

/-- Rejection returns at the state immediately after the Begin call.
No cleanup call intervenes. -/
theorem run_rejected {wire : UploadAck} {cause : PlanError}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (received : ack (endpoint deadline) "Begin" (header snapshot).encode before = .ok (.ok wire) after)
    (bad : acceptBegin snapshot wire = .error cause) :
    run endpoint deadline snapshot limits before = .ok (.error cause) after := by
  unfold run
  simp only [valid]
  refine EST.bind_ok.mpr ⟨_, _, received, ?_⟩
  simp only [bad]
  rfl

/-- Ordinary returns use a handle only after the complete Begin check. -/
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
  /-- An uncorrelated acknowledgment stops at Begin, including for cleanup. -/
  | rejected {wire cause after}
      (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
      (received : Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before wire after)
      (bad : acceptBegin snapshot wire = .error cause) :
      Return endpoint deadline snapshot limits before (.error cause) after
  /-- Cleanup uses the checked handle even after a failed exchange. -/
  | attempted {opened : Opened snapshot} {mid last outcome after}
      (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
      (received : Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before opened.wire mid)
      (body : exchange (endpoint deadline) limits opened mid = .ok outcome last)
      (cleanup : Cleanup endpoint deadline opened.wire.upload_id last after) :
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
    obtain ⟨result, mid, received, step⟩ := EST.bind_ok.mp ok
    cases result with
    | error => cases step; exact .failed (by assumption) received
    | ok wire =>
      dsimp only at step
      cases accepted : acceptBegin snapshot wire with
      | error cause =>
        simp only [accepted] at step
        cases step
        exact .rejected (by assumption) (ack_ok received) accepted
      | ok opened =>
        simp only [accepted] at step
        obtain ⟨value, last, body, step⟩ := EST.bind_ok.mp step
        obtain ⟨now, middle, clock, step⟩ := EST.bind_ok.mp step
        obtain ⟨reply, final, release, step⟩ := EST.bind_ok.mp step
        cases step
        exact .attempted (opened := opened) (by assumption)
          (by rw [acceptBegin_ok accepted]; exact ack_ok received) body
          ⟨now, middle, reply, clock, release⟩

/-- A successful caller has the entire input exchange, the actual read
loop on the acknowledged extent, and one cleanup attempt in IO order. -/
theorem run_success (ok : run endpoint deadline snapshot limits before = .ok (.ok plan) after) :
    snapshot.validate ⟨snapshot.id, #[]⟩ = .ok () ∧
    ∃ token extent startRead last,
      Submitted (endpoint deadline) snapshot before token extent startRead ∧
      Read.readPlan (endpoint deadline) token snapshot extent startRead = .ok (.ok plan) last ∧
      Cleanup endpoint deadline token last after := by
  cases run_return ok with
  | @attempted opened mid last _ _ valid received body cleanup =>
    unfold exchange at body
    obtain ⟨sent, sealed, sentOk, step⟩ := EST.bind_ok.mp body
    cases sent with
    | error => cases step
    | ok u =>
      cases u
      obtain ⟨closed, startRead, closeOk, step⟩ := EST.bind_ok.mp step
      cases closed with
      | error => cases step
      | ok wire =>
        cases finish : finishExtent wire opened.wire.upload_id snapshot with
        | error => simp only [finish] at step; cases step
        | ok extent =>
          simp only [finish] at step
          obtain ⟨bound, echoed⟩ := finish_ok finish
          obtain ⟨pages, calls, assembled⟩ := sendPages_trace sentOk
          exact ⟨valid, opened.wire.upload_id, extent, startRead, last,
            ⟨opened.shape, bound, mid, sealed, pages, by rw [← check_ok opened.matched]; exact received,
              calls, assembled, by rw [← echoed]; exact ack_ok closeOk⟩, step, cleanup⟩

open Proto.Wire (encodeVarint encodeString)

private theorem varint_size (a b : ByteArray) (n : UInt64) :
    (encodeVarint a n).size + b.size = a.size + (encodeVarint b n).size := by
  fun_induction encodeVarint a n generalizing b
  · rename_i _ _ small
    rw [encodeVarint, dite_eq_left small]
    simp [Nat.add_comm, Nat.add_left_comm]
  · rename_i _ v _ large ih
    conv_rhs => rw [encodeVarint, dite_eq_right large]
    specialize ih (b.push ((v.toUInt8 &&& 0x7f) ||| 0x80))
    simp only [ByteArray.size_push] at ih ⊢
    omega

private theorem field_size (acc : ByteArray) (field : Nat) (bytes : ByteArray) :
    (Proto.Wire.encodeBytes acc field bytes).size = acc.size + Grpc.fieldBytes field bytes.size := by
  have key := varint_size acc ByteArray.empty
    ((field <<< 3) + Proto.Wire.WireType.lengthDelimited.toNat).toUInt64
  have len := varint_size (Proto.Wire.encodeKey acc field .lengthDelimited)
    (Proto.Wire.encodeKey ByteArray.empty field .lengthDelimited) bytes.size.toUInt64
  simp only [Proto.Wire.encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append, Grpc.fieldBytes,
    Proto.Wire.encodeKey, ByteArray.size_empty] at *
  omega

/-- The generated Append encoder omits an empty requests field. For any nonempty
batch the packing calculation includes exactly the field key and length. -/
theorem append_size (token : String) (offset : Nat) (packed : ByteArray) :
    (UploadInputPage.encode ⟨token, toString offset, packed⟩).size =
      overhead token offset + (if packed.isEmpty then 0 else Grpc.fieldBytes 3 packed.size) := by
  simp only [overhead, UploadInputPage.encode, Nat.toString_eq_repr,
    String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run,
    show ByteArray.empty.isEmpty = true from rfl, Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> cases packed.isEmpty <;> simp [pure, field_size]

private theorem append_congr {other : Call} {packed : ByteArray}
    (agree : ∀ bytes : ByteArray, bytes.size ≤ limits.requestBytes →
      call "Append" bytes = other "Append" bytes)
    (fits : overhead token start + Grpc.fieldBytes 3 packed.size ≤ limits.requestBytes) :
    appendPage call token snapshot start next packed = appendPage other token snapshot start next packed := by
  have size : (UploadInputPage.encode ⟨token, toString start, packed⟩).size ≤ limits.requestBytes := by
    rw [append_size]
    split <;> omega
  unfold appendPage ack
  dsimp only
  rw [agree _ size]

private theorem send_congr {other : Call} {packed : ByteArray} (fuel : Nat)
    (agree : ∀ bytes : ByteArray, bytes.size ≤ limits.requestBytes →
      call "Append" bytes = other "Append" bytes)
    (fits : start < next →
      overhead token start + Grpc.fieldBytes 3 packed.size ≤ limits.requestBytes) :
    send call limits token snapshot start next (overhead token start) packed fuel =
      send other limits token snapshot start next (overhead token start) packed fuel := by
  induction fuel generalizing start next packed with
  | zero =>
    rw [send, send]
    split
    · exact append_congr agree (fits ‹_›)
    · rfl
  | succ fuel ih =>
    rw [send, send]
    split
    · dsimp only
      split
      · apply ih
        intro _
        rwa [ByteArray.size_append]
      · split
        · rw [append_congr agree (fits ‹_›)]
          congr 1
          funext result
          cases result with
          | error => rfl
          | ok u =>
            cases u
            dsimp only
            split
            · exact ih (fun _ => by assumption)
            · rfl
        · rfl
    · rfl

/-- The entire sender, including failures and the final flush, depends only on
the endpoint's behavior on Append payloads within the configured limit. -/
theorem sendPages_congr {other : Call}
    (agree : ∀ bytes : ByteArray, bytes.size ≤ limits.requestBytes →
      call "Append" bytes = other "Append" bytes) :
    sendPages call limits token snapshot = sendPages other limits token snapshot :=
  send_congr _ agree (by omega)

private theorem string_size (acc : ByteArray) (field : Nat) (s : String) :
    (encodeString acc field s).size = acc.size + Grpc.fieldBytes field s.utf8ByteSize := by
  exact field_size acc field s.toUTF8

/-- The preflight uses the exact encoded Finish size of every admissible
handle. The Release payload is its first field. -/
theorem finishBytes_exact {count : Nat} (shape : tokenShape token = true) :
    (UploadPosition.encode ⟨token, toString count⟩).size = finishBytes count ∧
    (UploadId.encode ⟨token⟩).size ≤ finishBytes count := by
  have size : token.utf8ByteSize = tokenBytes := by
    simp only [tokenShape, Bool.and_eq_true, beq_iff_eq] at shape
    exact shape.1
  have nonempty : token ≠ "" := by
    intro empty
    subst token
    contradiction
  simp [UploadPosition.encode, UploadId.encode, String.isEmpty_eq_false_iff.mpr nonempty,
    Nat.toString_eq_repr, String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty,
    Id.run, pure, string_size, size, finishBytes]

/-- No clock, connection or Begin when Finish would exceed the request limit. -/
theorem planBefore_refused {host : String} {address : Std.Net.SocketAddressV4}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (large : limits.requestBytes < finishBytes snapshot.requests.size) :
    planBefore host address deadline snapshot limits =
      pure (.error (.invalidRequest "placement upload Finish exceeds the request limit")) := by
  simp only [planBefore, ite_eq_left large, finishRefusal, valid]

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
  split at ok
  · cases ok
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

variable {err : PlanError}

private theorem ack_interrupted {method : String} {bytes : ByteArray}
    (remote : Read.CallError err)
    (failed : ack call method bytes before = .ok (.error err) after) :
    call method bytes before = .ok (.error err) after := by
  obtain ⟨result, middle, received, step⟩ := EST.bind_ok.mp failed
  cases result with
  | error => cases step; exact received
  | ok payload =>
    change EST.Out.ok (decodeAck payload) middle = EST.Out.ok (.error err) after at step
    simp only [decodeAck] at step
    cases remote <;> unfold Except.mapError at step <;> split at step <;> cases step

private theorem check_not_interrupted {wire : UploadAck} {offset total : Nat}
    (remote : Read.CallError err)
    (failed : check wire token snapshot offset total = .error err) : False := by
  unfold check Except.mapError at failed
  cases remote <;> split at failed <;> cases failed

private theorem append_interrupted {packed : ByteArray}
    (remote : Read.CallError err)
    (failed : appendPage call token snapshot start next packed before = .ok (.error err) after) :
    call "Append" (UploadInputPage.encode ⟨token, toString start, packed⟩) before =
      .ok (.error err) after := by
  obtain ⟨result, middle, received, step⟩ := EST.bind_ok.mp failed
  cases result with
  | error => cases step; exact ack_interrupted remote received
  | ok wire =>
    change EST.Out.ok (check wire token snapshot next snapshot.requests.size) middle =
      EST.Out.ok (.error err) after at step
    exact (check_not_interrupted remote (EST.Out.ok.inj step).1).elim

/-- A prefix of the unsent input ending with a failed nonempty page. -/
inductive AppendStopped (call : Call) (token : String) (snapshot : Snapshot) (err : PlanError) :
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

/-- The first unsent row cannot fit even in a fresh buffer at its actual
decimal offset. Only the preceding pages were acknowledged. -/
def PackingRefusal (call : Call) (limits : Limits) (token : String) (snapshot : Snapshot)
    (err : PlanError) (start : Nat) (rows : List Snapshot.Request) (before after : World) : Prop :=
  err = .invalidRequest "one complete placement request exceeds the upload page envelope" ∧
  ∃ pages row tail, Appends call token snapshot start before pages after ∧
    rows = pages.flatten ++ row :: tail ∧
    limits.requestBytes < overhead token (start + pages.flatten.length) +
      Grpc.fieldBytes 3 (Grpc.encodeRequestEntry snapshot.resources row).size

private theorem PackingRefusal.cons {rows tail : List Snapshot.Request} {mid : World}
    (positive : 0 < rows.length)
    (accepted : Acknowledged call "Append"
      (UploadInputPage.encode ⟨token, toString start, encode snapshot rows⟩) before
      ⟨token, snapshot.id, toString (start + rows.length), toString snapshot.requests.size⟩ mid)
    (rest : PackingRefusal call limits token snapshot err (start + rows.length) tail mid after) :
    PackingRefusal call limits token snapshot err start (rows ++ tail) before after := by
  obtain ⟨cause, pages, row, suffix, calls, rfl, large⟩ := rest
  exact ⟨cause, rows :: pages, row, suffix, .cons positive accepted calls,
    by simp, by simpa [Nat.add_assoc] using large⟩

private theorem send_interrupted {rows : List Snapshot.Request} {fuel : Nat}
    (remote : Read.CallError err)
    (cursor : next = start + rows.length) (remaining : next + fuel = snapshot.requests.size)
    (failed : send call limits token snapshot start next (overhead token start)
        (encode snapshot rows) fuel before =
      .ok (.error err) after) :
    AppendStopped call token snapshot err start (rows ++ snapshot.requests.toList.drop next)
      before after ∨
    PackingRefusal call limits token snapshot err start (rows ++ snapshot.requests.toList.drop next)
      before after := by
  induction fuel generalizing rows before start next with
  | zero =>
    rw [send] at failed
    split at failed
    · exact .inl (.failed (by omega) (append_interrupted remote failed))
    · cases failed
  | succ fuel ih =>
    have lt : next < snapshot.requests.size := by omega
    have remaining' : (next + 1) + fuel = snapshot.requests.size := by omega
    have suffix := List.drop_eq_getElem_cons
      (show next < snapshot.requests.toList.length by simpa using lt)
    rw [suffix, Array.getElem_toList]
    rw [send, dite_eq_left lt] at failed
    dsimp only at failed
    split at failed
    · have rest := ih (rows := rows ++ [snapshot.requests[next]])
        (start := start) (by simp [cursor, Nat.add_assoc]) remaining' (by simpa [encode] using failed)
      simpa using rest
    · split at failed
      · obtain ⟨result, middle, received, step⟩ := EST.bind_ok.mp failed
        cases result with
        | error => cases step; exact .inl (.failed (by omega) (append_interrupted remote received))
        | ok u =>
          cases u
          dsimp only at step
          split at step
          · have rest := ih (rows := [snapshot.requests[next]])
              (start := next) rfl remaining' (by simpa [encode] using step)
            subst next
            rcases rest with stopped | refused
            · exact .inl (.next (by omega) (append_ok received) stopped)
            · exact .inr (.cons (by omega) (append_ok received) refused)
          · cases step
            subst next
            refine .inr (.cons (by omega) (append_ok received) ⟨rfl, [], _, _, .nil, rfl, ?_⟩)
            simpa using Nat.lt_of_not_ge (by assumption)
      · cases failed
        have empty : rows = [] := List.length_eq_zero_iff.mp (by omega)
        subst rows
        simp only [List.length_nil, Nat.add_zero] at cursor
        subst next
        refine .inr ⟨rfl, [], _, _, .nil, rfl, ?_⟩
        rename_i _ large
        simpa [encode] using Nat.lt_of_not_ge large

/-- The failing call after a checked Begin. Finish requires acknowledgment
of all requests. Read also requires a checked result count. -/
inductive ExchangeStopped (call : Call) (token : String) (snapshot : Snapshot)
    (err : PlanError) (before after : World) : Prop where
  /-- The client stopped while sending the requests. -/
  | append (failed : AppendStopped call token snapshot err 0 snapshot.requests.toList before after)
  /-- The Finish call failed after the full acknowledged input. -/
  | finish {pages sealed}
      (sent : Appends call token snapshot 0 before pages sealed)
      (assembled : Placement.Upload.assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩
        (Placement.Upload.position pages) = some snapshot)
      (failed : call "Finish" (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩)
        sealed = .ok (.error err) after)
  /-- Finish supplied an accepted result count before the Read failure. -/
  | read {pages sealed startRead extent}
      (sent : Appends call token snapshot 0 before pages sealed)
      (assembled : Placement.Upload.assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩
        (Placement.Upload.position pages) = some snapshot)
      (closed : Acknowledged call "Finish"
        (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed
        ⟨token, snapshot.id, toString 0, toString extent⟩ startRead)
      (bound : extent ≤ snapshot.requests.size)
      (failed : Read.Stopped call token snapshot extent err #[] startRead after)

private theorem finish_not_interrupted {wire : UploadAck} (remote : Read.CallError err)
    (failed : finishExtent wire token snapshot = .error err) : False := by
  unfold finishExtent at failed
  cases parsed : wire.total.toNat? with
  | none => simp [parsed] at failed; cases failed; cases remote
  | some n =>
    by_cases le : n ≤ snapshot.requests.size
    · cases h : check wire token snapshot 0 n with
      | error => simp [parsed, le, h] at failed; subst err; exact check_not_interrupted remote h
      | ok => simp [parsed, le, h] at failed
    · simp [parsed, le] at failed; cases failed; cases remote

private theorem exchange_interrupted {opened : Opened snapshot} (remote : Read.CallError err)
    (failed : exchange call limits opened before = .ok (.error err) after) :
    ExchangeStopped call opened.wire.upload_id snapshot err before after ∨
    PackingRefusal call limits opened.wire.upload_id snapshot err 0 snapshot.requests.toList
      before after := by
  unfold exchange at failed
  obtain ⟨sent, sealed, sentOk, step⟩ := EST.bind_ok.mp failed
  cases sent with
  | error =>
    cases step
    exact Or.imp_left ExchangeStopped.append (send_interrupted (rows := []) (start := 0) (next := 0)
      (fuel := snapshot.requests.size)
      remote rfl (by simp) sentOk)
  | ok u =>
    left
    cases u
    obtain ⟨pages, calls, assembled⟩ := sendPages_trace sentOk
    obtain ⟨closed, startRead, closeOk, step⟩ := EST.bind_ok.mp step
    cases closed with
    | error => cases step; exact .finish calls assembled (ack_interrupted remote closeOk)
    | ok wire =>
      cases finish : finishExtent wire opened.wire.upload_id snapshot with
      | error =>
        simp only [finish] at step
        cases step
        exact (finish_not_interrupted remote finish).elim
      | ok extent =>
        simp only [finish] at step
        obtain ⟨bound, echoed⟩ := finish_ok finish
        exact .read calls assembled (by rw [← echoed]; exact ack_ok closeOk) bound
          (Read.readPlan_callError remote step)

/-- A failure at Begin stops there. After a checked Begin, the same
handle reaches cleanup even if the exchange was interrupted. -/
inductive Interruption (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot)
    (err : PlanError) (before after : World) : Prop where
  /-- Begin returned the error before the client obtained a checked handle. -/
  | beginCall (failed : endpoint deadline "Begin" (header snapshot).encode before =
      .ok (.error err) after)
  /-- After a checked Begin the client attempted cleanup for the same handle. -/
  | opened {opened : Opened snapshot} {mid last}
      (received : Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before
        opened.wire mid)
      (body : ExchangeStopped (endpoint deadline) opened.wire.upload_id snapshot err mid last)
      (cleanup : Cleanup endpoint deadline opened.wire.upload_id last after)

/-- After a checked Begin, the packing loop can refuse the next row
without a failing unary invocation. Release still uses the checked handle. -/
def Refusal (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot) (limits : Limits)
    (err : PlanError) (before after : World) : Prop :=
  ∃ (opened : Opened snapshot) (mid last : World),
    Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before opened.wire mid ∧
    PackingRefusal (endpoint deadline) limits opened.wire.upload_id snapshot err 0
      snapshot.requests.toList mid last ∧
    Cleanup endpoint deadline opened.wire.upload_id last after

/-- With valid local input, transport, status and request errors come
from the unary adapter or from the page size calculation. -/
theorem run_callError (remote : Read.CallError err)
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (failed : run endpoint deadline snapshot limits before = .ok (.error err) after) :
    Interruption endpoint deadline snapshot err before after ∨
    Refusal endpoint deadline snapshot limits err before after := by
  cases run_return failed with
  | invalid rejected => rw [valid] at rejected; contradiction
  | failed valid failure => exact .inl (.beginCall (ack_interrupted remote failure))
  | rejected valid received bad =>
    unfold acceptBegin at bad
    split at bad
    · split at bad
      · cases bad; exact (check_not_interrupted remote (by assumption)).elim
      · cases bad
    · cases bad; cases remote
  | @attempted opened mid last _ _ valid received body cleanup =>
    rcases exchange_interrupted remote body with stopped | refused
    · exact .inl (.opened (opened := opened) received stopped cleanup)
    · exact .inr ⟨opened, mid, last, received, refused, cleanup⟩

/-- An ordinary transport or status error comes from the call that
interrupted submission or reading. Release cannot supply this error. -/
theorem run_interrupted (remote : Read.Interrupted err)
    (failed : run endpoint deadline snapshot limits before = .ok (.error err) after) :
    snapshot.validate ⟨snapshot.id, #[]⟩ = .ok () ∧
      Interruption endpoint deadline snapshot err before after := by
  have valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok () := by
    cases run_return failed with
    | invalid => cases remote
    | failed | rejected | attempted => assumption
  refine ⟨valid, ?_⟩
  rcases run_callError remote.callError valid failed with stopped | ⟨_, _, _, _, ⟨eq, _⟩, _⟩
  · exact stopped
  · subst err; cases remote

/-- The native caller observes a cut or a rejected request. Preserve the
unary call evidence without inferring delivery or remote state. -/
theorem planBefore_interrupted {host : String} {address : Std.Net.SocketAddressV4}
    (remote : Read.Interrupted err)
    (failed : planBefore host address deadline snapshot limits before = .ok (.error err) after) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    Interruption peer deadline snapshot err before after ∧
      match err with
      | .transport _ => (Placement.caller snapshot).MTr .ready [.request snapshot, .cut] .cut
      | .status _ => (Placement.caller snapshot).MTr .ready
          [.request snapshot, .failed .rejected] (.failed .rejected)
      | _ => False := by
  unfold planBefore at failed
  split at failed
  · cases failed; cases remote
  refine ⟨(run_interrupted remote failed).2, ?_⟩
  cases remote with
  | transport => exact .stepL RequestReply.request_step (.stepL ⟨.transportCut, rfl⟩ .refl)
  | status => exact .stepL RequestReply.request_step (.stepL ⟨.refused, rfl⟩ .refl)

end Hydra.Scheduler.Grpc.Upload.Client
