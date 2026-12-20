module

public import HydraPlacementRpc.Grpc.Upload
public import HydraPlacementRpcLaws.Grpc
public import HydraPlacementRpcLaws.Grpc.Unary
public import HydraTransportLaws.Grpc.Routes
public import HydraPlacementRpcLaws.Grpc.Upload.Response
public import HydraPlacementRpcLaws.Grpc.Upload.Lifetime
public import HydraPlacementRpcLaws.Grpc.Upload.Read
public import HydraPlacementRpcLaws.Grpc.Upload.Delivery
public import HydraPlacementRpcLaws.Grpc.Upload.History
public import HydraPlacementLaws.Protocol.PlacementUpload.Global
public import HydraPlacementLaws.Protocol.PlacementUpload.Session
public import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
import HydraFoundation.Hex
import HydraFoundationProof.Hex
import HydraTransportLaws.Proto.Size
import Std.Data.HashMap.Lemmas
import all HydraPlacement.Snapshot
import all HydraPlacement.Upload
import all HydraPlacementLaws.Protocol.PlacementUpload.Session
import all HydraPlacementLaws.Protocol.PlacementUpload.Global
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
import all HydraPlacementRpcLaws.Grpc.Unary
import all HydraPlacementRpcLaws.Grpc.Upload.Delivery
import all HydraPlacementRpcLaws.Grpc.Upload.Response
import all HydraPlacementRpcLaws.Grpc.Upload.History
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Routes
import all HydraTransportLaws.Grpc.Routes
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

variable {call : Call} {token : String} {snapshot : Snapshot} {limits : Limits}
  {before after : World} {start next : Nat} {plan : Snapshot.Plan}

/-- One unary call and its decoded acknowledgment. -/
public def Acknowledged (call : Call) (method : String) (bytes : ByteArray)
    (before : World) (wire : UploadAck) (after : World) : Prop :=
  ∃ payload, call method bytes before = .ok (.ok payload) after ∧ decodeAck payload = .ok wire

private theorem ack_ok {env : Read.UploadEnv} {method : String} {bytes : ByteArray} {wire : UploadAck}
    (ok : (ack method bytes env).run before = .ok (.ok wire) after) :
    Acknowledged env.call method bytes before wire after := by
  unfold ack at ok
  obtain ⟨payload, middle, recvd, step⟩ := Hydra.WP.ExceptT.bind_ok (x := Read.callMethod method bytes env) ok
  rw [show ((MonadExcept.ofExcept (decodeAck payload) : Read.UploadM UploadAck) env).run =
    pure (decodeAck payload) from by cases decodeAck payload <;> rfl] at step
  obtain ⟨hdec, rfl⟩ := pure_ok step
  exact ⟨payload, recvd, hdec⟩

private theorem check_ok {wire : UploadAck} {offset total : Nat}
    (ok : check wire token snapshot offset total = .ok ()) :
    wire = ⟨token, snapshot.id, toString offset, toString total⟩ := by
  cases wire
  simp [check, Response.checkAck, Except.mapError] at ok
  split at ok <;> simp_all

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
  induction calls with
  | nil => simp
  | cons positive _ _ ih => simpa using And.intro positive ih

/-- Every accepted result page advances by at least one selection. -/
public theorem reads_positive {pages : List Response.Page} {extent offset : Nat}
    (aligned : Response.Contiguous token snapshot.id extent offset pages) :
    ∀ rows ∈ pages.map (·.rows.toList), 0 < rows.length := by
  induction pages generalizing offset with
  | nil => simp
  | cons page tail ih =>
    obtain ⟨_, positive, rest⟩ := aligned
    simp only [List.map_cons, List.forall_mem_cons, Array.length_toList]
    exact ⟨positive, ih rest⟩

private theorem append_ok {rows : List Snapshot.Request}
    (ok : (appendPage start next (encode snapshot rows) { call, limits, token, snapshot }).run before =
      .ok (.ok ()) after) :
    Acknowledged call "Append" (UploadInputPage.encode ⟨token, toString start, encode snapshot rows⟩)
      before ⟨token, snapshot.id, toString next, toString snapshot.requests.size⟩ after := by
  unfold appendPage at ok
  dsimp only at ok
  obtain ⟨wire, middle, recvd, step⟩ := Hydra.WP.ExceptT.bind_ok ok
  rw [show (MonadExcept.ofExcept (check wire token snapshot next snapshot.requests.size) :
      ExceptT PlanError IO Unit).run =
    pure (check wire token snapshot next snapshot.requests.size) from by
      cases check wire token snapshot next snapshot.requests.size <;> rfl] at step
  obtain ⟨hchk, rfl⟩ := pure_ok step
  rw [← check_ok hchk]
  exact ack_ok recvd

private theorem send_trace {rows : List Snapshot.Request} {fuel envelope : Nat}
    (cursor : next = start + rows.length) (remaining : next + fuel = snapshot.requests.size)
    (ok : (send start next envelope (encode snapshot rows) fuel
      { call, limits, token, snapshot }).run before = .ok (.ok ()) after) :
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
      obtain ⟨_, rfl⟩ := pure_ok ok
      exact ⟨[], .nil, by simp [empty, remaining]⟩
  | succ fuel ih =>
    have lt : next < snapshot.requests.size := by omega
    have remaining' : (next + 1) + fuel = snapshot.requests.size := by omega
    have suffix := List.drop_eq_getElem_cons
      (show next < snapshot.requests.toList.length by simpa using lt)
    rw [suffix, Array.getElem_toList]
    rw [send] at ok
    dsimp only at ok
    rw [dite_eq_left lt] at ok
    split at ok
    · obtain ⟨pages, calls, eq⟩ := ih (rows := rows ++ [snapshot.requests[next]])
        (start := start) (by simp [cursor, Nat.add_assoc]) remaining' (by simpa [encode] using ok)
      exact ⟨pages, calls, by simpa using eq⟩
    · split at ok
      · obtain ⟨_, middle, recvd, step⟩ := Hydra.WP.ExceptT.bind_ok
          (x := appendPage start next (encode snapshot rows) { call, limits, token, snapshot }) ok
        split at step
        · obtain ⟨pages, calls, eq⟩ := ih (rows := [snapshot.requests[next]])
              (start := next) rfl remaining' (by simpa [encode] using step)
          subst next
          exact ⟨rows :: pages, .cons (by omega) (append_ok recvd) calls, by simp [eq]⟩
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
  unfold finishExtent at ok
  cases parsed : closed.total.toNat? with
  | none => simp [parsed] at ok
  | some n =>
    by_cases le : n ≤ snapshot.requests.size
    · cases h : check closed token snapshot 0 n <;> simp [parsed, le, h] at ok
      cases ok
      exact ⟨le, check_ok h⟩
    · simp [parsed, le] at ok
      cases ok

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
  unfold acceptBegin at ok
  split at ok
  · split at ok <;> cases ok; rfl
  · contradiction

/-- Begin checks all four fields before any use of the returned token. -/
public theorem acceptBegin_iff {wire : UploadAck} :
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
      · rename_i failed; rw [matched] at failed; contradiction
      · exact ⟨_, rfl⟩
    · contradiction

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

private theorem run_exchange_eq {middle last : World} {wire : UploadAck}
    {opened : Opened snapshot} {outcome : Except PlanError Snapshot.Plan}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (began : (ack "Begin" (header snapshot).encode
      { call := endpoint deadline, limits, snapshot }).run before = .ok (.ok wire) middle)
    (selected : acceptBegin snapshot wire = .ok opened)
    (exchanged : exchange (endpoint deadline) limits opened middle = .ok outcome last) :
    run endpoint deadline snapshot limits before =
      ((liftM IO.monoMsNow : IO Nat) >>= fun now =>
        release (endpoint (min deadline (now + 250))) opened >>= fun _ =>
        pure outcome) last := by
  unfold run
  rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _
    (by simp only [valid, Except.mapError, MonadExcept.ofExcept]
        exact pure_eq (Except.ok () : Except PlanError Unit) _)]
  dsimp only
  rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _ began]
  dsimp only
  rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _
    (by simp only [MonadExcept.ofExcept, selected]
        exact pure_eq (Except.ok opened : Except PlanError (Opened snapshot)) _)]
  dsimp only
  rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _
    (show (liftM (m := IO) (exchange (endpoint deadline) limits opened) : ExceptT PlanError IO _).run middle =
      .ok (.ok outcome) last from Hydra.WP.ExceptT.lift_ok_iff.mpr exchanged)]
  dsimp only
  have s1 : (liftM IO.monoMsNow : ExceptT PlanError IO Nat).run =
      Except.ok <$> (liftM IO.monoMsNow : IO Nat) := rfl
  have s2 (now : Nat) :
      (liftM (m := IO) (release (endpoint (min deadline (now + 250))) opened) :
        ExceptT PlanError IO (Except PlanError ByteArray)).run =
      Except.ok <$> release (endpoint (min deadline (now + 250))) opened := rfl
  rw [Hydra.WP.ExceptT.run_bind, s1, map_eq_pure_bind, bind_assoc]
  refine congrFun (congrArg ((liftM IO.monoMsNow : IO Nat) >>= ·) (funext fun now => ?_)) last
  rw [pure_bind]; dsimp only
  rw [Hydra.WP.ExceptT.run_bind, s2, map_eq_pure_bind, bind_assoc]
  refine congrArg (release (endpoint (min deadline (now + 250))) opened >>= ·) (funext fun _ => ?_)
  rw [pure_bind]; rfl

/-- An ordinary return stops before acquiring a handle or invokes cleanup after the exchange. -/
public theorem run_return (ok : run endpoint deadline snapshot limits before = .ok outcome after) :
    Return endpoint deadline snapshot limits before outcome after := by
  unfold run at ok
  cases hv : snapshot.validate ⟨snapshot.id, #[]⟩ with
  | error cause =>
    rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _
      (by simp only [hv, Except.mapError, MonadExcept.ofExcept]
          exact pure_eq (Except.error (.invalidRequest cause) : Except PlanError Unit) before)] at ok
    obtain ⟨rfl, rfl⟩ := pure_ok ok
    exact .invalid hv
  | ok u =>
    cases u
    rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _
      (by simp only [hv, Except.mapError, MonadExcept.ofExcept]
          exact pure_eq (Except.ok () : Except PlanError Unit) before)] at ok
    dsimp only at ok
    rw [Hydra.WP.ExceptT.run_bind] at ok
    obtain ⟨result, mid, recvd, step⟩ := bind_ok ok
    cases result with
    | error => obtain ⟨rfl, rfl⟩ := pure_ok step; exact .failed hv recvd
    | ok wire =>
      dsimp only [ExceptT.bindCont] at step
      rw [Hydra.WP.ExceptT.run_bind] at step
      obtain ⟨_, mid', accepted, rest⟩ := bind_ok step
      cases hacc : acceptBegin snapshot wire with
      | error cause =>
        simp only [hacc, MonadExcept.ofExcept] at accepted
        rw [Hydra.WP.ExceptT.run_throw] at accepted
        obtain ⟨he, rfl⟩ := pure_ok accepted; cases he
        obtain ⟨rfl, rfl⟩ := pure_ok rest
        exact .rejected hv (ack_ok recvd) hacc
      | ok opened =>
        simp only [hacc, MonadExcept.ofExcept] at accepted
        rw [Hydra.WP.ExceptT.run_pure] at accepted
        obtain ⟨ho, rfl⟩ := pure_ok accepted; cases ho
        dsimp only [ExceptT.bindCont] at rest
        rw [Hydra.WP.ExceptT.run_bind] at rest
        obtain ⟨_, _, h1, rest⟩ := bind_ok rest
        change (exchange (endpoint deadline) limits opened >>= fun a => pure (Except.ok a)) _ = _ at h1
        obtain ⟨res, last, body, hp1⟩ := bind_ok h1; obtain ⟨rfl, rfl⟩ := pure_ok hp1
        dsimp only [ExceptT.bindCont] at rest
        rw [Hydra.WP.ExceptT.run_bind] at rest
        obtain ⟨_, _, h2, rest⟩ := bind_ok rest
        change ((liftM IO.monoMsNow : IO Nat) >>= fun a => pure (Except.ok a)) _ = _ at h2
        obtain ⟨now, middle, clock, hp2⟩ := bind_ok h2; obtain ⟨rfl, rfl⟩ := pure_ok hp2
        dsimp only [ExceptT.bindCont] at rest
        rw [Hydra.WP.ExceptT.run_bind] at rest
        obtain ⟨_, _, h3, rest⟩ := bind_ok rest
        change (release (endpoint (min deadline (now + 250))) opened >>= fun a => pure (Except.ok a)) _ = _ at h3
        obtain ⟨reply, final, rel, hp3⟩ := bind_ok h3; obtain ⟨rfl, rfl⟩ := pure_ok hp3
        obtain ⟨rfl, rfl⟩ := pure_ok rest
        exact .attempted (opened := opened) hv
          (by rw [acceptBegin_ok hacc]; exact ack_ok recvd) body ⟨now, middle, reply, clock, rel⟩

/-- Rejection at Begin returns immediately without calling cleanup. -/
public theorem run_rejected {wire : UploadAck} {cause : PlanError}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (recvd : (ack "Begin" (header snapshot).encode
      { call := endpoint deadline, limits, snapshot }).run before = .ok (.ok wire) after)
    (bad : acceptBegin snapshot wire = .error cause) :
    run endpoint deadline snapshot limits before = .ok (.error cause) after := by
  unfold run
  rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _
    (by simp only [valid, Except.mapError, MonadExcept.ofExcept]
        exact pure_eq (Except.ok () : Except PlanError Unit) before)]
  dsimp only
  rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _ recvd]
  dsimp only
  rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _
    (by simp only [bad, MonadExcept.ofExcept]
        exact pure_eq (Except.error cause : Except PlanError (Opened snapshot)) after)]
  dsimp only
  exact pure_eq (Except.error cause : Except PlanError Snapshot.Plan) after

/-- An error returned by the Begin endpoint ends the caller immediately. -/
public theorem begin_failed {err : PlanError}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (failed : endpoint deadline "Begin" (header snapshot).encode before = .ok (.error err) after) :
    run endpoint deadline snapshot limits before = .ok (.error err) after := by
  unfold run
  rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _
    (by simp only [valid, Except.mapError, MonadExcept.ofExcept]
        exact pure_eq (Except.ok () : Except PlanError Unit) before)]
  dsimp only
  rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _
    (show (ack "Begin" (header snapshot).encode { call := endpoint deadline, limits, snapshot }).run before =
      .ok (.error err) after from (bind_of_ok _ failed).trans (pure_eq _ _))]
  dsimp only
  exact pure_eq (Except.error err : Except PlanError Snapshot.Plan) _

/-- After the exchange, an ordinary cleanup result leaves the plan or error unchanged. -/
public theorem run_after_exchange {middle last : World} {wire : UploadAck}
    {opened : Opened snapshot} {outcome observed : Except PlanError Snapshot.Plan}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (began : (ack "Begin" (header snapshot).encode
      { call := endpoint deadline, limits, snapshot }).run before = .ok (.ok wire) middle)
    (selected : acceptBegin snapshot wire = .ok opened)
    (exchanged : exchange (endpoint deadline) limits opened middle = .ok outcome last) :
    run endpoint deadline snapshot limits before = .ok observed after ↔
      observed = outcome ∧ Cleanup endpoint deadline opened.wire.upload_id last after := by
  rw [run_exchange_eq valid began selected exchanged]
  constructor
  · intro returned
    obtain ⟨now, start, clock, rest⟩ := bind_ok returned
    obtain ⟨reply, stop, attempted, done⟩ := bind_ok rest
    obtain ⟨hd, rfl⟩ := pure_ok done; cases hd
    exact ⟨rfl, now, start, reply, clock, attempted⟩
  · rintro ⟨rfl, now, start, reply, clock, attempted⟩
    erw [bind_of_ok _ clock, bind_of_ok _ attempted]
    exact pure_eq _ _

/-- A thrown IO exception during Release propagates as in the underlying unary adapter. -/
public theorem run_release_exception {now : Nat}
    {middle last start : World} {wire : UploadAck} {opened : Opened snapshot}
    {outcome : Except PlanError Snapshot.Plan} {cause : IO.Error}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (began : (ack "Begin" (header snapshot).encode
      { call := endpoint deadline, limits, snapshot }).run before = .ok (.ok wire) middle)
    (selected : acceptBegin snapshot wire = .ok opened)
    (exchanged : exchange (endpoint deadline) limits opened middle = .ok outcome last)
    (clock : (liftM IO.monoMsNow : IO Nat) last = .ok now start)
    (thrown : endpoint (min deadline (now + 250)) "Release"
      (UploadId.encode ⟨opened.wire.upload_id⟩) start = .error cause after) :
    run endpoint deadline snapshot limits before = .error cause after := by
  rw [run_exchange_eq valid began selected exchanged, bind_of_ok _ clock]
  exact bind_of_error _ thrown

/-- A successful caller has the entire input exchange, read loop, and cleanup attempt. -/
public theorem run_success (ok : run endpoint deadline snapshot limits before = .ok (.ok plan) after) :
    snapshot.validate ⟨snapshot.id, #[]⟩ = .ok () ∧
    ∃ token extent startRead last,
      Submitted (endpoint deadline) snapshot before token extent startRead ∧
      Read.readPlan (endpoint deadline) token snapshot extent startRead = .ok (.ok plan) last ∧
      Cleanup endpoint deadline token last after := by
  cases run_return ok with
  | @attempted opened mid last _ _ valid recvd body cleanup =>
    unfold exchange exchangeM at body
    obtain ⟨_, sealed, sentOk, step⟩ := Hydra.WP.ExceptT.bind_ok
      (x := sendPagesM { call := endpoint deadline, limits, token := opened.wire.upload_id, snapshot }) body
    obtain ⟨closed, startRead, closeOk, step⟩ := Hydra.WP.ExceptT.bind_ok
      (x := ack "Finish" (UploadPosition.encode ⟨opened.wire.upload_id, toString snapshot.requests.size⟩)
        { call := endpoint deadline, limits, token := opened.wire.upload_id, snapshot }) step
    obtain ⟨extent, _, finish, step⟩ := Hydra.WP.ExceptT.bind_ok
      (x := (MonadExcept.ofExcept (finishExtent closed opened.wire.upload_id snapshot) :
        Read.UploadM Nat) { call := endpoint deadline, limits, token := opened.wire.upload_id, snapshot }) step
    rw [show ((MonadExcept.ofExcept (finishExtent closed opened.wire.upload_id snapshot) :
        Read.UploadM Nat) _).run =
      pure (finishExtent closed opened.wire.upload_id snapshot) from by
        cases finishExtent closed opened.wire.upload_id snapshot <;> rfl] at finish
    obtain ⟨hfin, rfl⟩ := pure_ok finish
    obtain ⟨bound, echoed⟩ := finish_ok hfin
    obtain ⟨pages, calls, assembled⟩ := sendPages_trace sentOk
    exact ⟨valid, opened.wire.upload_id, extent, startRead, last,
      ⟨opened.shape, bound, mid, sealed, pages, by rw [← check_ok opened.matched]; exact recvd,
        calls, assembled, by rw [← echoed]; exact ack_ok closeOk⟩, step, cleanup⟩

/-! ### Wire size bounds and Finish field checks -/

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

/-- Generated Append encoder omits an empty requests field; nonempty batches add `fieldBytes 3`. -/
public theorem append_size (token : String) (offset : Nat) (packed : ByteArray) :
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
    appendPage start next packed { call, limits, token, snapshot } =
      appendPage start next packed { call := other, limits, token, snapshot } := by
  have size : (UploadInputPage.encode ⟨token, toString start, packed⟩).size ≤ limits.requestBytes := by
    rw [append_size]; split <;> omega
  simp only [appendPage, ack, Read.callMethod, ReaderT.bind, Bind.bind, agree _ size]
  congr 2; funext payload; cases decodeAck payload <;> rfl

private theorem send_congr {other : Call} {packed : ByteArray} (fuel : Nat)
    (agree : ∀ bytes : ByteArray, bytes.size ≤ limits.requestBytes →
      call "Append" bytes = other "Append" bytes)
    (fits : start < next →
      overhead token start + Grpc.fieldBytes 3 packed.size ≤ limits.requestBytes) :
    send start next (overhead token start) packed fuel { call, limits, token, snapshot } =
      send start next (overhead token start) packed fuel { call := other, limits, token, snapshot } := by
  induction fuel generalizing start next packed with
  | zero =>
    conv_lhs => unfold send
    conv_rhs => unfold send
    split
    · exact append_congr agree (fits ‹_›)
    · rfl
  | succ fuel ih =>
    conv_lhs => unfold send
    conv_rhs => unfold send
    dsimp only
    split
    · split
      · apply ih; intro _; rwa [ByteArray.size_append]
      · split
        · dsimp only [ReaderT.bind, Bind.bind]
          rw [append_congr agree (fits ‹_›)]
          congr 1; funext u; split
          · exact ih (fun _ => by assumption)
          · rfl
        · rfl
    · rfl

/-- Sender behavior depends only on Append calls within the request limit. -/
public theorem sendPages_congr {other : Call}
    (agree : ∀ bytes : ByteArray, bytes.size ≤ limits.requestBytes →
      call "Append" bytes = other "Append" bytes) :
    sendPages call limits token snapshot = sendPages other limits token snapshot :=
  congrArg ExceptT.run (send_congr _ agree (by omega))

/-- Exact Finish payload size for any admissible handle; Release fits within it. -/
public theorem finishBytes_exact {count : Nat} (shape : tokenShape token = true) :
    (UploadPosition.encode ⟨token, toString count⟩).size = finishBytes count ∧
    (UploadId.encode ⟨token⟩).size ≤ finishBytes count := by
  have size : token.utf8ByteSize = tokenBytes := by
    simp only [tokenShape, Bool.and_eq_true, beq_iff_eq] at shape; exact shape.1
  have nonempty : token ≠ "" := by intro empty; subst token; contradiction
  have string_size (acc : ByteArray) (field : Nat) (s : String) :
      (encodeString acc field s).size = acc.size + Grpc.fieldBytes field s.utf8ByteSize :=
    field_size acc field s.toUTF8
  simp [UploadPosition.encode, UploadId.encode, String.isEmpty_eq_false_iff.mpr nonempty,
    Nat.toString_eq_repr, String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty,
    Id.run, pure, string_size, size, finishBytes]

/-- No clock, connection, or Begin when Finish would exceed the request limit. -/
public theorem planBefore_refused {host : String} {address : Std.Net.SocketAddressV4}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (large : limits.requestBytes < finishBytes snapshot.requests.size) :
    planBefore host address deadline snapshot limits =
      pure (.error (.invalidRequest "placement upload Finish exceeds the request limit")) := by
  simp only [planBefore, ite_eq_left large, finishRefusal, valid]

/-- Both numeric strings in a checked Finish/Begin ack come explicitly from fields 3 and 4. -/
public theorem count_fields {id : String} {extent : Nat} {payload : ByteArray}
    (ok : decodeAck payload = .ok ⟨token, id, toString 0, toString extent⟩) :
    let text := (Proto.Wire.WireType.lengthDelimited, true)
    Grpc.checkFields payload #[text, text, text, text] = .ok () ∧
    ∃ fields, Proto.Wire.decodeFields (Bytes.Slice.ofByteArray payload) = .ok fields ∧
      Proto.Wire.fieldString? fields 3 = some (toString 0) ∧
      Proto.Wire.fieldString? fields 4 = some (toString extent) := by
  let text := (Proto.Wire.WireType.lengthDelimited, true)
  dsimp only [decodeAck] at ok
  cases checked : Grpc.checkFields payload #[text, text, text, text] with
  | error e => rw [checked] at ok; cases ok
  | ok _ =>
    refine ⟨checked, ?_⟩
    rw [checked] at ok
    change (UploadAck.decode payload).mapError PlanError.invalidReply = _ at ok
    cases decoded : Proto.Wire.decodeFields (Bytes.Slice.ofByteArray payload) with
    | error => simp [UploadAck.decode, decoded, Except.mapError] at ok
    | ok fields =>
      simp [UploadAck.decode, decoded, Except.mapError] at ok
      have present {f : Option String} {n : Nat} (h : f.getD "" = toString n) :
          f = some (toString n) := by
        cases f with
        | none => exact (Nat.repr_ne_empty h.symm).elim
        | some _ => exact congrArg some h
      exact ⟨fields, rfl, present ok.2.2.1, present ok.2.2.2⟩

/-- The Read budget wrapper attaches `field 3` with the client's reply ceiling. -/
public theorem withReadBudget_request (limits : Limits) (call : Call)
    (token : String) (offset : Nat) :
    withReadBudget limits call "Read" (UploadPosition.encode ⟨token, toString offset⟩) =
      call "Read" (UploadRead.encode ⟨token, toString offset, toString limits.replyBytes⟩) := by
  simp only [withReadBudget, ite_true, UploadPosition.encode, UploadRead.encode,
    Nat.toString_eq_repr, String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, Id.run]
  split <;> rfl

/-- Discarded transport errors during Release come from the underlying unary call. -/
public theorem release_transport {name : String} {address : Std.Net.SocketAddressV4}
    {cause : IO.Error}
    (lost : Grpc.unaryPayloadBefore name address deadline limits service "Release"
      (UploadId.mk token).encode before = .ok (.error (.transport cause)) after) :
    (UploadId.mk token).encode.size ≤ limits.requestBytes ∧
    callNativeBefore name address deadline limits service "Release"
      (UploadId.mk token).encode before = .error cause after := by
  unfold Grpc.unaryPayloadBefore at lost
  split at lost
  · cases (pure_ok lost).1
  rename_i fits
  refine ⟨Nat.le_of_not_gt fits, ?_⟩
  unfold Grpc.receive at lost
  rw [bind_of_ok _ (Hydra.WP.EIO.lift_BaseIO_eq _ _), Hydra.WP.EIO.toBaseIO_eq] at lost
  cases h : callNativeBefore name address deadline limits service "Release" (UploadId.mk token).encode before with
  | error => rw [h] at lost; dsimp only at lost; obtain ⟨hc, rfl⟩ := pure_ok lost; cases hc; rfl
  | ok result =>
    rw [h] at lost; dsimp only at lost
    cases result with
    | error => cases (pure_ok lost).1
    | ok =>
      simp only at lost
      split at lost <;> try cases (pure_ok lost).1
      split at lost <;> try cases (pure_ok lost).1
      split at lost <;> cases (pure_ok lost).1

/-! ### Client totality and cleanup preservation -/

private def Returns {α : Type} (action : IO α) : Prop :=
  ∀ start, ∃ value stop, action start = .ok value stop

private theorem pure_returns {α : Type} {x : α} : Returns (pure x) :=
  fun start => ⟨x, start, pure_eq _ _⟩

private theorem bind_returns {α β : Type} {x : IO α} {f : α → IO β}
    (first : Returns x) (rest : ∀ value, Returns (f value)) : Returns (x >>= f) := by
  intro start
  obtain ⟨value, mid, ran⟩ := first start
  obtain ⟨result, stop, returned⟩ := rest value mid
  exact ⟨result, stop, Hydra.WP.EIO.bind_ok_iff.mpr ⟨value, mid, ran, returned⟩⟩

private theorem exceptT_bind_returns {α β : Type} {x : ExceptT PlanError IO α}
    {f : α → ExceptT PlanError IO β}
    (first : Returns x.run) (rest : ∀ value, Returns (f value).run) : Returns (x >>= f).run :=
  bind_returns first fun | .error _ => pure_returns | .ok a => rest a

private theorem ofExcept_returns {ε α : Type} (x : Except ε α) :
    Returns (MonadExcept.ofExcept x : ExceptT ε IO α).run := by
  cases x <;> simp [MonadExcept.ofExcept, throw, throwThe, MonadExceptOf.throw] <;> exact pure_returns

private theorem ofExcept_readerT_returns {ε ρ α : Type} (x : Except ε α) (r : ρ) :
    Returns ((MonadExcept.ofExcept x : ReaderT ρ (ExceptT ε IO) α) r).run := by
  cases x <;> simp [MonadExcept.ofExcept, throw, throwThe, MonadExceptOf.throw] <;> exact pure_returns

private theorem native_checked (host : String) (address : Std.Net.SocketAddressV4)
    (deadline : Nat) (limits : Limits) :
    ∀ method bytes, Returns (Grpc.unaryPayloadBefore host address deadline limits service method bytes) := by
  intro method bytes
  unfold Grpc.unaryPayloadBefore
  split
  · exact pure_returns
  unfold Grpc.receive
  refine bind_returns (fun s => ⟨_, _, Hydra.WP.EIO.lift_BaseIO_eq _ s⟩) fun
    | .error _ | .ok (.error _) => pure_returns
    | .ok (.ok _) => by
      split <;> try exact pure_returns
      split <;> try exact pure_returns
      split <;> try exact pure_returns
      split <;> exact pure_returns

private theorem send_returns (checked : ∀ m b, Returns (call m b)) (start next envelope : Nat)
    (packed : ByteArray) (fuel : Nat) :
    Returns (send start next envelope packed fuel { call, limits, token, snapshot }).run := by
  induction fuel generalizing start next envelope packed with
  | zero =>
    rw [send]; split
    · exact exceptT_bind_returns (exceptT_bind_returns (checked _ _) fun _ => ofExcept_readerT_returns _ _)
        fun _ => ofExcept_returns _
    · exact pure_returns
  | succ fuel ih =>
    rw [send]; dsimp only
    split
    · split
      · exact ih _ _ _ _
      split
      · refine exceptT_bind_returns (exceptT_bind_returns (exceptT_bind_returns (checked _ _)
          fun _ => ofExcept_readerT_returns _ _) fun _ => ofExcept_returns _) fun _ => by
          dsimp only; split <;> [exact ih _ _ _ _; exact pure_returns]
      · exact pure_returns
    · exact pure_returns

private theorem read_returns (checked : ∀ m b, Returns (call m b)) (extent : Nat)
    (rows : Response.Rows) (fuel : Nat) :
    Returns (Read.loop extent rows fuel { call, token, snapshot }).run := by
  induction fuel generalizing rows with
  | zero =>
    rw [Read.loop]; unfold Read.done
    cases Response.complete snapshot extent rows <;> exact pure_returns
  | succ fuel ih =>
    rw [Read.loop]; dsimp only; split
    · unfold Read.done; cases Response.complete snapshot extent rows <;> exact pure_returns
    refine exceptT_bind_returns (checked _ _) fun _ =>
      exceptT_bind_returns (ofExcept_readerT_returns _ _) fun _ =>
      exceptT_bind_returns (ofExcept_readerT_returns _ _) fun next => ih next

/-- In the Lean IO model the native upload adapter wraps even thrown transport errors. -/
public theorem planBefore_returns (host : String) (address : Std.Net.SocketAddressV4)
    (deadline : Nat) (snapshot : Snapshot) (limits : Limits) (before : World) :
    ∃ outcome after, planBefore host address deadline snapshot limits before = .ok outcome after := by
  suffices Returns (planBefore host address deadline snapshot limits) from this before
  unfold planBefore
  split
  · exact pure_returns
  unfold run
  let ch := native_checked host address deadline limits
  refine exceptT_bind_returns (ofExcept_returns ((Snapshot.validate snapshot ⟨snapshot.id, #[]⟩).mapError PlanError.invalidRequest)) fun _ =>
    exceptT_bind_returns (exceptT_bind_returns (ch _ _) fun _ => ofExcept_readerT_returns _ _) fun _ =>
    exceptT_bind_returns (ofExcept_returns (acceptBegin snapshot _)) fun opened =>
    exceptT_bind_returns (bind_returns (exceptT_bind_returns (send_returns ch _ _ _ _ _) fun _ =>
      exceptT_bind_returns (exceptT_bind_returns (ch _ _) fun _ => ofExcept_readerT_returns _ _) fun closed =>
      exceptT_bind_returns (ofExcept_readerT_returns (finishExtent closed opened.wire.upload_id snapshot) _)
        fun extent => read_returns ch extent _ _) fun _ => pure_returns) fun _ =>
    exceptT_bind_returns (bind_returns (fun s => ⟨_, _, Hydra.WP.EIO.lift_BaseIO_eq IO.monoMsNow s⟩)
      fun _ => pure_returns) fun now =>
    exceptT_bind_returns (bind_returns (native_checked host address (min deadline (now + 250)) limits _ _)
      fun _ => pure_returns) fun _ => pure_returns

/-- Once Begin is checked, even a transport cut in Release preserves the exchange result. -/
public theorem planBefore_cleanup {host : String} {address : Std.Net.SocketAddressV4}
    {middle : World} {wire : UploadAck} {opened : Opened snapshot}
    (fits : finishBytes snapshot.requests.size ≤ limits.requestBytes)
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (began : (ack "Begin" (header snapshot).encode
      { call := Grpc.unaryPayloadBefore host address deadline limits service, limits, snapshot }).run
        before = .ok (.ok wire) middle)
    (selected : acceptBegin snapshot wire = .ok opened) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    ∃ outcome last after,
      exchange (peer deadline) limits opened middle = .ok outcome last ∧
      Cleanup peer deadline opened.wire.upload_id last after ∧
      planBefore host address deadline snapshot limits before = .ok outcome after := by
  intro peer
  let ch := native_checked host address deadline limits
  obtain ⟨outcome, last, exchanged⟩ :=
    (exceptT_bind_returns (send_returns ch _ _ _ _ _) fun _ =>
      exceptT_bind_returns (exceptT_bind_returns (ch _ _) fun _ => ofExcept_readerT_returns _ _) fun closed =>
      exceptT_bind_returns (ofExcept_readerT_returns (finishExtent closed opened.wire.upload_id snapshot) _)
        fun extent => read_returns ch extent _ _) middle
  obtain ⟨observed, after, returned⟩ := planBefore_returns host address deadline snapshot limits before
  have ran := returned
  rw [planBefore, ite_eq_right (Nat.not_lt.mpr fits)] at ran
  obtain ⟨rfl, cleanup⟩ := (run_after_exchange (endpoint := peer) (deadline := deadline)
    valid began selected exchanged).mp ran
  exact ⟨_, last, after, exchanged, cleanup, returned⟩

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

/-- Successful `planBefore` realizes the caller session on its actual input and output partitions. -/
public theorem planBefore_session {host : String} {address : Std.Net.SocketAddressV4}
    (ok : planBefore host address deadline snapshot limits before = .ok (.ok plan) after) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    ∃ token extent inputs pages opened sealed startRead lastRead,
      Acknowledged (peer deadline) "Begin" (header snapshot).encode before
        ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened ∧
      Appends (peer deadline) token snapshot 0 opened inputs sealed ∧
      inputs.flatten = snapshot.requests.toList ∧
      Acknowledged (peer deadline) "Finish"
        (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed
        ⟨token, snapshot.id, toString 0, toString extent⟩ startRead ∧
      Read.Trace (peer deadline) token snapshot 0 startRead pages lastRead ∧
      Response.reconstruct token snapshot extent pages = .ok plan ∧
      Cleanup peer deadline token lastRead after ∧
      (Placement.Upload.Session.caller snapshot).MTr .ready
        (Placement.Upload.Session.history snapshot token extent inputs
          (pages.map (·.rows.toList)) plan) (.done plan) := by
  unfold planBefore at ok
  split at ok
  · cases (pure_ok ok).1
  obtain ⟨_, token, extent, startRead, lastRead, submitted, read, cleanup⟩ := run_success ok
  obtain ⟨_, bound, opened, sealed, inputs, began, appends, assembled, closed⟩ := submitted
  obtain ⟨pages, trace, decoded⟩ := Read.readPlan_trace read
  obtain ⟨aligned, ordered, count, id, valid⟩ := Response.reconstruct_exact decoded
  exact ⟨token, extent, inputs, pages, opened, sealed, startRead, lastRead, began, appends,
    Placement.Upload.Session.input_order assembled, closed, trace, decoded, cleanup,
    Placement.Upload.Session.history_trace assembled appends.positive bound (reads_positive aligned)
      (by simpa only [List.flatMap_def] using ordered) count id valid⟩

/-- Under `Matches`, `planBefore` realizes the global service session and both role projections. -/
public theorem planBefore_global {host : String} {address : Std.Net.SocketAddressV4}
    {produces : Placement.Service.Producer}
    (ok : planBefore host address deadline snapshot limits before = .ok (.ok plan) after)
    (source : Matches produces (Grpc.unaryPayloadBefore host address deadline limits service)
      snapshot before) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    ∃ token extent inputs pages opened sealed startRead lastRead,
      Acknowledged (peer deadline) "Begin" (header snapshot).encode before
        ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened ∧
      Appends (peer deadline) token snapshot 0 opened inputs sealed ∧
      Acknowledged (peer deadline) "Finish"
        (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed
        ⟨token, snapshot.id, toString 0, toString extent⟩ startRead ∧
      Read.Trace (peer deadline) token snapshot 0 startRead pages lastRead ∧
      Response.reconstruct token snapshot extent pages = .ok plan ∧
      Cleanup peer deadline token lastRead after ∧
      let events := Placement.Upload.Session.history snapshot token extent inputs
        (pages.map (·.rows.toList)) plan
      (Placement.Upload.Global.service produces snapshot plan).MTr .ready events (.done plan) ∧
      Placement.Upload.Global.Projects snapshot events := by
  obtain ⟨token, extent, inputs, pages, opened, sealed, startRead, lastRead,
    began, appends, _, closed, trace, decoded, cleanup, client⟩ := planBefore_session ok
  unfold planBefore at ok
  split at ok
  · cases (pure_ok ok).1
  have produced := ((Placement.Service.exchange_iff ..).mp (delivered ok source)).1
  have path := (Placement.Upload.Global.lift_trace (produces := produces) (retained := plan)
    client ⟨produced, rfl⟩).1
  exact ⟨token, extent, inputs, pages, opened, sealed, startRead, lastRead,
    began, appends, closed, trace, decoded, cleanup, path,
    (Placement.Upload.Global.exchange_trace path).2.2⟩

variable {err : PlanError}

private theorem ack_interrupted {env : Read.UploadEnv} {method : String} {bytes : ByteArray}
    (remote : Read.CallError err)
    (failed : (ack method bytes env).run before = .ok (.error err) after) :
    env.call method bytes before = .ok (.error err) after := by
  unfold ack at failed
  obtain ⟨res, _, recvd, step⟩ := bind_ok failed
  cases res with
  | error err' => obtain ⟨he, rfl⟩ := pure_ok step; cases he; exact recvd
  | ok payload =>
    dsimp only [ExceptT.bindCont] at step
    cases hdec : decodeAck payload with
    | ok => simp [hdec, MonadExcept.ofExcept] at step; cases (pure_ok step).1
    | error =>
      simp [hdec, MonadExcept.ofExcept, throw, throwThe, MonadExceptOf.throw] at step
      obtain ⟨herr, _⟩ := pure_ok step; cases herr
      cases remote <;> unfold decodeAck Except.mapError at hdec <;> dsimp only at hdec <;>
        split at hdec <;> cases hdec

private theorem check_not_interrupted {wire : UploadAck} {offset total : Nat}
    (remote : Read.CallError err)
    (failed : check wire token snapshot offset total = .error err) : False := by
  unfold check Except.mapError at failed
  cases remote <;> split at failed <;> cases failed

private theorem append_interrupted {packed : ByteArray}
    (remote : Read.CallError err)
    (failed : (appendPage start next packed { call, limits, token, snapshot }).run before =
      .ok (.error err) after) :
    call "Append" (UploadInputPage.encode ⟨token, toString start, packed⟩) before =
      .ok (.error err) after := by
  unfold appendPage at failed; dsimp only at failed
  obtain ⟨res, _, recvd, step⟩ := bind_ok failed
  cases res with
  | error err' => obtain ⟨he, rfl⟩ := pure_ok step; cases he; exact ack_interrupted remote recvd
  | ok wire =>
    dsimp only [ExceptT.bindCont] at step
    cases hchk : check wire token snapshot next snapshot.requests.size with
    | ok => simp [hchk, MonadExcept.ofExcept] at step; cases (pure_ok step).1
    | error =>
      simp [hchk, MonadExcept.ofExcept, throw, throwThe, MonadExceptOf.throw] at step
      obtain ⟨herr, _⟩ := pure_ok step; cases herr
      exact (check_not_interrupted remote hchk).elim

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
  refine ⟨pages, row, tail, calls, order, ?_⟩
  let item := Grpc.encodePlanningRequest (snapshot.resources.map (·.name)) row
  have pos : 0 < (Grpc.encodeRequestEntry snapshot.resources row).size := by
    change 0 < (Proto.Wire.encodeBytes ByteArray.empty 1 item).size
    simp only [Proto.Wire.encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) ((varint_grows _ _).trans_le (Nat.le_add_right _ _))
  rw [append_size, ite_eq_right (by simp [ByteArray.isEmpty, Nat.ne_of_gt pos])]
  exact large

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
    (failed : (send start next (overhead token start) (encode snapshot rows) fuel
        { call, limits, token, snapshot }).run before = .ok (.error err) after) :
    AppendStopped call token snapshot err start (rows ++ snapshot.requests.toList.drop next)
      before after ∨
    PackingRefusal call limits token snapshot err start (rows ++ snapshot.requests.toList.drop next)
      before after := by
  induction fuel generalizing rows before start next with
  | zero =>
    rw [send] at failed; split at failed
    · exact .inl (.failed (by omega) (append_interrupted remote failed))
    · cases (pure_ok failed).1
  | succ fuel ih =>
    have lt : next < snapshot.requests.size := by omega
    have remaining' : (next + 1) + fuel = snapshot.requests.size := by omega
    have suffix := List.drop_eq_getElem_cons (show next < snapshot.requests.toList.length by simpa using lt)
    rw [suffix, Array.getElem_toList]
    rw [send] at failed; dsimp only at failed; rw [dite_eq_left lt] at failed
    split at failed
    · have rest := ih (rows := rows ++ [snapshot.requests[next]])
        (start := start) (by simp [cursor, Nat.add_assoc]) remaining' (by simpa [encode] using failed)
      simpa using rest
    · split at failed
      · obtain ⟨res, middle, recvd, step⟩ := bind_ok failed
        cases res with
        | error err' =>
          obtain ⟨he, rfl⟩ := pure_ok step; cases he
          exact .inl (.failed (by omega) (append_interrupted remote recvd))
        | ok _ =>
          dsimp only [ExceptT.bindCont] at step
          split at step
          · have step' : (send next (next + 1) (overhead token next)
                (Grpc.encodeRequestEntry snapshot.resources snapshot.requests[next]) fuel
                { call, limits, token, snapshot }).run middle = .ok (.error err) after := step
            have rest := ih (rows := [snapshot.requests[next]])
              (start := next) rfl remaining' (by simpa [encode] using step')
            subst next
            rcases rest with stopped | refused
            · exact .inl (.next (by omega) (append_ok recvd) stopped)
            · exact .inr (.cons (by omega) (append_ok recvd) refused)
          · obtain ⟨heq, rfl⟩ := pure_ok step; cases heq; subst next
            refine .inr (.cons (by omega) (append_ok recvd) ⟨rfl, [], _, _, .nil, rfl, ?_⟩)
            simpa using Nat.lt_of_not_ge (by assumption)
      · obtain ⟨heq, rfl⟩ := pure_ok failed; cases heq
        have empty : rows = [] := List.length_eq_zero_iff.mp (by omega)
        subst rows; simp only [List.length_nil, Nat.add_zero] at cursor; subst next
        refine .inr ⟨rfl, [], _, _, .nil, rfl, ?_⟩
        rename_i _ large; simpa [encode] using Nat.lt_of_not_ge large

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
  unfold exchange exchangeM at failed
  obtain ⟨r1, sealed, sentOk, step⟩ := bind_ok failed
  cases r1 with
  | error err' =>
    obtain ⟨he, rfl⟩ := pure_ok step; cases he
    exact Or.imp_left ExchangeStopped.append (send_interrupted (rows := []) (start := 0) (next := 0)
      (fuel := snapshot.requests.size) remote rfl (by simp) sentOk)
  | ok _ =>
    left; dsimp only [ExceptT.bindCont] at step
    obtain ⟨pages, calls, assembled⟩ := sendPages_trace sentOk
    obtain ⟨r2, startRead, closeOk, step⟩ := bind_ok step
    cases r2 with
    | error err' =>
      obtain ⟨he, rfl⟩ := pure_ok step; cases he
      exact .finish calls assembled (ack_interrupted remote closeOk)
    | ok closed =>
      dsimp only [ExceptT.bindCont] at step
      obtain ⟨r3, _, finish, step⟩ := bind_ok step
      cases r3 with
      | error err' =>
        obtain ⟨he, rfl⟩ := pure_ok step; cases he
        cases hfin : finishExtent closed opened.wire.upload_id snapshot with
        | ok => simp [hfin, MonadExcept.ofExcept] at finish; cases (pure_ok finish).1
        | error =>
          simp [hfin, MonadExcept.ofExcept, throw, throwThe, MonadExceptOf.throw] at finish
          obtain ⟨herr, _⟩ := pure_ok finish; cases herr
          exact (finish_not_interrupted remote hfin).elim
      | ok extent =>
        cases hfin : finishExtent closed opened.wire.upload_id snapshot with
        | error =>
          simp [hfin, MonadExcept.ofExcept, throw, throwThe, MonadExceptOf.throw] at finish
          cases (pure_ok finish).1
        | ok actual =>
          simp [hfin, MonadExcept.ofExcept] at finish
          obtain ⟨he, rfl⟩ := pure_ok finish; cases he
          obtain ⟨bound, echoed⟩ := finish_ok hfin
          exact .read calls assembled (by rw [← echoed]; exact ack_ok closeOk) bound
            (Read.readPlan_callError remote step)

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

/-- Recover the invocation returning the error, even when it rejected its own input. -/
public theorem Interruption.failedCall
    (stopped : Interruption endpoint deadline snapshot err before after) :
    ∃ method bytes first last, endpoint deadline method bytes first = .ok (.error err) last := by
  cases stopped with
  | beginCall failed => exact ⟨_, _, _, _, failed⟩
  | opened recvd body cleanup =>
    cases body with
    | finish _ _ failed => exact ⟨_, _, _, _, failed⟩
    | append failed =>
      generalize snapshot.requests.toList = rows at failed
      generalize (0 : Nat) = start at failed
      clear recvd cleanup
      induction failed with
      | failed _ failed => exact ⟨_, _, _, _, failed⟩
      | next _ _ _ ih => exact ih
    | read _ _ closed _ failed =>
      clear closed
      generalize (#[] : Response.Rows) = selected at failed
      clear recvd cleanup
      induction failed with
      | failed _ failed => exact ⟨_, _, _, _, failed⟩
      | next _ _ _ _ ih => exact ih

/-- After a checked Begin, the packing loop can refuse the next row without a network call. -/
public def Refusal (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot) (limits : Limits)
    (err : PlanError) (before after : World) : Prop :=
  ∃ (opened : Opened snapshot) (mid last : World),
    Acknowledged (endpoint deadline) "Begin" (header snapshot).encode before opened.wire mid ∧
    PackingRefusal (endpoint deadline) limits opened.wire.upload_id snapshot err 0
      snapshot.requests.toList mid last ∧
    Cleanup endpoint deadline opened.wire.upload_id last after

/-- With valid local input, transport, status, and request errors come from unary calls or packing. -/
public theorem run_callError (remote : Read.CallError err)
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (failed : run endpoint deadline snapshot limits before = .ok (.error err) after) :
    Interruption endpoint deadline snapshot err before after ∨
    Refusal endpoint deadline snapshot limits err before after := by
  cases run_return failed with
  | invalid rejected => rw [valid] at rejected; contradiction
  | failed _ failure => exact .inl (.beginCall (ack_interrupted remote failure))
  | rejected _ _ bad =>
    unfold acceptBegin at bad
    split at bad
    · split at bad
      · cases bad; exact (check_not_interrupted remote (by assumption)).elim
      · cases bad
    · cases bad; cases remote
  | @attempted opened mid last _ _ _ recvd body cleanup =>
    rcases exchange_interrupted remote body with stopped | refused
    · exact .inl (.opened (opened := opened) recvd stopped cleanup)
    · exact .inr ⟨opened, mid, last, recvd, refused, cleanup⟩

/-- An ordinary transport or status error comes from the call that interrupted the exchange. -/
public theorem run_interrupted (remote : Read.Interrupted err)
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

/-- The native caller observes a cut or rejected request, projecting to the caller LTS. -/
public theorem planBefore_interrupted {host : String} {address : Std.Net.SocketAddressV4}
    (remote : Read.Interrupted err)
    (failed : planBefore host address deadline snapshot limits before = .ok (.error err) after) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    Interruption peer deadline snapshot err before after ∧
      match err with
      | .transport _ => (Placement.caller snapshot).MTr .ready [.request snapshot, .cut] .cut
      | .status _ => (Placement.caller snapshot).MTr .ready
          [.request snapshot, .failed .rejected] (.failed .rejected)
      | _ => False := by
  unfold planBefore at failed; split at failed
  · obtain ⟨heq, _⟩ := pure_ok failed; cases heq; cases remote
  refine ⟨(run_interrupted remote failed).2, ?_⟩
  cases remote with
  | transport => exact .stepL RequestReply.request_step (.stepL ⟨.transportCut, rfl⟩ .refl)
  | status => exact .stepL RequestReply.request_step (.stepL ⟨.refused, rfl⟩ .refl)

/-- For validated input, a returned request error is a Finish preflight, unary limit, or packing refusal. -/
public theorem planBefore_invalidRequest {host : String} {address : Std.Net.SocketAddressV4}
    {cause : String}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (failed : planBefore host address deadline snapshot limits before =
      .ok (.error (.invalidRequest cause)) after) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    (cause = "placement upload Finish exceeds the request limit" ∧ before = after ∧
      limits.requestBytes < finishBytes snapshot.requests.size) ∨
    (cause = "scheduler request is too large" ∧
      Interruption peer deadline snapshot (.invalidRequest cause) before after ∧
      ∃ method bytes world, peer deadline method bytes world =
        .ok (.error (.invalidRequest cause)) world ∧ limits.requestBytes < bytes.size) ∨
    (cause = "one complete placement request exceeds the upload page envelope" ∧
      ∃ (opened : Opened snapshot) (mid last : World) (pages : List (List Snapshot.Request))
          (row : Snapshot.Request) (tail : List Snapshot.Request),
        let token := opened.wire.upload_id
        Acknowledged (peer deadline) "Begin" (header snapshot).encode before opened.wire mid ∧
        Appends (peer deadline) token snapshot 0 mid pages last ∧
        snapshot.requests.toList = pages.flatten ++ row :: tail ∧
        limits.requestBytes < overhead token pages.flatten.length +
          Grpc.fieldBytes 3 (Grpc.encodeRequestEntry snapshot.resources row).size ∧
        (Placement.Upload.Session.caller snapshot).MTr .ready
          (.begin ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩ token ::
            Placement.Upload.Session.appends token snapshot.id 0 pages)
          (.sending token pages.flatten) ∧
        Cleanup peer deadline token last after) := by
  unfold planBefore at failed; split at failed
  · simp only [finishRefusal, valid] at failed
    obtain ⟨hf, rfl⟩ := pure_ok failed; cases hf
    exact .inl ⟨rfl, rfl, by assumption⟩
  right
  rcases run_callError (.invalidRequest cause) valid failed with stopped | refused
  · obtain ⟨method, bytes, first, last, failure⟩ := stopped.failedCall
    obtain ⟨large, message, rfl⟩ := Unary.unaryPayloadBefore_invalidRequest failure
    exact .inl ⟨message, stopped, method, bytes, first, failure, large⟩
  · obtain ⟨opened, mid, last, recvd, ⟨eq, pages, row, tail, calls, ordered, large⟩, cleanup⟩ := refused
    refine .inr ⟨PlanError.invalidRequest.inj eq, opened, mid, last, pages, row, tail, recvd, calls,
      ordered, by simpa using large, ?_, cleanup⟩
    refine .stepL ⟨.begin opened.wire.upload_id, rfl⟩ ?_
    simpa using Placement.Upload.Session.append_trace (snapshot := snapshot) (token := opened.wire.upload_id)
      (inputs := pages) (sent := []) (prefixRows := pages.flatten) (events := []) (by simp)
      ⟨row :: tail, ordered.symm⟩ calls.positive .refl

/-! ### Finish retry semantics -/

section
set_option experimental.vcgen true
open scoped Hydra.WP

/-- At most one extra Finish call on a transport failure. -/
public theorem retryFinish_step (peer : Endpoint) (d : Nat) (method : String) (bytes : ByteArray)
    (a : World) :
    retryFinish peer d method bytes a =
      match peer d method bytes a with
      | .ok (.error (.transport cause)) b =>
        if method = "Finish" then peer d method bytes b else .ok (.error (.transport cause)) b
      | result => result := by
  unfold retryFinish; split
  · cases hcall : peer d method bytes a with
    | error => rw [bind_of_error _ hcall]
    | ok result =>
      rw [bind_of_ok _ hcall]
      cases result with
      | ok => exact pure_eq _ _
      | error cause => cases cause <;> first | exact pure_eq _ _ | rfl
  · cases peer d method bytes a with
    | error => rfl
    | ok result => cases result with | ok => rfl | error cause => cases cause <;> rfl

/-- Zero or one transport failure on Finish before the delivered attempt. -/
public def FinishGap (call : Call) (bytes : ByteArray) (a b : World) : Prop :=
  a = b ∨ ∃ cause, call "Finish" bytes a = .ok (.error (.transport cause)) b

/-- A successful retried Finish has a final attempt on the exact bytes and deadline. -/
public theorem retryFinish_ok {peer : Endpoint} {d : Nat} {bytes payload : ByteArray} {a b : World}
    (ok : retryFinish peer d "Finish" bytes a = .ok (.ok payload) b) :
    ∃ sent, FinishGap (peer d) bytes a sent ∧ peer d "Finish" bytes sent = .ok (.ok payload) b := by
  simp only [retryFinish, ↓reduceIte] at ok
  apply Hydra.WP.Triple.of_ok ok
  vcgen <;> simp_all [FinishGap]

end

private theorem appends_retry {peer : Endpoint} {d : Nat}
    (calls : Appends (retryFinish peer d) token snapshot start before inputs after) :
    Appends (peer d) token snapshot start before inputs after := by
  induction calls with
  | nil => exact .nil
  | cons positive accepted _ ih => exact .cons positive accepted ih

private theorem reads_retry (peer : Endpoint) (d : Nat) (token : String)
    (snapshot : Snapshot) (extent : Nat) :
    Read.readPlan (retryFinish peer d) token snapshot extent =
      Read.readPlan (peer d) token snapshot extent := by
  suffices ∀ fuel rows,
      (Read.loop extent rows fuel { call := retryFinish peer d, token, snapshot }).run =
      (Read.loop extent rows fuel { call := peer d, token, snapshot }).run from this extent #[]
  intro fuel; induction fuel with
  | zero => intro rows; rfl
  | succ fuel ih =>
    intro rows
    conv_lhs => unfold Read.loop
    conv_rhs => unfold Read.loop
    dsimp only; split
    · rfl
    · simp only [Read.callMethod, ReaderT.bind, Bind.bind]
      have hRead : retryFinish peer d "Read" = peer d "Read" := by funext bytes; simp [retryFinish]
      rw [hRead]; congr 2; funext a
      have hOf : ∀ {α} (e : Except PlanError α),
          (MonadExcept.ofExcept e : Read.UploadM α) { call := retryFinish peer d, token, snapshot } =
          (MonadExcept.ofExcept e : Read.UploadM α) { call := peer d, token, snapshot } := by
        intro α e; cases e <;> rfl
      rw [hOf]; congr 2; funext pair; rw [hOf]; congr 2; funext next; exact ih next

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
      rows.foldl (fun size row => size + row.size) 0 ≤ budget := by
  unfold solve at ok
  cases h : assemble header pages.toList with
  | none => simp only [h] at ok; cases (pure_ok ok).1
  | some s =>
    cases valid : s.validate ⟨s.id, #[]⟩ with
    | error => simp only [h, valid] at ok; cases (pure_ok ok).1
    | ok =>
      simp only [h, valid] at ok
      rw [bind_of_ok _ (Hydra.WP.EIO.lift_BaseIO_eq _ _), Hydra.WP.EIO.toBaseIO_eq] at ok
      cases heard : planner s before with
      | error => rw [heard] at ok; dsimp only at ok; cases (pure_ok ok).1
      | ok answer =>
        rw [heard] at ok; dsimp only at ok
        cases answer with
        | error => cases (pure_ok ok).1
        | ok candidate =>
          cases checked : s.validate candidate with
          | error => simp [checked, bind, Except.bind, Except.mapError] at ok; cases (pure_ok ok).1
          | ok u =>
            cases u
            by_cases bound : (Delivery.encodeRows candidate).foldl (fun size row => size + row.size) 0 > budget
            · simp [checked, bind, Except.bind, Except.mapError, bound] at ok; cases (pure_ok ok).1
            · simp [checked, bind, Except.bind, Except.mapError, bound] at ok
              obtain ⟨hs, rfl⟩ := pure_ok ok; cases hs
              exact ⟨s, candidate, rfl, heard, checked, rfl, Nat.le_of_not_gt bound⟩

variable {token : String} {now offset : Nat} {entries next : Entries} {view : View}

private theorem position_ok {pos : Nat} (ok : position (toString offset) = .ok pos) : pos = offset := by
  unfold position at ok
  split at ok
  · split at ok
    · rename_i canonical; cases ok; exact Nat.repr_injective (beq_iff_eq.mp canonical)
    · cases ok
  · cases ok

/-- A successful lookup copies the finished entry at the requested offset and refreshes its timestamp. -/
public theorem lookup_ok (ok : lookup ⟨token, toString offset⟩ now entries = .ok (view, next)) :
    ∃ header touched rows,
      entries[token]? = some ⟨header, touched, .finished (.ok rows)⟩ ∧
      offset ≤ rows.size ∧ view = (header, rows, offset) ∧
      next = entries.insert token ⟨header, now, .finished (.ok rows)⟩ := by
  unfold lookup at ok
  cases found : entries[token]? with
  | none => simp [entry, found, bind, Except.bind] at ok
  | some e =>
    rcases e with ⟨h, touched, phase⟩
    have get : entry entries token = .ok ⟨h, touched, phase⟩ := by simp [entry, found]; rfl
    cases pos : position (toString offset) with
    | error => simp only [get, pos, bind, Except.bind] at ok; cases ok
    | ok index =>
      obtain rfl := position_ok pos
      simp only [get, pos, bind, Except.bind] at ok
      cases phase with
      | receiving | planning => cases ok
      | finished result =>
        cases result with
        | error => cases ok
        | ok data =>
          dsimp only at ok
          split at ok
          · cases ok; exact ⟨h, touched, data, rfl, by assumption, rfl, rfl⟩
          · cases ok

variable {completed idle : Nat} {range : UploadAck} {encoded payload : ByteArray} {limit : Nat}

/-- Across any edits from one completion, a successful lookup after sweep sees the exact completed result. -/
public theorem lookup_stable
    (history : ReflTransGen Step (some ⟨header, completed, .finished (.ok rows)⟩) entries[token]?)
    (ok : lookup ⟨token, toString offset⟩ now (Lifetime.sweep entries now idle) = .ok (view, next)) :
    view = (header, rows, offset) ∧ offset ≤ rows.size ∧
      next[token]? = some ⟨header, now, .finished (.ok rows)⟩ := by
  obtain ⟨h, touched, data, found, bound, copied, rfl⟩ := lookup_ok ok
  have steps := history.trans (Lifetime.sweep_steps entries token now idle)
  rw [found] at steps
  obtain ⟨same, equal⟩ := Lifetime.finished_stable steps
  change h = header at same; subst h; cases equal
  exact ⟨copied, bound, Std.HashMap.getElem?_insert_self⟩

/-- Even if later response packing fails, a successful lookup resets the idle interval. -/
public theorem refresh_until (later timeout : Nat)
    (history : ReflTransGen Step (some ⟨header, completed, .finished (.ok rows)⟩) entries[token]?)
    (ok : lookup ⟨token, toString offset⟩ now (Lifetime.sweep entries now idle) = .ok (view, next)) :
    (Lifetime.sweep next later timeout)[token]? =
      if later - now < timeout then some ⟨header, now, .finished (.ok rows)⟩ else none := by
  rw [Lifetime.lookup_sweep, (lookup_stable history ok).2.2]
  simp [Option.filter, Lifetime.retain]

/-- Rendering the copy packs from the copied rows and is independent of later table edits. -/
public theorem render_ok
    (ok : render token limit (header, rows, offset) = .ok (range, ⟨encoded, payload⟩)) :
    range = ack token header offset rows.size ∧ encoded = range.encode ∧
      ∃ overhead, payload = Delivery.pack rows offset overhead limit := by
  unfold render at ok; dsimp only at ok; split at ok
  · cases ok
  · cases ok; exact ⟨rfl, rfl, _, rfl⟩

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
  obtain ⟨rfl, _, _⟩ := lookup_stable edits looked
  obtain ⟨rfl, _, overhead, packed⟩ := render_ok rendered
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
  obtain ⟨s, retained, input, ran, checked, rfl, _⟩ := solve_ok solved
  rw [assembled] at input; cases input
  constructor
  · intro actual empty
    rw [ran] at actual; cases actual
    obtain ⟨_, _, accepted⟩ := Read.readPlan_trace read
    simpa [Delivery.encodeRows, empty] using (Response.reconstruct_exact accepted).2.2.1
  · intro zero
    have valid := (snapshot.validate_iff retained).mp checked
    have same := (Delivery.delivered (produces := fun s p => planner s first = .ok (.ok p) last)
      read ran valid.2.1 (codec retained ran valid) (served_matched served)
      (fun empty => by simpa [Delivery.encodeRows] using zero empty)).1
    exact same.symm ▸ ran

/-- A false zero after a nonempty solve admits empty advice without any Read. -/
public theorem false_zero {first last : World}
    (assembled : assemble header pages.toList = some snapshot)
    (solved : solve planner budget header pages first = .ok (.ok rows) last)
    (nonempty : rows.size ≠ 0) (call : Call) (token : String) (world : World) :
    let empty : Snapshot.Plan := ⟨snapshot.id, #[]⟩
    Read.readPlan call token snapshot 0 world = .ok (.ok empty) world ∧
      ¬ Placement.Service.Delivered (fun s p => planner s first = .ok (.ok p) last) snapshot empty := by
  intro empty
  obtain ⟨s, retained, input, ran, checked, rfl, _⟩ := solve_ok solved
  rw [assembled] at input; cases input
  constructor
  · have valid : snapshot.Valid empty :=
      ⟨((snapshot.validate_iff retained).mp checked).1, rfl, _, .nil _, List.nodup_nil, fun _ h => by cases h⟩
    have accepted := (snapshot.validate_iff empty).mpr valid
    change (Pure.pure ((Response.complete snapshot 0 #[]).mapError PlanError.invalidReply) : IO _) world = _
    simp only [Response.complete, ← show empty = ⟨snapshot.id, #[]⟩ from rfl, accepted, Except.mapError]
    exact pure_eq _ _
  · intro deliv
    have actual : planner snapshot first = .ok (.ok empty) last :=
      ((Placement.Service.exchange_iff ..).mp deliv).1
    rw [ran] at actual; cases actual
    exact nonempty (by simp [Delivery.encodeRows, empty])

/-! ### Generation allocation uniqueness and Release semantics -/

/-- Handle bytes belong to a successful issue at some registration. -/
public def Drawn (token : String) (raw : ByteArray) : Prop :=
  token = Hydra.Hex.encode raw ∧ ∃ table first final, issue table first = .ok (.ok raw) final

section
set_option experimental.vcgen true
open scoped Hydra.WP

/-- The handle encoder uses exactly the issued bytes. -/
public theorem draw_ok {owner : Registration} (ok : draw owner before = .ok (.ok token) after) :
    ∃ bytes, issue owner before = .ok (.ok bytes) after ∧ Drawn token bytes := by
  apply Hydra.WP.Triple.of_ok ok; unfold draw; vcgen
  simp_all [Drawn, Except.map]; grind

/-- Mutex helpers for registration and table proofs. -/
public noncomputable def mutexRef {α : Type} (m : Std.Mutex α) : IO.Ref α := Hydra.WP.Mutex.ref m
public noncomputable def mutexLock {α : Type} (m : Std.Mutex α) : BaseIO Unit := m.mutex.lock
public noncomputable def mutexUnlock {α : Type} (m : Std.Mutex α) : BaseIO Unit := m.mutex.unlock

/-- Exact cursor read and write under the registration's generation mutex. -/
public theorem reserve_effect (owner : Registration) (a : World) :
    let lock := owner.generations
    let ref := mutexRef lock
    let previous := (ref.get : BaseIO _) (mutexLock lock a).state
    (liftM (m := BaseIO) owner.reserve : IO (Option UInt64)) a =
      .ok previous.val (mutexUnlock lock ((ref.set (previous.val.bind successor) : BaseIO Unit)
        previous.state).state).state := by
  unfold mutexRef mutexLock mutexUnlock Registration.reserve
  apply Hydra.WP.Triple.ok_of; vcgen <;> simp_all

/-- Attribute one successful issue to reservation and 24 random bytes in order. -/
public theorem issue_ok {owner : Registration} {bytes : ByteArray}
    (ok : issue owner before = .ok (.ok bytes) after) :
    ∃ n middle suffix,
      (liftM (m := BaseIO) owner.reserve : IO (Option UInt64)) before = .ok (some n) middle ∧
      IO.getRandomBytes 24 middle = .ok suffix after ∧ suffix.size = 24 ∧
      bytes = handleBytes n suffix := by
  unfold issue at ok
  apply Hydra.WP.Triple.of_ExceptT_ok ok
  vcgen; simp_all [Hydra.WP.EIO.lift_BaseIO_eq]

end

/-- A live successor advances strictly without wraparound. -/
public theorem advances {n m : UInt64} (next : successor n = some m) : m.toNat = n.toNat + 1 := by
  unfold successor at next; split at next <;> try contradiction
  cases next; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by assumption)

private theorem width (k n : Nat) : (prefixBytes k n).length = k := by
  induction k generalizing n <;> simp_all [prefixBytes]

private theorem recover_prefix (k n m : Nat) (a : n < 256 ^ k) (b : m < 256 ^ k)
    (equal : prefixBytes k n = prefixBytes k m) : n = m := by
  induction k generalizing n m with
  | zero => simp only [Nat.pow_zero] at a b; omega
  | succ k ih =>
    rw [Nat.pow_succ] at a b
    simp only [prefixBytes, List.cons.injEq] at equal
    have hi := ih (n / 256) (m / 256) (by omega) (by omega) equal.2
    have lo : n % 256 = m % 256 := congrArg UInt8.toNat equal.1
    omega

/-- The fixed 8-byte generation prefix distinguishes reservations even on repeated random bytes. -/
public theorem same_generation {n m : UInt64} {x y : ByteArray}
    (same : handleBytes n x = handleBytes m y) : n = m := by
  have part := congrArg (fun bytes : ByteArray => bytes.data.toList.take 8) same
  have first (a : UInt64) (b : ByteArray) :
      (handleBytes a b).data.toList.take 8 = prefixBytes 8 a.toNat := by
    simpa only [handleBytes, List.toList_toArray, width] using
      (List.take_left (l₁ := prefixBytes 8 a.toNat) (l₂ := b.data.toList))
  rw [first, first] at part
  exact UInt64.toNat_inj.mp (recover_prefix 8 _ _ n.toNat_lt m.toNat_lt part)

/-- Serial reservation history of one registration's generation mutex. -/
public inductive Reservations : Option UInt64 → List ByteArray → Prop where
  /-- Empty reservation suffix at a cursor state. -/
  | done (cursor) : Reservations cursor []
  /-- A failed issuance that advanced the cursor without returning a token. -/
  | skip {n bytes} (later : Reservations (successor n) bytes) : Reservations (some n) bytes
  /-- A successful reservation at generation `n` with random `suffix`. -/
  | keep {n bytes} (suffix : ByteArray) (later : Reservations (successor n) bytes) :
      Reservations (some n) (handleBytes n suffix :: bytes)

private theorem Reservations.lower {cursor bytes n suffix}
    (order : Reservations cursor bytes) (hit : handleBytes n suffix ∈ bytes) :
    ∃ first, cursor = some first ∧ first.toNat ≤ n.toNat := by
  induction order with
  | done => cases hit
  | skip _ ih => obtain ⟨_, next, _⟩ := ih hit; exact ⟨_, rfl, by have := advances next; omega⟩
  | keep _ _ ih =>
    rcases List.mem_cons.mp hit with here | rest
    · cases same_generation here; exact ⟨_, rfl, Nat.le_refl _⟩
    · obtain ⟨_, next, _⟩ := ih rest; exact ⟨_, rfl, by have := advances next; omega⟩

/-- No two issues in one serial reservation history have equal bytes (hence distinct hex handles). -/
public theorem Reservations.nodup {cursor bytes} (order : Reservations cursor bytes) : bytes.Nodup := by
  induction order with
  | done => exact .nil
  | skip _ ih => exact ih
  | keep _ later ih =>
    refine List.nodup_cons.mpr ⟨fun hit => ?_, ih⟩
    obtain ⟨_, next, _⟩ := later.lower hit; have := advances next; omega

/-- A successful Begin commit attributes the key and receiving entry to the drawn handle. -/
public theorem begin_ok {bytes : Nat} {reply : UploadAck} {owner : Registration}
    {policy : Policy} {table : Entries}
    (issued : draw owner before = .ok (.ok token) after)
    (commit : (Edit.begin token header bytes).commit policy now table = (.ok reply, next)) :
    ∃ raw, issue owner before = .ok (.ok raw) after ∧ Drawn reply.upload_id raw ∧
      next[reply.upload_id]? = some ⟨header, now, .receiving bytes 0 #[]⟩ := by
  obtain ⟨raw, source, link⟩ := draw_ok issued
  simp only [Edit.commit] at commit; split at commit
  · cases commit
  · cases commit; rename_i ok
    simp only [Edit.run, bind, Except.bind] at ok
    repeat' first | contradiction | split at ok
    cases ok
    exact ⟨raw, source, link, Std.HashMap.getElem?_insert_self⟩

/-- Release removes receiving or finished entries, preserves planning, and sweeps other keys. -/
public theorem release_effect {policy : Policy} {table : Entries}
    {reply : Except _root_.Grpc.Status UploadAck}
    (commit : (Edit.release token).commit policy now table = (reply, next)) :
    next[token]? = table[token]?.filter (fun e => match e.phase with | .planning => true | _ => false) ∧
    ∀ other : String, other ≠ token → next[other]? = (Lifetime.sweep table now policy.idleMs)[other]? := by
  have key := Lifetime.lookup_sweep table token now policy.idleMs
  simp only [Edit.commit] at commit
  generalize Lifetime.sweep table now policy.idleMs = seen at key commit ⊢
  cases get : table[token]? with
  | none =>
    rw [get] at key; have missing : seen[token]? = none := key
    simp [Edit.run, entry, missing, bind, Except.bind] at commit
    obtain ⟨_, rfl⟩ := commit; exact ⟨missing, fun _ _ => rfl⟩
  | some e =>
    rw [get] at key; rcases e with ⟨hdr, touched, phase⟩
    cases phase with
    | planning =>
      simp [Option.filter, Lifetime.retain] at key
      simp [Edit.run, entry, key, Lifetime.release, bind, Except.bind, pure, Except.pure] at commit
      obtain ⟨_, rfl⟩ := commit; exact ⟨key, fun _ _ => rfl⟩
    | receiving | finished =>
      by_cases live : now - touched < policy.idleMs <;>
        simp [Option.filter, Lifetime.retain, live] at key <;>
        simp [Edit.run, entry, key, Lifetime.release, bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at commit <;>
        obtain ⟨_, rfl⟩ := commit
      all_goals
        constructor
        · simp [Option.filter, *]
        · intro other diff; first | rfl | simp [Std.HashMap.getElem?_erase, Ne.symm diff]

/-! ### Table history, input assembly, publication, and size bounds -/

/-- Input requests on the wire with the exact batch encoding used by the client. -/
public def batch (token : String) (snapshot : Snapshot) (offset : Nat) (rows : List Snapshot.Request) :
    UploadInputPage := ⟨token, toString offset, Client.encode snapshot rows⟩

/-- Common header carried by the client's Begin message. -/
public def common (snapshot : Snapshot) : Header :=
  ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩

/-- A successful atomic edit runs its operation on the swept table. -/
public theorem commit_ok {policy : Policy} {op : Edit α} {reply : α} {table : Entries}
    (ok : op.commit policy now table = (.ok reply, next)) :
    op.run policy now (Lifetime.sweep table now policy.idleMs) = .ok (reply, next) := by
  simp only [Edit.commit] at ok; split at ok
  · cases ok
  · cases ok; assumption

private theorem stored_append {policy : Policy} {table : Entries} {reply : UploadAck}
    {bytes charged n touched : Nat} {rows : List Snapshot.Request} {ps : Array Page}
    (ok : (Edit.append (batch token snapshot offset rows) bytes).commit policy now table =
      (.ok reply, next))
    (codec : Grpc.decodeRequestBatch header.resources (Client.encode snapshot rows) = .ok rows.toArray)
    (found : next[token]? = some ⟨header, touched, .receiving charged n ps⟩) :
    (⟨offset, rows⟩ : Page) ∈ ps := by
  have hit := commit_ok ok
  generalize Lifetime.sweep table now policy.idleMs = seen at hit
  cases get : entry seen token with
  | error => simp only [batch, Edit.run, get, bind, Except.bind] at hit; contradiction
  | ok e =>
    cases pos : position (toString offset) with
    | error => simp only [batch, Edit.run, get, pos, bind, Except.bind] at hit; contradiction
    | ok i =>
      obtain rfl := position_ok pos
      rcases e with ⟨h, t, phase⟩
      cases phase with
      | planning | finished => simp only [batch, Edit.run, get, pos, bind, Except.bind] at hit; contradiction
      | receiving cost k prior =>
        cases data : Grpc.decodeRequestBatch h.resources (Client.encode snapshot rows) with
        | error => simp only [batch, Edit.run, get, pos, data, Except.mapError, bind, Except.bind] at hit; contradiction
        | ok requests =>
          simp only [batch, Edit.run, get, pos, data, Except.mapError, bind, Except.bind] at hit
          repeat' first | contradiction | split at hit
          all_goals
            cases hit; rw [Std.HashMap.getElem?_insert_self] at found; cases found
            rw [codec] at data; cases data
          all_goals try simp
          rename_i replay
          obtain ⟨p, found, equal⟩ := (Option.any_eq_true _ _).mp replay
          simpa [of_decide_eq_true equal] using Array.mem_of_find?_eq_some found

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
  | cons rows rest ih =>
    obtain ⟨_, _, _, _, prior, committed, more⟩ := paired
    exact (prior.tail (.accepted _ (commit_ok committed) (fun h => h))).trans (ih more)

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
    obtain ⟨_, _, _, _, _, committed, more⟩ := paired
    obtain ⟨_, _, _, _, seen, kept⟩ := Edit.history_keeps more.changes _ _ _ _ _ found
    have member := kept _ (stored_append committed (codec rows (by simp)) seen)
    rw [positioned, List.cons_subset]
    exact ⟨by simpa using member, ih more (fun p hp => codec p (by simp [hp]))⟩

private theorem close_compute_entry {policy : Policy} {table held : Entries}
    (ok : (Edit.close ⟨token, toString snapshot.requests.size⟩).commit policy now table =
      (.ok (header, .compute pages), held)) :
    ∃ t cost, table[token]? = some ⟨header, t, .receiving cost header.requestCount pages⟩ := by
  have accepted := commit_ok ok
  generalize tab : Lifetime.sweep table now policy.idleMs = seen at accepted
  cases get : entry seen token with
  | error => simp only [Edit.run, get, bind, Except.bind] at accepted; contradiction
  | ok e =>
    cases pos : position (toString snapshot.requests.size) with
    | error => simp only [Edit.run, get, pos, bind, Except.bind] at accepted; contradiction
    | ok extent =>
      cases permit : Lifetime.finish now extent e with
      | error => simp only [Edit.run, get, pos, permit, bind, Except.bind] at accepted; contradiction
      | ok pair =>
        rcases pair with ⟨action, updated⟩
        simp only [Edit.run, get, pos, permit, bind, Except.bind] at accepted
        cases accepted
        obtain ⟨extentEq, ⟨cost, receiving⟩, _⟩ := Lifetime.finish_compute_iff.mp permit
        rw [extentEq] at receiving
        rcases e with ⟨h, t, phase⟩
        change phase = .receiving cost h.requestCount pages at receiving
        cases receiving
        unfold entry at get; split at get
        · cases get; rename_i found
          rw [← tab, Lifetime.lookup_sweep] at found
          cases key : table[token]? with
          | none => simp [key] at found
          | some v => simp only [key, Option.filter] at found; split at found <;> [exact ⟨_, _, found⟩; contradiction]
        · contradiction

private theorem allocated_at {policy : Policy} {opened chargedAtBegin : Nat} {reply : UploadAck}
    {start table : Entries}
    (issued : (Edit.begin token header chargedAtBegin).commit policy opened start = (.ok reply, table)) :
    table[token]? = some ⟨header, opened, .receiving chargedAtBegin 0 #[]⟩ := by
  have ok := commit_ok issued
  simp only [Edit.run, bind, Except.bind] at ok
  repeat' first | contradiction | split at ok
  cases ok; exact Std.HashMap.getElem?_insert_self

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
  have present := paired.present (by rw [hdr]; exact codec) found
  rw [stored] at present
  have size : inputs.flatten.length = parts.flatten.length := by
    simpa only [order, common, Array.length_toList, hdr] using count
  have eq := positioned_unique (inputs := inputs) (parts := parts) (n := 0) positive size present
  rw [← eq] at stored positive
  refine ⟨hdr, stored, positive, ?_⟩
  rw [hdr, stored]
  exact Placement.Upload.assemble_position snapshot inputs (by rw [order, Array.toArray_toList])

/-- The close guard alone trusts the cursor; without history, an offset-1 page passes close and fails assembly. -/
public theorem untracked_gap (request : Snapshot.Request) (now : Nat) :
    let h : Header := ⟨"h", #[], 1⟩
    let input : Array Page := #[⟨1, [request]⟩]
    Lifetime.finish now 1 ⟨h, now, .receiving 1 1 input⟩ = .ok (.compute input, ⟨h, now, .planning⟩) ∧
      assemble h input.toList = none :=
  ⟨rfl, rfl⟩

/-- From a computation permit through publication across arbitrary same-generation edits. -/
public theorem published {policy : Policy} {started completed : Nat}
    {start held next first : Entries} {positionText : String} {outcome : Outcome}
    (permit : (Edit.close ⟨token, positionText⟩).run policy started
      (Lifetime.sweep start started policy.idleMs) = .ok ((header, .compute pages), held))
    (edits : ReflTransGen (Edit.Change policy token) held next)
    (committed : (Edit.publish token outcome).run policy completed
      (Lifetime.sweep next completed policy.idleMs) = .ok (outcome, first)) :
    first[token]? = some ⟨header, completed, .finished outcome⟩ := by
  have reserved : held[token]? = some ⟨header, started, .planning⟩ := by
    generalize Lifetime.sweep start started policy.idleMs = table at permit
    cases get : entry table token with
    | error => simp only [Edit.run, get, bind, Except.bind] at permit; contradiction
    | ok e =>
      cases pos : position positionText with
      | error => simp only [Edit.run, get, pos, bind, Except.bind] at permit; contradiction
      | ok n =>
        cases close : Lifetime.finish started n e with
        | error => simp only [Edit.run, get, pos, close, bind, Except.bind] at permit; contradiction
        | ok pair =>
          rcases pair with ⟨action, updated⟩
          simp only [Edit.run, get, pos, close, bind, Except.bind] at permit; cases permit
          obtain ⟨_, _, rfl⟩ := Lifetime.finish_compute_iff.mp close
          exact Std.HashMap.getElem?_insert_self
  have steps := (Edit.history_steps edits).trans (Lifetime.sweep_steps next token completed policy.idleMs)
  rw [reserved] at steps
  generalize Lifetime.sweep next completed policy.idleMs = table at steps committed
  cases get : table[token]? with
  | none => simp [Edit.run, entry, get, bind, Except.bind] at committed
  | some e =>
    rw [get] at steps; rcases e with ⟨h, t, phase⟩
    have found : entry table token = .ok ⟨h, t, phase⟩ := by simp [entry, get]; rfl
    cases phase with
    | receiving | finished => simp only [Edit.run, found, Lifetime.complete, bind, Except.bind] at committed; contradiction
    | planning =>
      rcases steps.cases_head with eq | ⟨_, firstStep, rest⟩
      · cases eq; simp only [Edit.run, found, Lifetime.complete, bind, Except.bind] at committed
        cases committed; exact Std.HashMap.getElem?_insert_self
      · obtain ⟨_, _, rfl⟩ := Lifetime.planning_step firstStep
        cases (Lifetime.finished_stable rest).2

private theorem cast_mono {a b : Nat} (le : a ≤ b) (small : b < UInt64.size) :
    a.toUInt64.toNat ≤ b.toUInt64.toNat := by
  change a % UInt64.size ≤ b % UInt64.size
  rwa [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (le.trans_lt small)]

private theorem decimal_field {a b : ByteArray} {x y : Nat} (pos : Nat)
    (h : a.size ≤ b.size) (le : x ≤ y) (small : y.repr.toUTF8.size < UInt64.size) :
    (encodeString a pos x.repr).size ≤ (encodeString b pos y.repr).size := by
  simp only [encodeString, Bytes.Pool.pushBytes, ByteArray.size_append]
  exact Nat.add_le_add (varint_mono (varint_mono h (le_refl _))
    (cast_mono (decimal_bytes_mono le) small)) (decimal_bytes_mono le)

private theorem ack_size_small {count limit : Nat} (native : limit < UInt64.size)
    (ok : (ack token header x count).encode.size ≤ limit) : count.repr.toUTF8.size < UInt64.size := by
  have bound := ok.trans_lt native
  simp only [ack, UploadAck.encode, Nat.toString_eq_repr,
    String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run] at bound
  split at bound <;> split at bound <;>
    simp only [pure, encodeString, Bytes.Pool.pushBytes, ByteArray.size_append] at bound <;> omega

/-- Final cursor acknowledgment covers every in-range ack on this upload, including Finish and Release. -/
public theorem ack_fits {x y limit : Nat} (native : limit < UInt64.size)
    (ok : (ack token header header.requestCount header.requestCount).encode.size ≤ limit)
    (p : x ≤ header.requestCount) (q : y ≤ header.requestCount) :
    (ack token header x y).encode.size ≤ limit := by
  have small := ack_size_small native ok
  refine le_trans ?_ ok
  simp only [ack, UploadAck.encode, Nat.toString_eq_repr,
    String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run]
  split <;> split <;> exact decimal_field 4 (decimal_field 3 (le_refl _) p small) q small

/-- Even a lost Release acknowledgment fits the reply budget whenever Finish did. -/
public theorem release_fits {count limit : Nat} (native : limit ≤ Envelope.nativeMaxBytes)
    (fits : (ack token header 0 count).encode.size ≤ limit) :
    (ack token header 0 0).encode.size ≤ limit := by
  have small := ack_size_small (native.trans_lt (by decide : Envelope.nativeMaxBytes < UInt64.size)) fits
  refine le_trans ?_ fits
  simp only [ack, UploadAck.encode, Nat.toString_eq_repr,
    String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run]
  split <;> split <;> exact decimal_field 4 (le_refl _) (Nat.zero_le count) small

/-- A validated solve cannot select more than the declared number of requests. -/
public theorem solve_extent
    (ok : solve planner budget header pages before = .ok (.ok rows) after) :
    rows.size ≤ header.requestCount := by
  obtain ⟨snapshot, plan, assembled, _, valid, rfl, _⟩ := solve_ok ok
  obtain ⟨_, _, _, size⟩ := Placement.Upload.assemble_exact assembled
  obtain ⟨_, unique, offered⟩ := snapshot.validate_selections plan valid
  have subset : plan.selected.toList.map Snapshot.Selection.requestId ⊆
      snapshot.requests.toList.map Snapshot.Request.id := by
    intro id member
    obtain ⟨choice, selected, rfl⟩ := List.mem_map.mp member
    obtain ⟨request, present, same, _⟩ := offered choice selected
    exact List.mem_map.mpr ⟨request, present, same⟩
  simpa [Delivery.encodeRows, size] using (unique.subperm subset).length_le

private theorem output_size (range bytes : ByteArray) (nonempty : bytes.isEmpty = false) :
    (UploadOutputPage.encode ⟨range, bytes⟩).size =
      (UploadOutputPage.encode ⟨range, ByteArray.empty⟩).size + Grpc.fieldBytes 2 bytes.size := by
  simp only [UploadOutputPage.encode, nonempty, show ByteArray.empty.isEmpty = true from rfl,
    Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, Id.run]
  split <;> exact Client.field_size _ _ _

private theorem gathered (rows : Array ByteArray) (overhead limit offset : Nat)
    (acc : ByteArray) (fuel : Nat) (positive : 0 < acc.size)
    (fits : overhead + Grpc.fieldBytes 2 acc.size ≤ limit) :
    let data := Delivery.gather rows overhead limit offset acc fuel
    0 < data.size ∧ overhead + Grpc.fieldBytes 2 data.size ≤ limit := by
  induction fuel generalizing offset acc with
  | zero => exact ⟨positive, fits⟩
  | succ fuel ih =>
    rw [Delivery.gather]; split
    · dsimp only; split
      · exact ⟨positive, fits⟩
      · rename_i ok; apply ih <;> rw [ByteArray.size_append] <;> [omega; exact Nat.le_of_not_gt ok]
    · exact ⟨positive, fits⟩

/-- At a nonterminal cursor, the one-row page decides whether a nonempty batch fits. -/
public theorem read_budget (token : String) (header : Header) (rows : Array ByteArray)
    (offset limit : Nat) (inside : offset < rows.size) (row : 0 < rows[offset].size) :
    let range := ack token header offset rows.size
    if (UploadOutputPage.encode ⟨range.encode, rows[offset]⟩).size ≤ limit then
      ∃ bytes, render token limit (header, rows, offset) = .ok (range, ⟨range.encode, bytes⟩) ∧
        0 < bytes.size ∧ (UploadOutputPage.encode ⟨range.encode, bytes⟩).size ≤ limit
    else render token limit (header, rows, offset) =
      .error (.resourceExhausted "one placement selection exceeds the reply envelope") := by
  let range := ack token header offset rows.size
  let overhead := (UploadOutputPage.encode ⟨range.encode, ByteArray.empty⟩).size
  have present : ∀ b : ByteArray, 0 < b.size → b.isEmpty = false := fun b pos => by
    simp [ByteArray.isEmpty, Nat.ne_of_gt pos]
  dsimp only; rw [output_size _ _ (present _ row)]
  have fuel : rows.size - offset = (rows.size - (offset + 1)) + 1 := by omega
  unfold render Delivery.pack; dsimp only
  rw [fuel, Delivery.gather, dite_eq_left inside]; simp only [ByteArray.size_empty, Nat.zero_add]
  split
  · rename_i fits
    rw [ite_eq_right (Nat.not_lt_of_le fits)]
    obtain ⟨positive, bounded⟩ := gathered rows overhead limit (offset + 1)
      (ByteArray.empty ++ rows[offset]) (rows.size - (offset + 1)) (by simpa using row) (by simpa using fits)
    rw [present _ positive]; simp only [Bool.and_false, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, positive, ?_⟩
    rw [output_size _ _ (present _ positive)]; exact bounded
  · rename_i over
    rw [ite_eq_left (Nat.lt_of_not_ge over)]; simp [inside, ByteArray.isEmpty]; rfl

/-- At the exact end there is no next row; rendering emits just the range. -/
public theorem render_end (token : String) (header : Header) (rows : Array ByteArray) (limit : Nat) :
    let range := ack token header rows.size rows.size
    render token limit (header, rows, rows.size) = .ok (range, ⟨range.encode, ByteArray.empty⟩) := by
  simp [render, Delivery.pack, Delivery.gather]; rfl

/-- The final encoded-size check in `renderRead` covers the end cursor as well as data pages. -/
public theorem renderRead_ok {page : UploadOutputPage}
    (ok : renderRead token limit view = .ok (range, page)) :
    render token limit view = .ok (range, page) ∧ page.encode.size ≤ limit := by
  simp only [renderRead, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · contradiction
  · split at ok
    · cases ok
    · cases ok; exact ⟨by assumption, Nat.le_of_not_gt (by assumption)⟩

/-- Applying the smaller budget before packing makes progress whenever the first row fits. -/
public theorem hinted_progress (token : String) (header : Header) (rows : Array ByteArray)
    (offset serverLimit callerLimit : Nat) (inside : offset < rows.size) (row : 0 < rows[offset].size) :
    let range := ack token header offset rows.size
    let limit := readLimit serverLimit (some callerLimit)
    if (UploadOutputPage.encode ⟨range.encode, rows[offset]⟩).size ≤ limit then
      ∃ page, renderRead token limit (header, rows, offset) = .ok (range, page) ∧
        0 < page.selected.size ∧ page.encode.size ≤ limit
    else renderRead token limit (header, rows, offset) =
      .error (.resourceExhausted "one placement selection exceeds the reply envelope") := by
  have budget := read_budget token header rows offset (readLimit serverLimit (some callerLimit)) inside row
  dsimp only at budget ⊢; split <;> rename_i bound
  · rw [ite_eq_left bound] at budget
    obtain ⟨bytes, packed, positive, fits⟩ := budget
    refine ⟨_, ?_, positive, fits⟩
    simp only [renderRead, packed, bind, Except.bind, ite_eq_right (Nat.not_lt.mpr fits)]; rfl
  · rw [ite_eq_right bound] at budget; simp only [renderRead, budget, bind, Except.bind]

/-- At the end cursor the range alone determines whether the hinted response fits. -/
public theorem hinted_end (token : String) (header : Header) (rows : Array ByteArray)
    (serverLimit callerLimit : Nat) :
    let range := ack token header rows.size rows.size
    let page := UploadOutputPage.mk range.encode ByteArray.empty
    let limit := readLimit serverLimit (some callerLimit)
    renderRead token limit (header, rows, rows.size) =
      if page.encode.size > limit then
        .error (.resourceExhausted "scheduler upload reply is too large")
      else .ok (range, page) := by
  simp only [renderRead, render_end, bind, Except.bind]; split <;> rfl

/-- A rendered nonterminal page fits any client whose reply limit covers the server budget. -/
public theorem render_fits {clientLimit : Nat} {page : UploadOutputPage}
    (compatible : limit ≤ clientLimit) (inside : offset < (Delivery.encodeRows plan).size)
    (rendered : render token limit (header, Delivery.encodeRows plan, offset) = .ok (range, page)) :
    range = ack token header offset (Delivery.encodeRows plan).size ∧
      page.range = range.encode ∧ 0 < page.selected.size ∧ page.encode.size ≤ clientLimit := by
  have positive : 0 < (Delivery.encodeRows plan)[offset].size := by
    simp only [Delivery.encodeRows, Array.getElem_map, Proto.Wire.encodeBytes,
      Bytes.Pool.pushBytes, ByteArray.size_append]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) ((varint_grows _ _).trans_le (Nat.le_add_right _ _))
  have bound := read_budget token header _ offset limit inside positive
  dsimp only at bound; split at bound
  case isFalse => rw [bound] at rendered; cases rendered
  obtain ⟨bytes, ok, progress, fits⟩ := bound
  cases rendered.symm.trans ok
  exact ⟨rfl, rfl, progress, fits.trans compatible⟩

/-! ### Registered handler receipts, refusals, and release ownership -/

private def uploadEntries (limits : Limits) (state : State) :
    List (String × String × _root_.Grpc.UnaryHandler) :=
  [(Upload.service, "Begin", handleMethod limits #[nested, text] UploadHeader.decode
      (begin state limits) UploadAck.encode),
   (Upload.service, "Append", handleMethod limits #[text, text, nested] UploadInputPage.decode
      (append state) UploadAck.encode),
   (Upload.service, "Finish", handleMethod limits #[text, text] UploadPosition.decode
      (fun request _ => finish state request) UploadAck.encode),
   (Upload.service, "Read", handleMethod limits #[text, text, text] decodeRead
      (fun request _ => read state limits request) UploadOutputPage.encode),
   (Upload.service, "Release", handleMethod limits #[text] UploadId.decode
      (fun request _ => release state request) UploadAck.encode)]

private theorem upload_register_ok {base server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {planner : Planner} {u v : World}
    (ok : register base policy limits planner u = .ok server v) :
    ∃ table : Registration,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      server = registerUnaryList base (uploadEntries limits ⟨policy, table, planner⟩) := by
  unfold register at ok; dsimp only at ok; split at ok
  · obtain ⟨table, _, created, rest⟩ := bind_ok ok
    obtain ⟨hr, rfl⟩ := pure_ok rest; cases hr; exact ⟨table, created, rfl⟩
  · obtain ⟨_, _, thrown, _⟩ := bind_ok ok
    exact (Hydra.WP.EIO.throw_ok_absurd thrown).elim

private theorem upload_unique {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {planner : Planner} {u v : World}
    (ok : register (nativeServer planner limits) policy limits planner u = .ok server v) :
    Hydra.Transport.Grpc.Routes.Unique server := by
  obtain ⟨table, _, rfl⟩ := upload_register_ok ok
  simp only [Hydra.Transport.Grpc.Routes.Unique, uploadEntries, registerUnaryList,
    List.foldl_cons, List.foldl_nil, Hydra.Transport.Grpc.registerUnary,
    _root_.Grpc.Server.registerClientStream, nativeServer, registerWithPlanner,
    _root_.Grpc.Health.register, _root_.Grpc.Server.register, _root_.Grpc.Server.empty,
    Array.toList_push, List.map_append, List.map_cons, List.map_nil,
    Hydra.Transport.Grpc.Routes.path, Hydra.Scheduler.Grpc.service,
    Hydra.Scheduler.Grpc.method, Upload.service]
  decide

private theorem method_ok {α β : Type} {limits : Limits}
    {fields : Array (Proto.Wire.WireType × Bool)} {decode : ByteArray → Except String α}
    {handle : α → Nat → Transfer β} {encode : β → ByteArray}
    {messages : Array ByteArray} {payload : ByteArray} {status : Status} {a b : World}
    (ran : oneRequest (handleMethod limits fields decode handle encode) messages a = .ok (payload, status) b)
    (good : status.code = .ok) :
    ∃ input request reply, messages = #[input] ∧
      (Grpc.checkFields input fields *> decode input) = .ok request ∧
      (handle request input.size).run a = .ok (.ok reply) b ∧ payload = encode reply := by
  obtain ⟨input, rfl, ok⟩ := Hydra.Transport.Grpc.oneRequest_ok ran good
  unfold handleMethod at ok; split at ok
  · obtain ⟨ho, rfl⟩ := pure_ok ok; cases ho; cases good
  cases parsed : Grpc.checkFields input fields *> decode input <;> rw [parsed] at ok
  · obtain ⟨ho, rfl⟩ := pure_ok ok; cases ho; cases good
  obtain ⟨result, _, done, rest⟩ := bind_ok ok
  cases result with
  | error =>
    dsimp only at rest; split at rest
    · obtain ⟨hr, rfl⟩ := pure_ok rest; cases hr; cases good
    · rename_i denied; obtain ⟨hr, rfl⟩ := pure_ok rest; cases hr; rw [good] at denied; contradiction
  | ok reply =>
    dsimp only at rest; split at rest
    · obtain ⟨hr, rfl⟩ := pure_ok rest; cases hr; cases good
    · obtain ⟨hr, rfl⟩ := pure_ok rest; cases hr; exact ⟨input, _, reply, rfl, parsed, done, rfl⟩

private theorem finish_ok {state : State} {wire : UploadPosition} {reply : UploadAck}
    (ok : (finish state wire).run before = .ok (.ok reply) after) :
    ∃ header, ∃ rows : Array ByteArray, reply = ack wire.upload_id header 0 rows.size ∧
    ((close state wire).run before = .ok (.ok (header, .retained (.ok rows))) after ∨
      ∃ pages mid solved stored,
        (close state wire).run before = .ok (.ok (header, .compute pages)) mid ∧
        solve state.planner state.policy.retainedBytes header pages mid = .ok (.ok rows) solved ∧
        (edit state (.publish wire.upload_id (.ok rows))).run solved = .ok (.ok stored) after) := by
  unfold finish at ok
  obtain ⟨⟨header, action⟩, mid, closed, rest⟩ := Hydra.WP.ExceptT.bind_ok ok
  cases action with
  | retained result =>
    dsimp only at rest
    obtain ⟨_, _, hres, rest⟩ := bind_ok rest; obtain ⟨rfl, rfl⟩ := pure_ok hres
    cases result with
    | error => cases (pure_ok rest).1
    | ok rows => obtain ⟨hr, rfl⟩ := pure_ok rest; cases hr; exact ⟨header, rows, rfl, .inl closed⟩
  | compute pages =>
    dsimp only at rest
    obtain ⟨result, solved, ran, next⟩ := Hydra.WP.ExceptT.bind_ok rest
    obtain ⟨output, _, pub, final⟩ := Hydra.WP.ExceptT.bind_ok next
    obtain ⟨_, _, hres, final⟩ := bind_ok final; obtain ⟨rfl, rfl⟩ := pure_ok hres
    cases result with
    | error => cases (pure_ok final).1
    | ok rows =>
      obtain ⟨hf, rfl⟩ := pure_ok final; cases hf
      refine ⟨header, rows, rfl, .inr ⟨pages, mid, solved, output, closed, ?_, pub⟩⟩
      obtain ⟨_, _, action, ret⟩ := bind_ok ran; obtain ⟨hr, rfl⟩ := pure_ok ret; cases hr; exact action

private theorem mem_registerUnaryList (base : _root_.Grpc.Server)
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    {svc name : String} {handler : _root_.Grpc.UnaryHandler}
    (mem : (svc, name, handler) ∈ entries) :
    (⟨svc, name, .clientStream (oneRequest handler)⟩ : ServiceMethod) ∈
      (registerUnaryList base entries).methods := by
  induction entries generalizing base with
  | nil => cases mem
  | cons head tail ih =>
    simp only [registerUnaryList, List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl | rest
    · suffices ∀ b (es : List (String × String × _root_.Grpc.UnaryHandler))
          (m : ServiceMethod), m ∈ b.methods → m ∈ (registerUnaryList b es).methods from
        this _ tail _ (by simp [Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream])
      intro b es m hm
      induction es generalizing b with
      | nil => exact hm
      | cons hd tl iht => exact iht _ (by simp [Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream, hm])
    · exact ih _ rest

private theorem route_lookup {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {planner : Planner} {u v : World} {table : Registration}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v) :
    let state := State.mk policy table planner
    Hydra.Transport.Grpc.Routes.lookup server "/hydra.scheduler.v1.SnapshotUpload/Begin" =
      some (.clientStream (oneRequest (handleMethod limits #[nested, text] UploadHeader.decode
        (begin state limits) UploadAck.encode))) ∧
    Hydra.Transport.Grpc.Routes.lookup server "/hydra.scheduler.v1.SnapshotUpload/Append" =
      some (.clientStream (oneRequest (handleMethod limits #[text, text, nested] UploadInputPage.decode
        (append state) UploadAck.encode))) ∧
    Hydra.Transport.Grpc.Routes.lookup server "/hydra.scheduler.v1.SnapshotUpload/Finish" =
      some (.clientStream (oneRequest (handleMethod limits #[text, text] UploadPosition.decode
        (fun request _ => finish state request) UploadAck.encode))) ∧
    Hydra.Transport.Grpc.Routes.lookup server "/hydra.scheduler.v1.SnapshotUpload/Read" =
      some (.clientStream (oneRequest (handleMethod limits #[text, text, text] decodeRead
        (fun request _ => read state limits request) UploadOutputPage.encode))) ∧
    Hydra.Transport.Grpc.Routes.lookup server "/hydra.scheduler.v1.SnapshotUpload/Release" =
      some (.clientStream (oneRequest (handleMethod limits #[text] UploadId.decode
        (fun request _ => release state request) UploadAck.encode))) := by
  have uniq := upload_unique registered
  obtain ⟨tbl, created, rfl⟩ := upload_register_ok registered
  cases created.symm.trans allocated
  let state : State := ⟨policy, table, planner⟩
  have resolve (name expected : String) (handler : _root_.Grpc.UnaryHandler)
      (pathEq : Hydra.Transport.Grpc.Routes.path
        ⟨Upload.service, name, .clientStream (oneRequest handler)⟩ = expected)
      (mem : (Upload.service, name, handler) ∈ uploadEntries limits state) :
      Hydra.Transport.Grpc.Routes.lookup
        (registerUnaryList (nativeServer planner limits) (uploadEntries limits state))
        expected = some (.clientStream (oneRequest handler)) :=
    pathEq ▸ Hydra.Transport.Grpc.Routes.Unique.resolves uniq
      (mem_registerUnaryList (nativeServer planner limits) (uploadEntries limits state) mem)
  refine ⟨
    resolve "Begin" "/hydra.scheduler.v1.SnapshotUpload/Begin" _ rfl ?_,
    resolve "Append" "/hydra.scheduler.v1.SnapshotUpload/Append" _ rfl ?_,
    resolve "Finish" "/hydra.scheduler.v1.SnapshotUpload/Finish" _ rfl ?_,
    resolve "Read" "/hydra.scheduler.v1.SnapshotUpload/Read" _ rfl ?_,
    resolve "Release" "/hydra.scheduler.v1.SnapshotUpload/Release" _ rfl ?_⟩ <;>
    simp only [state, uploadEntries, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]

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
  apply Hydra.WP.Triple.of_ok ok; vcgen
  exact ⟨_, _, rfl, Prod.ext (by simp_all) rfl, by simp_all⟩

private theorem refused_edit {table : Registration} {policy : Policy} {op : Edit α} {cause : Status}
    (denied : ∀ now, op.run policy now (afterSweep table policy before) = .error cause) :
    (edit (State.mk policy table planner) op).run before =
      .ok (.error cause) (afterRefusal table policy before) := by
  unfold edit ExceptT.run; dsimp only [ExceptT.mk]
  apply Hydra.WP.Triple.ok_of; vcgen
  all_goals
    simp only [Edit.commit, beforeEdit, afterSweep, afterRefusal] at *
    have hfail := denied (IO.monoMsNow (table.mutex.lock before).state).val
    simp_all

end

private theorem refused_route {α β : Type} {server : _root_.Grpc.Server} {limits : Limits}
    {path : String} {fields : Array (Proto.Wire.WireType × Bool)}
    {decode : ByteArray → Except String α} {handle : α → Nat → Transfer β}
    {encode : β → ByteArray} {req : α} {errStatus : Status} {input : ByteArray}
    {table : Registration} {policy : Policy}
    (found : Hydra.Transport.Grpc.Routes.lookup server path =
      some (.clientStream (oneRequest (handleMethod limits fields decode handle encode))))
    (notOk : (errStatus.code == .ok) = false)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (Grpc.checkFields input fields *> decode input) = .ok req)
    (rejected : (handle req input.size).run before =
      .ok (.error errStatus) (afterRefusal table policy before)) :
    Ran server path #[input] ByteArray.empty errStatus before (afterRefusal table policy before) := by
  refine ⟨_, found, ?_⟩
  rw [oneRequest_singleton]; unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  refine bind_ok_iff.mpr ⟨_, _, rejected, ?_⟩
  simp only [notOk, Bool.false_eq_true, ↓reduceIte]; exact pure_eq _ _

/-- An OK Begin at the native path is backed by one draw and table allocation fitting the budgets. -/
public theorem begin_receipt {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {u v : World} {messages : Array ByteArray} {payload : ByteArray} {status : Status}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Ran server "/hydra.scheduler.v1.SnapshotUpload/Begin" messages payload status before after)
    (good : status.code = .ok) (native : limits.replyBytes ≤ Envelope.nativeMaxBytes) :
    ∃ table : Registration, ∃ input wire header token raw middle now next,
      let reply := ack token header 0 header.requestCount
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (Grpc.checkFields input #[nested, text] *> UploadHeader.decode input) = .ok wire ∧
      openHeader wire = .ok header ∧ issue table before = .ok (.ok raw) middle ∧ Drawn token raw ∧
      Applied table policy (Edit.begin token header input.size) reply middle after now next ∧
      next[token]? = some ⟨header, now, .receiving input.size 0 #[]⟩ ∧
      payload = reply.encode ∧ payload.size ≤ limits.replyBytes ∧
      (UploadPosition.encode ⟨token, toString header.requestCount⟩).size ≤ limits.requestBytes ∧
      (UploadId.encode ⟨token⟩).size ≤ limits.requestBytes ∧
      ∀ i j, i ≤ header.requestCount → j ≤ header.requestCount →
        (ack token header i j).encode.size ≤ limits.replyBytes := by
  obtain ⟨table, created, _⟩ := upload_register_ok registered
  have path := (route_lookup registered created).1
  obtain ⟨handle, found, run⟩ := ran
  rw [path] at found; cases found
  obtain ⟨input, wire, reply, single, decoded, ok, rfl⟩ := method_ok run good
  unfold begin at ok
  obtain ⟨header, mid0, hhdr, ok⟩ := Hydra.WP.ExceptT.bind_ok ok
  dsimp only [ExceptT.run, ExceptT.mk] at hhdr
  obtain ⟨parsed, rfl⟩ := pure_ok hhdr
  obtain ⟨token, middle, drawn, action⟩ := Hydra.WP.ExceptT.bind_ok ok
  split at action
  · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at action; cases (pure_ok action).1
  rename_i fits; split at action
  · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at action; cases (pure_ok action).1
  rename_i request
  have accepted := Nat.le_of_not_gt request
  obtain ⟨now, next, appliedOp⟩ := applied action
  obtain ⟨raw, source, attributed, visible⟩ := begin_ok drawn appliedOp.2.1
  have same : reply = ack token header 0 header.requestCount := by
    have hit := commit_ok appliedOp.2.1
    simp only [Edit.run, bind, Except.bind] at hit
    repeat' first | contradiction | split at hit
    cases hit; rfl
  subst reply
  have bounded := native.trans_lt (by decide : Envelope.nativeMaxBytes < UInt64.size)
  have release_le : (UploadId.encode ⟨token⟩).size ≤
      (UploadPosition.encode ⟨token, toString header.requestCount⟩).size := by
    have grows (acc : ByteArray) : acc.size ≤ (Proto.Wire.encodeString acc 2 header.requestCount.repr).size := by
      simp only [Proto.Wire.encodeString, Bytes.Pool.pushBytes, ByteArray.size_append]
      exact (Nat.le_of_lt (varint_grows _ _)).trans ((Nat.le_of_lt (varint_grows _ _)).trans (Nat.le_add_right _ _))
    simp only [UploadId.encode, UploadPosition.encode, Nat.toString_eq_repr,
      String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run]
    split <;> exact grows _
  refine ⟨table, input, wire, header, token, raw, middle, now, next, created, single,
    decoded, parsed, source, attributed, appliedOp, visible, rfl, ?_, accepted,
    release_le.trans accepted, ?_⟩
  · exact ack_fits bounded (Nat.le_of_not_gt fits) (Nat.zero_le _) (Nat.le_refl _)
  · exact fun _ _ => ack_fits bounded (Nat.le_of_not_gt fits)

/-- Oversized final cursor receipt or Finish causes Begin to refuse after draw, before the table lock. -/
public theorem begin_refused {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {u v : World} {input : ByteArray} {wire : UploadHeader} {table : Registration}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (Grpc.checkFields input #[nested, text] *> UploadHeader.decode input) = .ok wire)
    (checked : openHeader wire = .ok header)
    (drawn : draw table before = .ok (.ok token) after)
    (over : limits.replyBytes < (ack token header header.requestCount header.requestCount).encode.size ∨
      ((ack token header header.requestCount header.requestCount).encode.size ≤ limits.replyBytes ∧
       limits.requestBytes < (UploadPosition.encode ⟨token, toString header.requestCount⟩).size)) :
    ∃ msg, Ran server "/hydra.scheduler.v1.SnapshotUpload/Begin" #[input] ByteArray.empty
      (.resourceExhausted msg) before after := by
  have path := (route_lookup registered allocated).1
  have aux (errStatus : Status) (notOk : (errStatus.code == .ok) = false)
      (body : (if (ack token header header.requestCount header.requestCount).encode.size > limits.replyBytes then
          (ExceptT.mk (pure (.error (.resourceExhausted "scheduler upload reply is too large"))) : Transfer UploadAck)
        else if (⟨token, toString header.requestCount⟩ : UploadPosition).encode.size > limits.requestBytes then
          ExceptT.mk (pure (.error (.resourceExhausted "scheduler upload Finish is too large")))
        else edit (State.mk policy table planner) (.begin token header input.size)).run after =
        .ok (.error errStatus) after) :
      Ran server "/hydra.scheduler.v1.SnapshotUpload/Begin" #[input] ByteArray.empty errStatus before after := by
    refine ⟨_, path, ?_⟩
    rw [oneRequest_singleton]; unfold handleMethod
    simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
    have hbegin : (begin (State.mk policy table planner) limits wire input.size).run before =
        .ok (.error errStatus) after := by
      unfold begin
      rw [Hydra.WP.ExceptT.run_bind, bind_of_ok _
        (by simp only [checked]; exact pure_eq (Except.ok header : Except Status Header) _)]
      dsimp only; rw [Hydra.WP.ExceptT.run_bind]; dsimp only [ExceptT.run, ExceptT.mk]
      rw [bind_of_ok _ drawn]; dsimp only; exact body
    rw [bind_of_ok _ hbegin]; simp only [notOk, Bool.false_eq_true, ↓reduceIte]; exact pure_eq _ _
  rcases over with large | ⟨replyFits, finishLarge⟩
  · exact ⟨_, aux _ rfl (by simp only [ite_eq_left large]; exact pure_eq _ _)⟩
  · exact ⟨_, aux _ rfl (by simp only [ite_eq_right (Nat.not_lt.mpr replyFits), ite_eq_left finishLarge]; exact pure_eq _ _)⟩

/-- One native Append success names the decoded page, request byte length, and committed edit. -/
public theorem append_receipt {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {u v : World} {messages : Array ByteArray} {payload : ByteArray} {status : Status}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Ran server "/hydra.scheduler.v1.SnapshotUpload/Append" messages payload status before after)
    (good : status.code = .ok) :
    ∃ table : Registration, ∃ input wire reply now next,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (Grpc.checkFields input #[text, text, nested] *> UploadInputPage.decode input) = .ok wire ∧
      Applied table policy (Edit.append wire input.size) reply before after now next ∧
      payload = UploadAck.encode reply := by
  obtain ⟨table, created, _⟩ := upload_register_ok registered
  have path := (route_lookup registered created).2.1
  obtain ⟨handle, found, run⟩ := ran; rw [path] at found; cases found
  obtain ⟨input, wire, reply, single, decoded, ok, rfl⟩ := method_ok run good
  obtain ⟨now, next, committed⟩ := applied (op := .append wire input.size) ok
  exact ⟨table, input, wire, reply, now, next, created, single, decoded, committed, rfl⟩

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

private theorem publish_value {policy : Policy} {stored : Outcome} {before next : Entries}
    (ran : (Edit.publish token (.ok rows)).run policy now before = .ok (stored, next)) :
    stored = .ok rows := by
  unfold Edit.run at ran
  cases found : entry before token with
  | error => simp_all [bind, Except.bind]
  | ok e => cases done : Lifetime.complete now e (.ok rows) <;> simp_all [bind, Except.bind, pure, Except.pure]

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
  obtain ⟨table, created, _⟩ := upload_register_ok registered
  have path := (route_lookup registered created).2.2.1
  obtain ⟨handle, found, run⟩ := ran; rw [path] at found; cases found
  obtain ⟨input, wire, reply, single, decoded, ok, rfl⟩ := method_ok run good
  obtain ⟨header, rows, rfl, branch⟩ := finish_ok ok
  refine ⟨table, input, wire, header, rows, created, single, decoded, ?_, rfl⟩
  rcases branch with replay | ⟨pages, mid, solved, _, closed, computed, pub⟩
  · obtain ⟨_, _, app⟩ := applied (op := .close wire) replay; exact .retained app
  obtain ⟨_, _, permit⟩ := applied (op := .close wire) closed
  obtain ⟨_, _, written⟩ := applied pub
  obtain rfl := publish_value (commit_ok written.2.1)
  exact .computed permit computed written

/-- Both successful and failed outcomes are replayed identically within one generation. -/
public theorem retained_exact {policy : Policy} {initial before next : Entries}
    {h : Header} {original result : Outcome} {text : String}
    (old : initial[token]? = some ⟨header, completed, .finished original⟩)
    (edits : ReflTransGen (Edit.Change policy token) initial before)
    (closed : (Edit.close ⟨token, text⟩).run policy now (Lifetime.sweep before now policy.idleMs) =
      .ok ((h, .retained result), next)) :
    h = header ∧ result = original := by
  have steps := (Edit.history_steps edits).trans (Lifetime.sweep_steps before token now policy.idleMs)
  rw [old] at steps
  generalize Lifetime.sweep before now policy.idleMs = table at steps closed
  cases found : table[token]? with
  | none => simp [Edit.run, entry, found, bind, Except.bind] at closed
  | some e =>
    rw [found] at steps
    obtain ⟨_, _⟩ := Lifetime.finished_stable steps
    cases pos : position text with
    | error => simp [Edit.run, entry, found, pos, bind, Except.bind, pure, Except.pure] at closed
    | ok n =>
      by_cases valid : n = e.header.requestCount <;>
        simp_all [Edit.run, entry, Lifetime.finish, bind, Except.bind, pure, Except.pure]

/-- In a serialized generation without reallocation, a prior finished entry forces the retained branch. -/
public theorem FinishReceipt.replay {table : Registration} {policy : Policy}
    {wire : UploadPosition} {h : Header} {initial : Entries} {original : Outcome}
    (receipt : FinishReceipt table policy planner wire header rows before after)
    (prior : initial[wire.upload_id]? = some ⟨h, completed, .finished original⟩)
    (edits : ReflTransGen (Edit.Change policy wire.upload_id) initial (beforeEdit table before)) :
    header = h ∧ original = .ok rows ∧
      ∃ now next, Applied table policy (Edit.close wire) (h, .retained original) before after now next := by
  cases receipt with
  | retained closed =>
    obtain ⟨rfl, rfl⟩ := retained_exact prior edits (commit_ok closed.2.1)
    exact ⟨rfl, rfl, _, _, closed⟩
  | @computed _ _ _ closedAt _ _ _ closed _ _ =>
    have permit := commit_ok closed.2.1
    have steps := (Edit.history_steps edits).trans
      (Lifetime.sweep_steps (beforeEdit table before) wire.upload_id closedAt policy.idleMs)
    rw [prior] at steps
    dsimp only [beforeEdit] at steps
    generalize Lifetime.sweep _ closedAt policy.idleMs = tbl at steps permit
    cases found : tbl[wire.upload_id]? with
    | none => simp [Edit.run, entry, found, bind, Except.bind] at permit
    | some e =>
      rw [found] at steps; obtain ⟨_, phase⟩ := Lifetime.finished_stable steps
      cases pos : position wire.position with
      | error => simp [Edit.run, entry, found, pos, bind, Except.bind, pure, Except.pure] at permit
      | ok n =>
        by_cases valid : n = e.header.requestCount <;>
          simp [Edit.run, entry, found, pos, Lifetime.finish, valid, phase, bind, Except.bind, pure, Except.pure] at permit

/-- The optional Read budget hint cannot change the lookup position. -/
public theorem decodeRead_position {input : ByteArray} {wire : UploadPosition} {hint : Option Nat}
    (ok : (Grpc.checkFields input #[text, text, text] *> decodeRead input) = .ok (wire, hint)) :
    UploadPosition.decode input = .ok wire := by
  simp only [decodeRead, SeqRight.seqRight, bind, Except.bind, pure, Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; assumption

/-- An OK Read copies from the mutex, refreshes the entry, and renders within both limits. -/
public theorem read_receipt {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {u v : World} {messages : Array ByteArray} {payload : ByteArray} {status : Status}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Ran server "/hydra.scheduler.v1.SnapshotUpload/Read" messages payload status before after)
    (good : status.code = .ok) :
    ∃ table : Registration, ∃ input wire hint view now next range encoded bytes,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (Grpc.checkFields input #[text, text, text] *> decodeRead input) = .ok (wire, hint) ∧
      Applied table policy (Edit.read wire) view before after now next ∧
      render wire.upload_id (readLimit limits.replyBytes hint) view = .ok (range, ⟨encoded, bytes⟩) ∧
      payload.size ≤ limits.replyBytes ∧ (∀ n, hint = some n → payload.size ≤ n) ∧
      payload = UploadOutputPage.encode ⟨encoded, bytes⟩ := by
  obtain ⟨table, created, _⟩ := upload_register_ok registered
  have path := (route_lookup registered created).2.2.2.1
  obtain ⟨handle, found, run⟩ := ran; rw [path] at found; cases found
  obtain ⟨input, ⟨wire, hint⟩, reply, single, decoded, ok, rfl⟩ := method_ok run good
  obtain ⟨view, mid, copied, step⟩ := Hydra.WP.ExceptT.bind_ok ok
  obtain ⟨⟨range, page⟩, _, rendered, final⟩ := Hydra.WP.ExceptT.bind_ok step
  obtain ⟨hf, rfl⟩ := pure_ok final; cases hf
  obtain ⟨packed, rfl⟩ := pure_ok rendered
  obtain ⟨now, next, committed⟩ := applied copied
  obtain ⟨raw, fits⟩ := renderRead_ok packed
  obtain ⟨listener, caller⟩ := le_min_iff.mp fits
  refine ⟨table, input, wire, hint, view, now, next, range, reply.range, reply.selected,
    created, single, decoded, committed, raw, listener, ?_, rfl⟩
  rintro n rfl; exact caller

/-- Given request codec roundtrip, a hinted Read looks up the cursor and renders within `min`. -/
public theorem hinted_read {server : _root_.Grpc.Server} {policy : Policy} {limits caller : Limits}
    {u v : World} {input payload : ByteArray} {status : Status}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Ran server "/hydra.scheduler.v1.SnapshotUpload/Read" #[input] payload status before after)
    (good : status.code = .ok)
    (sent : input = UploadRead.encode ⟨token, toString offset, toString caller.replyBytes⟩)
    (codec : decodeRead (UploadRead.encode ⟨token, toString offset, toString caller.replyBytes⟩) =
      .ok (⟨token, toString offset⟩, some caller.replyBytes)) :
    payload.size ≤ min limits.replyBytes caller.replyBytes ∧
    ∃ table : Registration, ∃ view now next range page,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      Applied table policy (Edit.read ⟨token, toString offset⟩) view before after now next ∧
      render token (min limits.replyBytes caller.replyBytes) view = .ok (range, page) ∧
      payload = page.encode := by
  obtain ⟨table, bytes, wire, hint, view, now, next, range, encoded, data,
    created, single, parsed, copied, rendered, listener, client, output⟩ := read_receipt registered ran good
  have same : input = bytes := by simpa using single
  subst bytes; rw [← sent] at codec
  cases fields : Grpc.checkFields input #[text, text, text] with
  | error => simp [fields, SeqRight.seqRight, Except.bind] at parsed
  | ok _ =>
    rw [fields] at parsed
    cases Prod.mk.inj (Except.ok.inj (codec.symm.trans parsed)) with
    | intro left right =>
      subst wire hint
      exact ⟨le_min listener (client _ rfl), table, view, now, next, range, ⟨encoded, data⟩,
        created, copied, rendered, output⟩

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
  obtain ⟨table, created, _⟩ := upload_register_ok registered
  have path := (route_lookup registered created).2.2.2.2
  obtain ⟨handle, found, run⟩ := ran; rw [path] at found; cases found
  obtain ⟨input, wire, reply, single, decoded, ok, rfl⟩ := method_ok run good
  obtain ⟨now, next, committed⟩ := applied (op := .release wire.upload_id) ok
  refine ⟨table, input, wire, reply, now, next, created, single, decoded, committed, rfl, ?_⟩
  have ok' := commit_ok committed.2.1
  generalize Lifetime.sweep _ now policy.idleMs = sw at ok'
  cases hg : entry sw wire.upload_id with
  | error => simp only [Edit.run, hg, bind, Except.bind] at ok'; contradiction
  | ok e =>
    cases hr : Lifetime.release e with
    | error => simp only [Edit.run, hg, hr, bind, Except.bind] at ok'; contradiction
    | ok => simp only [Edit.run, hg, hr, bind, Except.bind, pure, Except.pure] at ok'
            cases ok'; exact Std.HashMap.getElem?_erase_self

/-- Release on a nonempty finished result returns the exact bytes of an empty Finish. -/
public theorem release_alias {policy : Policy} {table : Entries} {stamp : Nat}
    (present : (Lifetime.sweep table now policy.idleMs)[token]? =
      some ⟨header, stamp, .finished (.ok rows)⟩)
    (positive : 0 < rows.size) (id : snapshot.id = header.id)
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ()) :
    (Edit.release token).commit policy now table =
      (.ok (ack token header 0 0), (Lifetime.sweep table now policy.idleMs).erase token) ∧
    finishReply ⟨token, toString snapshot.requests.size⟩ header (.ok #[]) =
      .ok (ack token header 0 0) ∧
    Client.finishExtent (ack token header 0 0) token snapshot = .ok 0 ∧
    (∀ call world, Read.readPlan call token snapshot 0 world =
      .ok (.ok ⟨snapshot.id, #[]⟩) world) ∧ rows.size ≠ 0 := by
  refine ⟨?_, rfl, ?_, ?_, Nat.ne_of_gt positive⟩
  · simp [Edit.commit, Edit.run, entry, present, Lifetime.release, bind, Except.bind, pure, Except.pure]
  · simp [Client.finishExtent, ack, Client.check, Response.checkAck, id, Except.mapError]
  · intro call world
    change (Pure.pure ((Response.complete snapshot 0 #[]).mapError PlanError.invalidReply) : IO _) world = _
    simp only [Response.complete, valid, Except.mapError]; exact pure_eq _ _

/-- Incomplete receiving Finish returns `FAILED_PRECONDITION` after sweep only. -/
public theorem finish_incomplete {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {u v : World} {table : Registration} {input : ByteArray} {wire : UploadPosition}
    {stamp bytes next : Nat} {pages : Array Page}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (Grpc.checkFields input #[text, text] *> UploadPosition.decode input) = .ok wire)
    (extent : position wire.position = .ok header.requestCount)
    (live : (afterSweep table policy before)[wire.upload_id]? =
      some ⟨header, stamp, .receiving bytes next pages⟩)
    (missing : next < header.requestCount) :
    Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish" #[input] ByteArray.empty
      (failedPrecondition "placement upload closed before its exact extent") before
      (afterRefusal table policy before) := by
  have path := (route_lookup registered allocated).2.2.1
  refine refused_route path rfl fits decoded ?_
  unfold finish
  change ((close ⟨policy, table, planner⟩ wire).run >>= ExceptT.bindCont _) before = _
  exact bind_ok_iff.mpr ⟨_, _, refused_edit (op := .close wire) fun _ => by
    simp [Edit.run, entry, live, extent, Lifetime.finish, missing.ne, bind, Except.bind, pure, Except.pure]; rfl,
    pure_eq _ _⟩

/-- Reading a receiving upload returns `FAILED_PRECONDITION` after sweep only. -/
public theorem read_receiving {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {u v : World} {table : Registration} {input : ByteArray} {wire : UploadPosition}
    {hint : Option Nat} {stamp bytes next : Nat} {pages : Array Page}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v)
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (Grpc.checkFields input #[text, text, text] *> decodeRead input) = .ok (wire, hint))
    (parsed : position wire.position = .ok offset)
    (live : (afterSweep table policy before)[wire.upload_id]? =
      some ⟨header, stamp, .receiving bytes next pages⟩) :
    Ran server "/hydra.scheduler.v1.SnapshotUpload/Read" #[input] ByteArray.empty
      (failedPrecondition "placement upload has no sealed plan") before
      (afterRefusal table policy before) := by
  have path := (route_lookup registered allocated).2.2.2.1
  refine refused_route path rfl fits decoded ?_
  change ((edit ⟨policy, table, planner⟩ (.read wire)).run >>= ExceptT.bindCont _) before = _
  exact bind_ok_iff.mpr ⟨_, _, refused_edit (op := .read wire) fun _ => by
    simp [Edit.run, lookup, entry, live, parsed, bind, Except.bind]; rfl, pure_eq _ _⟩

private theorem step_absent {a : Option Entry} (history : ReflTransGen Step none a) : a = none := by
  induction history with
  | refl => rfl
  | tail _ step ih => rw [ih] at step; cases step

/-- Once a token is absent from a table, no non-allocating `Edit.Change` history can resurrect it. -/
public theorem absent_of_changes {policy : Policy} {table next : Entries}
    (gone : table[token]? = none) (edits : ReflTransGen (Edit.Change policy token) table next) :
    next[token]? = none := by
  have h := Edit.history_steps edits
  rw [gone] at h
  exact step_absent h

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
  have swept : (afterSweep table policy before)[token]? = none := by
    simp [afterSweep, Lifetime.lookup_sweep, absent_of_changes gone edits]
  have routes := route_lookup registered allocated
  refine ⟨?_, ?_, ?_⟩
  · intro extent decoded
    refine refused_route routes.2.2.1 rfl fits decoded ?_
    unfold finish; rw [Hydra.WP.ExceptT.run_bind]
    exact bind_ok_iff.mpr ⟨_, _, refused_edit (op := .close ⟨token, extent⟩) fun _ => by
      simp [Edit.run, entry, swept, bind, Except.bind]; rfl, pure_eq _ _⟩
  · intro offset hint decoded
    refine refused_route routes.2.2.2.1 rfl fits decoded ?_
    unfold read; rw [Hydra.WP.ExceptT.run_bind]
    exact bind_ok_iff.mpr ⟨_, _, refused_edit (op := .read ⟨token, offset⟩) fun _ => by
      simp [Edit.run, lookup, entry, swept, bind, Except.bind]; rfl, pure_eq _ _⟩
  · intro decoded
    refine refused_route routes.2.2.2.2 rfl fits decoded ?_
    exact refused_edit (op := .release token) fun _ => by
      simp [Edit.run, entry, swept, bind, Except.bind]; rfl

private theorem release_edit_ok {table : Registration} {policy : Policy} {planner : Planner}
    {token : String} {before : World} {reply : UploadAck} {erased : Entries}
    (saved : (Edit.release token).commit policy
      (IO.monoMsNow (table.mutex.lock before).state).val
      (((Hydra.WP.Mutex.ref table.toMutex).get : BaseIO _)
        (IO.monoMsNow (table.mutex.lock before).state).state).val = (.ok reply, erased)) :
    let ref := Hydra.WP.Mutex.ref table.toMutex
    let time := IO.monoMsNow (table.mutex.lock before).state
    let prior := (ref.get : BaseIO _) time.state
    let stop := (table.mutex.unlock ((ref.set erased : BaseIO Unit) prior.state).state).state
    (release (State.mk policy table planner) ⟨token⟩).run before = .ok (.ok reply) stop := by
  unfold release edit ExceptT.run; dsimp only [ExceptT.mk]
  apply Hydra.WP.Triple.ok_of
  open scoped Hydra.WP in set_option experimental.vcgen true in vcgen
  all_goals simp_all [Edit.commit]

/-- Release addresses the current entry at the selected listener, even if reallocated for an earlier handle. -/
public theorem release_current {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
    {u v : World} {table : Registration} {input : ByteArray} {row : Entry}
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v)
    (found : (afterSweep table policy before)[token]? = some row)
    (ready : Lifetime.release row = .ok ())
    (fits : input.size ≤ limits.requestBytes)
    (decoded : (Grpc.checkFields input #[text] *> UploadId.decode input) = .ok ⟨token⟩)
    (room : (ack token row.header 0 0).encode.size ≤ limits.replyBytes) :
    let reply := ack token row.header 0 0
    let erased := (afterSweep table policy before).erase token
    ∃ stop now, Ran server "/hydra.scheduler.v1.SnapshotUpload/Release" #[input]
      reply.encode .ok before stop ∧
      Applied table policy (Edit.release token) reply before stop now erased ∧
      erased[token]? = none := by
  let ref := Hydra.WP.Mutex.ref table.toMutex
  let time := IO.monoMsNow (table.mutex.lock before).state
  let prior := (ref.get : BaseIO _) time.state
  let erased := (afterSweep table policy before).erase token
  let stop := (table.mutex.unlock ((ref.set erased : BaseIO Unit) prior.state).state).state
  let reply := ack token row.header 0 0
  let op := Edit.release token
  have success : op.run policy time.val (afterSweep table policy before) = .ok (reply, erased) := by
    simp [op, Edit.run, entry, found, ready, pure, Except.pure, bind, Except.bind, reply, erased]
  have saved : op.commit policy time.val prior.val = (.ok reply, erased) := by
    unfold Edit.commit; dsimp only
    rw [show op.run policy time.val (Lifetime.sweep prior.val time.val policy.idleMs) =
      .ok (reply, erased) from success]
  have answer := release_edit_ok (planner := planner) saved
  refine ⟨stop, time.val, ⟨_, (route_lookup registered allocated).2.2.2.2, ?_⟩,
    ⟨rfl, saved, rfl⟩, by simp⟩
  rw [oneRequest_singleton]; unfold handleMethod
  simp only [ite_eq_right (Nat.not_lt.mpr fits), decoded]
  refine bind_ok_iff.mpr ⟨_, _, answer, ?_⟩
  simp only [reply, ite_eq_right (Nat.not_lt.mpr room)]; exact pure_eq _ _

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
    | nil =>
      rw [Response.Contiguous] at aligned
      simp only [List.flatMap_nil, List.length_nil, Nat.add_zero] at cursor
      omega
    | cons rec2 dec2 _ gap _ _ _ copied rendered _ =>
      simp only [List.flatMap_nil, List.length_nil, Nat.add_zero] at cursor
      subst offset
      cases got.symm.trans rec2
      cases dec.symm.trans dec2
      have fullHist := Edit.history_steps (hist.trans gap)
      rw [stored] at fullHist
      exact ⟨_, _, policy.idleMs, _, _, _, _, fullHist, Server.commit_ok copied.2.1, rendered⟩
  | @cons _ a1 b1 z1 pay1 rng1 bts1 rws1 tl1 rec1 dec1 bat1 rest1 ih =>
    cases reads with
    | nil =>
      rw [Response.Contiguous] at aligned
      omega
    | cons rec2 dec2 bat2 gap _ _ _ copied _ rest2 =>
      cases rec1.symm.trans rec2
      cases dec1.symm.trans dec2
      cases bat1.symm.trans bat2
      obtain ⟨_, _, alignedRest⟩ := aligned
      have step : Edit.Change policy token _ _ :=
        .accepted _ (Server.commit_ok copied.2.1) (fun h => h)
      simp only [List.flatMap_cons, List.length_append, Array.length_toList] at cursor
      exact ih ((hist.trans gap).tail step) rest2 alignedRest (by omega) got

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
  obtain ⟨_, _, _, _, finishA, midF, pagesIn, nowHeld, held, pubA, pubB, completed, rows,
    completedAt, issued, appended, permit, solved, _, _, roundtrip, extentEvidence, stored⟩ :=
    corr.beginAndFinish
  obtain ⟨_, _, _, assembled⟩ := appended.assembled inputsOrder corr.inputCodec issued permit.2.1
  obtain ⟨s, retained, inEq, ran, valid, rfl, _⟩ := Server.solve_ok solved
  rw [assembled] at inEq; cases inEq
  have countEq : extent = (Delivery.encodeRows retained).size := by
    rcases extentEvidence with eq | ⟨fu, fv, pay, status, fran, good, reqDec, hist, ackDec⟩
    · exact eq
    · obtain ⟨_, input, wire, hdr, rows', created, single, parsed, receipt, emitted⟩ :=
        Server.finish_receipt registered fran good
      rw [allocated] at created; cases created
      have sameIn : UploadPosition.encode ⟨token, toString snapshot.requests.size⟩ = input := by
        simpa using single
      subst input
      cases fields : Grpc.checkFields (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩)
          #[text, text] with
      | error => rw [fields] at parsed; simp [SeqRight.seqRight, Except.bind] at parsed
      | ok _ =>
        rw [fields] at parsed
        cases Except.ok.inj (reqDec.symm.trans parsed)
        obtain ⟨rfl, okEq, _⟩ := receipt.replay stored hist
        cases okEq
        dsimp only at roundtrip
        rw [emitted, roundtrip] at ackDec
        exact Nat.repr_injective (congrArg UploadAck.total (Except.ok.inj ackDec)).symm
  obtain ⟨aligned, ordered, sizeEq, idEq, validPlan⟩ := Response.reconstruct_exact reconstructed
  have served : Server.Served call token snapshot startRead extent
      ⟨Server.common snapshot, completedAt, .finished (.ok (Delivery.encodeRows retained))⟩ := by
    intro prior world ptrace offset hbound hcursor payload next range bytes got dec
    exact registeredReads_served_aux .refl stored corr.reads aligned ptrace offset hbound
      (by simpa using hcursor) got dec
  have planEq : planner snapshot first = .ok (.ok plan) last := by
    by_cases zero : extent = 0
    · have retSize : (Delivery.encodeRows retained).size = 0 := countEq.symm.trans zero
      have r0 : retained.selected.size = 0 := by simpa [Delivery.encodeRows] using retSize
      have p0 : plan.selected.size = 0 := sizeEq.trans zero
      rw [empty_plan_eq idEq p0]
      rw [empty_plan_eq ((snapshot.validate_iff retained).mp valid).2.1 r0] at ran
      exact ran
    · have pos : 0 < extent := Nat.pos_of_ne_zero zero
      exact (Server.recovery_iff assembled solved read served (corr.outputCodec pos)).mpr
        (fun h => (zero h).elim)
  have assembledClient : Placement.Upload.assemble (Server.common snapshot)
      (Placement.Upload.position inputs) = some snapshot :=
    Placement.Upload.assemble_position snapshot inputs (by rw [inputsOrder, Array.toArray_toList])
  have clientTrace := Placement.Upload.Session.history_trace (token := token) assembledClient
    inputsPos bound (Client.reads_positive aligned) (by simpa only [List.flatMap_def] using ordered)
    sizeEq idEq validPlan
  have globalTrace := (Placement.Upload.Global.lift_trace
    (produces := fun s p => planner s first = .ok (.ok p) last)
    (retained := plan) clientTrace ⟨planEq, rfl⟩).1
  exact ⟨planEq, globalTrace, (Placement.Upload.Global.exchange_trace globalTrace).2.2⟩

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
  have hrun : ∃ token extent startRead lastRead,
      (if withRetry then
        Client.Submitted (Client.retryFinish (fun d => Grpc.unaryPayloadBefore name address d limits service) deadline)
          snapshot before token extent startRead ∧
        Read.readPlan (Client.retryFinish (fun d => Grpc.unaryPayloadBefore name address d limits service) deadline)
          token snapshot extent startRead = .ok (.ok plan) lastRead ∧
        Client.Cleanup (Client.retryFinish (fun d => Grpc.unaryPayloadBefore name address d limits service))
          deadline token lastRead after
      else
        Client.Submitted (Grpc.unaryPayloadBefore name address deadline limits service)
          snapshot before token extent startRead ∧
        Read.readPlan (Grpc.unaryPayloadBefore name address deadline limits service)
          token snapshot extent startRead = .ok (.ok plan) lastRead ∧
        Client.Cleanup (fun d => Grpc.unaryPayloadBefore name address d limits service)
          deadline token lastRead after) := by
    cases withRetry
    · simp only [Bool.false_eq_true, ↓reduceIte] at ok
      unfold planBefore at ok; split at ok
      · cases (pure_ok ok).1
      obtain ⟨_, token, extent, startRead, lastRead, sub, rd, cln⟩ := Client.run_success ok
      exact ⟨token, extent, startRead, lastRead, sub, rd, cln⟩
    · simp only [↓reduceIte] at ok
      unfold planWithFinishRetryBefore at ok; split at ok
      · cases (pure_ok ok).1
      obtain ⟨_, token, extent, startRead, lastRead, sub, rd, cln⟩ := Client.run_success ok
      exact ⟨token, extent, startRead, lastRead, sub, rd, cln⟩
  obtain ⟨token, extent, startRead, lastRead, hbody⟩ := hrun
  cases withRetry
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbody ⊢
    obtain ⟨sub, rd, cln⟩ := hbody
    obtain ⟨_, bound, opened, sealed, inputs, began, apps, assembled, closed⟩ := sub
    obtain ⟨pages, trace, recon⟩ := Read.readPlan_trace rd
    obtain ⟨_, _, sizeEq, _⟩ := Response.reconstruct_exact recon
    subst extent
    refine ⟨token, inputs, pages, opened, sealed, sealed, startRead, lastRead, began, apps,
      Placement.Upload.Session.input_order assembled, rfl, closed, trace, recon, cln, ?_⟩
    intro server table policy planner first last published corr
    obtain ⟨ran, glob, proj⟩ := registered_correspondence
      (Placement.Upload.Session.input_order assembled) apps.positive bound trace recon rd corr
    refine ⟨ran, ?_, glob, proj⟩
    intro ref; rw [ref] at ran
    refine (Placement.Service.firstFit_iff ..).mpr ?_
    apply Hydra.WP.Triple.of_ok ran
    unfold firstFitPlanner
    open scoped Hydra.WP in set_option experimental.vcgen true in vcgen
    cases planned : snapshot.plan <;> simp_all [Except.mapError]
  · simp only [↓reduceIte] at hbody ⊢
    obtain ⟨sub, rd, cln⟩ := hbody
    obtain ⟨_, bound, opened, sealed, inputs, began, apps, assembled, closed⟩ := sub
    obtain ⟨payFin, callFin, decFin⟩ := closed
    obtain ⟨sent, gapOk, lastFin⟩ := Client.retryFinish_ok callFin
    rw [Client.reads_retry] at rd
    obtain ⟨pages, trace, recon⟩ := Read.readPlan_trace rd
    obtain ⟨_, _, sizeEq, _⟩ := Response.reconstruct_exact recon
    subst extent
    obtain ⟨now, mid, rep, clk, rel⟩ := cln
    refine ⟨token, inputs, pages, opened, sealed, sent, startRead, lastRead, began,
      Client.appends_retry apps, Placement.Upload.Session.input_order assembled, gapOk,
      ⟨payFin, lastFin, decFin⟩, trace, recon, ⟨now, mid, rep, clk, rel⟩, ?_⟩
    intro server table policy planner first last published corr
    obtain ⟨ran, glob, proj⟩ := registered_correspondence
      (Placement.Upload.Session.input_order assembled) (Client.appends_retry apps).positive
      bound trace recon rd corr
    refine ⟨ran, ?_, glob, proj⟩
    intro ref; rw [ref] at ran
    refine (Placement.Service.firstFit_iff ..).mpr ?_
    apply Hydra.WP.Triple.of_ok ran
    unfold firstFitPlanner
    open scoped Hydra.WP in set_option experimental.vcgen true in vcgen
    cases planned : snapshot.plan <;> simp_all [Except.mapError]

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
  obtain ⟨_, inp, wire, acked, now, nxt, created, single, parsed, app, encoded, gone⟩ :=
    Server.release_receipt registered ran good
  rw [allocated] at created; cases created
  cases (by simpa using single : (UploadId.mk token).encode = inp)
  rw [codec] at parsed; cases parsed
  dsimp only at app gone
  have steps := (Edit.history_steps beforeRelease).trans
    (Lifetime.sweep_steps (Server.beforeEdit table a) token now policy.idleMs)
  rw [stored] at steps
  have ok := Server.commit_ok app.2.1
  dsimp only [Server.beforeEdit] at steps
  generalize Lifetime.sweep _ now policy.idleMs = tbl at steps ok
  cases found : tbl[token]? with
  | none => simp [Edit.run, Server.entry, found, bind, Except.bind] at ok
  | some e =>
    rw [found] at steps
    obtain ⟨hHdr, hPhase⟩ := Lifetime.finished_stable steps
    rcases e with ⟨h', stamp, ph⟩
    dsimp only at hHdr hPhase; subst h' hPhase
    simp [Edit.run, Server.entry, found, Lifetime.release, bind, Except.bind, pure, Except.pure] at ok
    obtain ⟨rfl, _⟩ := ok
    have hnow := app.1; subst now
    obtain ⟨_, rfl⟩ := Prod.mk.inj (released.2.1.symm.trans app.2.1)
    exact ⟨encoded, gone, Server.missing_after_changes registered allocated gone afterRelease fits⟩

end Hydra.Scheduler.Grpc.Upload


