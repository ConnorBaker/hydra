module

public import HydraPlacementRpcLaws.Grpc.Upload.Association
public import HydraPlacementRpcLaws.Grpc.Upload.Cleanup
import all HydraPlacementRpc.Envelope
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpc.Grpc.Upload
import all HydraPlacementRpcLaws.Grpc.Upload.Association
import all HydraPlacementRpcLaws.Grpc.Upload.Cleanup
import all HydraPlacementRpcLaws.Grpc.Upload.Edits
import all HydraPlacementRpcLaws.Grpc.Upload.History
import all HydraPlacementRpcLaws.Grpc.Upload.Input
import all HydraPlacementRpcLaws.Grpc.Upload.Receipts
import all HydraPlacementRpcLaws.Grpc.Upload.ReceiptSize
import all HydraPlacementRpcLaws.Grpc.Upload.Reconnect
import HydraFoundationProof.WP

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals assumption

private theorem eio_toBaseIO_bind {ε α β : Type} (x : EIO ε α) (k : Except ε α → IO β)
    (u : Hydra.WP.World) :
    (liftM (m := BaseIO) x.toBaseIO >>= k) u =
      match x u with
      | .ok a w => k (.ok a) w
      | .error e w => k (.error e) w := by
  have hlift : ∀ {γ : Type} (b : BaseIO γ) (s : Hydra.WP.World),
      (liftM (m := BaseIO) b : IO γ) s = .ok (b s).val (b s).state := by
    intro γ b s
    apply Hydra.WP.Triple.ok_of
    vcgen
    all_goals (cases hbs : b s; simp_all)
  rw [Hydra.WP.EIO.bind_of_ok k (hlift x.toBaseIO u)]
  cases hx : x u with
  | ok a w => rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr hx]
  | error e w => rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr hx]

end

/-! Identify the Release issued after an upload. The caller discards its
result. Keep the connection selection separate from handler dispatch and
reply delivery, even when Finish and Release return identical bytes. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol
open hydra_scheduler_v1 (UploadId UploadAck UploadPosition)
open Read (World)
open Lifetime (Entries)
open Relation (ReflTransGen)

namespace Server


/-- On the same snapshot and handle, even a lost Release acknowledgment
fits the caller's reply budget if the Finish acknowledgment fitted. -/
public theorem release_fits {token : String} {header : Placement.Upload.Header} {count limit : Nat}
    (native : limit ≤ Envelope.nativeMaxBytes)
    (fits : (ack token header 0 count).encode.size ≤ limit) :
    (ack token header 0 0).encode.size ≤ limit := by
  apply Nat.le_trans _ fits
  have small : count.repr.toUTF8.size < UInt64.size := by
    have bound := fits.trans_lt (native.trans_lt (by decide : Envelope.nativeMaxBytes < UInt64.size))
    simp only [ack, UploadAck.encode, Nat.toString_eq_repr,
      String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run] at bound
    split at bound <;> split at bound <;>
      simp only [pure, Proto.Wire.encodeString, Bytes.Pool.pushBytes, ByteArray.size_append] at bound <;>
      omega
  simp only [ack, UploadAck.encode, Nat.toString_eq_repr,
    String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run]
  split <;> split <;> exact decimal_field 4 (le_refl _) (Nat.zero_le count) small

/-- One cleanup call as observed at the caller, before attributing
any server effect to that connection. -/
public structure ReleaseAttempt where
  /-- Absolute deadline after sampling the cleanup clock. -/
  deadline : Nat
  /-- Exact Release payload. -/
  request : ByteArray
  /-- Caller state at entry to the unary adapter. -/
  sent : World
  /-- Caller state on return, including transport errors. -/
  received : World
  /-- Adapter result discarded by the upload caller. -/
  outcome : Except PlanError ByteArray

/-- Independently observed cleanup attempts, including those with no handler
visit or no response. Index by registration and owned connection. -/
public abbrev ReleaseLog := CallKey → Option ReleaseAttempt

/-- Match the client's cleanup to the selected connection. The log either
records a transport cut without a dispatch record, or a successful handler visit
whose response reached the caller or was lost. Other statuses are outside
this relation. The mutex order is required only for actual dispatch. -/
public def CallLog.CleanupAt (log : CallLog) (attempts : ReleaseLog) (host : Listener) (key : CallKey)
    (deadline : Nat) (token : String) (sent received : World) (outcome : Except PlanError ByteArray)
    (rows : Array ByteArray) (published : World) : Prop :=
  let request := (UploadId.mk token).encode
  attempts key = some ⟨deadline, request, sent, received, outcome⟩ ∧
  log.listener key.registration = some host ∧
  ((log.dispatch key = none ∧ log.returned key = none ∧ ∃ err, outcome = .error (.transport err)) ∨
    ∃ a b payload status,
      log.dispatch key = some ⟨"/hydra.scheduler.v1.SnapshotUpload/Release", request, payload, a, b⟩ ∧
      Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Release" #[request] payload status a b ∧
      status.code = .ok ∧
      (∀ endAt time table,
        (Edit.publish token (.ok rows)).Applied host.table host.policy (.ok rows)
          published endAt time table →
        ReflTransGen (Edit.Change host.policy token) table (beforeEdit host.table a)) ∧
      ((outcome = .ok payload ∧ log.returned key = some ⟨key, payload, sent, received⟩) ∨
        (log.returned key = none ∧ ∃ err, outcome = .error (.transport err))))

variable {log : CallLog} {host : Listener} {registration connection : Nat} {token : String}
  {snapshot : Snapshot} {start stop first last sent received : World} {payload : ByteArray}
  {rows : Array ByteArray} {limit deadline : Nat} {attempts : ReleaseLog}
  {pick : String → ByteArray → Nat} {outcome : Except PlanError ByteArray}

/-- Distinct owned connections for Finish and cleanup. Either there was no
logged dispatch at the selected cleanup key or that invocation removed the exact
published rows, with an explicit distinction between delivery and loss. -/
public def CallLog.CleanupResult (log : CallLog) (host : Listener) (registration connection : Nat)
    (pick : String → ByteArray → Nat) (token : String) (snapshot : Snapshot)
    (rows : Array ByteArray) (start stop sent received : World) (payload : ByteArray)
    (limit : Nat) (outcome : Except PlanError ByteArray) : Prop :=
    let position := (UploadPosition.mk token (toString snapshot.requests.size)).encode
    let finish : CallKey := ⟨registration, pick "Finish" position⟩
    let cleanup : CallKey := ⟨registration, connection⟩
    let release := (ack token (common snapshot) 0 0).encode
    finish ≠ cleanup ∧ log.returned finish = some ⟨finish, payload, start, stop⟩ ∧
    release.size ≤ limit ∧ (rows.size = 0 → payload = release) ∧
    ((log.dispatch cleanup = none ∧ log.returned cleanup = none ∧
      ∃ err, outcome = .error (.transport err)) ∨
      ∃ a b next, log.dispatch cleanup = some
        ⟨"/hydra.scheduler.v1.SnapshotUpload/Release", (UploadId.mk token).encode, release, a, b⟩ ∧
        Removed host token snapshot rows a b next ∧
        ((outcome = .ok release ∧ log.Completed host
          ⟨"/hydra.scheduler.v1.SnapshotUpload/Release", (UploadId.mk token).encode, release, a, b⟩
          cleanup ⟨cleanup, release, sent, received⟩) ∨
          (log.returned cleanup = none ∧ ∃ err, outcome = .error (.transport err))))

/-- Identify the delivered Finish and the cleanup on separate connections.
The successful Release edit removes the producing solve's rows even when
its acknowledgment is lost. A cut without recorded dispatch yields no removal fact. -/
public theorem Computed.cleanup
    (computed : Computed host (log.link host registration pick) token snapshot start stop
      payload first last rows)
    (native : limit ≤ Envelope.nativeMaxBytes)
    (fits : payload.size ≤ limit)
    (codec : (checkFields (UploadId.mk token).encode #[text] *>
      UploadId.decode (UploadId.mk token).encode) = .ok ⟨token⟩)
    (selected : log.CleanupAt attempts host ⟨registration, connection⟩ deadline token sent received
      outcome rows last) :
    log.CleanupResult host registration connection pick token snapshot rows start stop sent received
      payload limit outcome := by
  unfold CallLog.CleanupResult
  intro position finish cleanup release
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, encoded, same, _, _, ⟨_, delivered⟩, _⟩ := computed
  obtain ⟨_, dispatched, returned, chosen, _⟩ := CallLog.completed_iff.mp delivered
  dsimp only at dispatched returned chosen
  rw [chosen] at returned
  have size := release_fits native ((same.trans encoded) ▸ fits)
  obtain ⟨_, listener, missing | committed⟩ := selected
  · refine ⟨?_, returned, size, fun empty => by rw [same, encoded, empty], .inl missing⟩
    intro eq
    have crossed := dispatched.symm.trans (congrArg log.dispatch eq)
    cases crossed.trans missing.1
  obtain ⟨a, b, reply, status, ran, method, good, order, receipt⟩ := committed
  obtain ⟨rfl, next, removed⟩ := computed.removed method good codec order
  refine ⟨?_, returned, size, fun empty => by rw [same, encoded, empty], .inr ⟨a, b, next, ran, removed, ?_⟩⟩
  · intro eq
    have crossed := dispatched.symm.trans (congrArg log.dispatch eq)
    exact (by decide : "/hydra.scheduler.v1.SnapshotUpload/" ++ "Finish" ≠
      "/hydra.scheduler.v1.SnapshotUpload/Release") (congrArg Invocation.path
        (Option.some.inj (crossed.trans ran)))
  rcases receipt with ⟨ok, heard⟩ | lost
  · exact .inl ⟨ok, CallLog.completed_iff.mpr ⟨listener, ran, heard, rfl, rfl, _, method, good⟩⟩
  · exact .inr lost

/-- A response recorded for this cleanup with a foreign registration or
connection rules out the result, even with the exact expected payload. -/
public theorem CallLog.CleanupResult.origin
    (result : log.CleanupResult host registration connection pick token snapshot rows start stop
      sent received payload limit outcome)
    {receipt : Receipt} (observed : log.returned ⟨registration, connection⟩ = some receipt) :
    receipt.origin = ⟨registration, connection⟩ ∧
      receipt.payload = (ack token (common snapshot) 0 0).encode ∧
      outcome = .ok receipt.payload := by
  obtain ⟨_, _, _, _, absent | ⟨_, _, _, _, _, delivered | lost⟩⟩ := result
  · cases observed.symm.trans absent.2.1
  · have recorded := (CallLog.completed_iff.mp delivered.2).2.2.1
    cases Option.some.inj (observed.symm.trans recorded)
    exact ⟨rfl, rfl, delivered.1⟩
  · cases observed.symm.trans lost.1

end Server

namespace Client

open Hydra.Protocol.Placement.Upload
open Hydra.Scheduler.Grpc (callNativeBefore receive)

/-- A discarded transport error came from the owned Release call on these
exact IO states. A local size refusal cannot be mistaken for a cut. -/
public theorem release_transport {name : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits} {token : String} {before after : World}
    {cause : IO.Error}
    (lost : unaryPayloadBefore name address deadline limits service "Release"
      (UploadId.mk token).encode before = .ok (.error (.transport cause)) after) :
    (UploadId.mk token).encode.size ≤ limits.requestBytes ∧
    callNativeBefore name address deadline limits service "Release"
      (UploadId.mk token).encode before = .error cause after := by
  unfold unaryPayloadBefore at lost
  split at lost
  · cases (eio_pure_ok lost).1
  rename_i fits
  refine ⟨Nat.le_of_not_gt fits, ?_⟩
  unfold receive at lost
  simp only [eio_toBaseIO_bind] at lost
  cases h : callNativeBefore name address deadline limits service "Release" (UploadId.mk token).encode before with
  | error =>
    rw [h] at lost
    dsimp only at lost
    obtain ⟨hc, rfl⟩ := eio_pure_ok lost
    cases hc
    rfl
  | ok result =>
    rw [h] at lost
    dsimp only at lost
    cases result with
    | error => cases (eio_pure_ok lost).1
    | ok =>
      simp only at lost
      split at lost <;> try cases (eio_pure_ok lost).1
      split at lost <;> try cases (eio_pure_ok lost).1
      split at lost <;> cases (eio_pure_ok lost).1

/-- Both native upload paths retain the exact cleanup request, time
budget and result after the final Read or an empty Finish. Pair the
successful calls through the delivered Finish and Read pages. An
independent cleanup log then identifies what happened to that solve. -/
public theorem Registered.cleanup {name : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits} {snapshot : Snapshot}
    {plan : Snapshot.Plan} {before after : World} {gap : ByteArray → World → World → Prop}
    (ok : Registered name address deadline limits snapshot plan before after gap)
    (native : limits.replyBytes ≤ Envelope.nativeMaxBytes) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore name address d limits service
    let call := peer deadline
    ∃ token inputs outputs opened sealed sent startRead lastRead reply now middle outcome,
      Acknowledged call "Begin" (header snapshot).encode before
        ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened ∧
      Appends call token snapshot 0 opened inputs sealed ∧
      gap (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed sent ∧
      callNativeBefore name address deadline limits service "Finish"
        (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sent =
          .ok (.ok reply) startRead ∧
      Read.Trace call token snapshot 0 startRead outputs lastRead ∧
      (liftM IO.monoMsNow : IO Nat) lastRead = .ok now middle ∧
      let budget := min deadline (now + 250)
      peer budget "Release" (UploadId.encode ⟨token⟩) middle = .ok outcome after ∧
      (∀ cause, outcome = .error (.transport cause) →
        (UploadId.mk token).encode.size ≤ limits.requestBytes ∧
        callNativeBefore name address budget limits service "Release"
          (UploadId.mk token).encode middle = .error cause after) ∧
      let events := Session.history snapshot token plan.selected.size inputs (outputs.map (·.rows.toList)) plan
      (Session.caller snapshot).MTr .ready events (.done plan) ∧
      ∀ (host : Server.Listener) (log : Server.CallLog) registration pick a,
        let link := log.link host registration pick
        Server.InputDelivery host link call token snapshot inputs before opened (Server.beforeEdit host.table a) →
        Server.Following host link call token snapshot sent startRead reply.message plan.selected.size a →
        (∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
          (encode snapshot part) = .ok part.toArray) →
        (∀ first last rows,
          Server.Computed host link token snapshot sent startRead reply.message first last rows →
          let response := Server.ack token (Server.common snapshot) 0 rows.size
          decodeAck response.encode = .ok response) →
        (0 < plan.selected.size → ∀ first last candidate,
          host.planner snapshot first = .ok (.ok candidate) last →
          snapshot.Valid candidate → Delivery.Codec snapshot candidate) →
        ∃ first last,
          Server.Computed host link token snapshot sent startRead reply.message first last
            (Delivery.encodeRows plan) ∧
          host.planner snapshot first = .ok (.ok plan) last ∧
          (Global.service (fun s p => host.planner s first = .ok (.ok p) last) snapshot plan).MTr
            .ready events (.done plan) ∧ Global.Projects snapshot events ∧
          ∀ attempts connection,
            (checkFields (UploadId.mk token).encode #[text] *>
              UploadId.decode (UploadId.mk token).encode) = .ok ⟨token⟩ →
            log.CleanupAt attempts host ⟨registration, connection⟩ budget token middle after outcome
              (Delivery.encodeRows plan) last →
            attempts ⟨registration, connection⟩ =
              some ⟨budget, (UploadId.mk token).encode, middle, after, outcome⟩ ∧
            log.CleanupResult host registration connection pick token snapshot (Delivery.encodeRows plan)
              sent startRead middle after reply.message limits.replyBytes outcome := by
  obtain ⟨token, inputs, outputs, opened, sealed, sent, startRead, lastRead, reply, _, beginCall,
    appends, skipped, ran, _, _, fits, _, _, _, _, trace, _, cleanup, caller, registered⟩ := ok
  obtain ⟨now, middle, outcome, clock, released⟩ := cleanup
  refine ⟨token, inputs, outputs, opened, sealed, sent, startRead, lastRead, reply, now, middle,
    outcome, beginCall, appends, skipped, ran, trace, clock, released, ?_, caller, ?_⟩
  · intro cause lost
    subst outcome
    exact release_transport released
  intro host log registration pick a link delivery following inputCodec responseCodec selectionCodec
  have origin := delivery.origin beginCall appends
  obtain ⟨first, last, computed, produced, serviceTrace, projects⟩ :=
    registered host link (origin.exchange following) inputCodec responseCodec selectionCodec
  exact ⟨first, last, computed, produced, serviceTrace, projects,
    fun _ _ codec selected => ⟨selected.1, computed.cleanup native fits codec selected⟩⟩

end Client
end Hydra.Scheduler.Grpc.Upload
