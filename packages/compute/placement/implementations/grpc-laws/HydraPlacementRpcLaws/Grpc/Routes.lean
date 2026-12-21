module

public import HydraTransport.Grpc.Callback
public import HydraPlacementRpcLaws.Grpc
public import HydraPlacementRpc.Grpc.Upload
public import HydraTransportLaws.Grpc.Unary
public import HydraFoundationProof.WP
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpc.RemotePlanner
import all HydraPlacementRpc.Grpc.Upload
import all HydraPlacementRpc.Grpc.Upload.Client
import all HydraPlacementRpc.Grpc.Upload.Server
import all HydraPlacementRpcLaws.Grpc
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Callback
import all HydraTransport.Grpc.Routes
import all HydraTransportLaws.Grpc.Unary
import all Grpc.Server
import all Grpc.Metadata
import all Init.Control.Id

/-! Pinned server route lookup, status refusal classification, and channel attribution. -/

namespace Hydra.Scheduler.Grpc.Routes

open Hydra.Protocol
open Envelope (Limits)
open Upload.Server (Planner)
open Hydra.Transport.Grpc (oneRequest oneRequest_ok)
open Hydra.Transport.Grpc.Routes (Ran.of_unique registerUnaryList mem_registerUnaryList
  mem_registerUnaryList_base unique_registerUnaryList_aux)
open Hydra.WP Std.WP
open scoped Hydra.WP
open _root_.Grpc (ServiceMethod)

variable {planner : Planner} {limits : Limits} {server : _root_.Grpc.Server} {a b : World}
  {messages : Array ByteArray} {payload : ByteArray} {status : _root_.Grpc.Status}

/-- An invocation of the method selected by the pinned server's lookup. -/
public abbrev Ran := Hydra.Transport.Grpc.Routes.Ran

open Upload (finish text nested State registerMethod handleMethod close edit begin append read release)
open hydra_scheduler_v1 (UploadHeader UploadInputPage UploadPosition UploadAck UploadOutputPage UploadId)

private def uploadEntries (limits : Limits) (state : State) :
    List (String × String × _root_.Grpc.UnaryHandler) :=
  [(Upload.service, "Begin", handleMethod limits #[nested, text] UploadHeader.decode
      (begin state limits) UploadAck.encode),
   (Upload.service, "Append", handleMethod limits #[text, text, nested] UploadInputPage.decode
      (append state) UploadAck.encode),
   (Upload.service, "Finish", handleMethod limits #[text, text] UploadPosition.decode
      (fun request _ => finish state request) UploadAck.encode),
   (Upload.service, "Read", handleMethod limits #[text, text, text] Upload.Server.decodeRead
      (fun request _ => read state limits request) UploadOutputPage.encode),
   (Upload.service, "Release", handleMethod limits #[text] UploadId.decode
      (fun request _ => release state request) UploadAck.encode)]

section
set_option experimental.vcgen true

private theorem upload_register_ok {base : _root_.Grpc.Server} {policy : Upload.Policy} {u v : World}
    (ok : Upload.register base policy limits planner u = .ok server v) :
    ∃ table : Upload.Registration,
      (liftM (m := BaseIO) Upload.Registration.new : IO Upload.Registration) u = .ok table v ∧
      server = registerUnaryList base (uploadEntries limits ⟨policy, table, planner⟩) := by
  apply Triple.of_ok ok; unfold Upload.register; vcgen
  simp_all +zetaDelta [registerMethod, uploadEntries, registerUnaryList, List.foldl,
    Hydra.WP.EIO.lift_BaseIO_eq]

end

private theorem native_unique (planner : Planner) (limits : Limits) :
    Hydra.Transport.Grpc.Routes.Unique (nativeServer planner limits) := by
  simp only [Hydra.Transport.Grpc.Routes.Unique, nativeServer, registerWithPlanner,
    Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream,
    _root_.Grpc.Health.register, _root_.Grpc.Server.register, _root_.Grpc.Server.empty,
    Array.toList_push, List.map_append, List.map_cons, List.map_nil,
    Hydra.Transport.Grpc.Routes.path, Hydra.Scheduler.Grpc.service, Hydra.Scheduler.Grpc.method]
  decide

private theorem upload_unique {policy : Upload.Policy} {u v : World}
    (ok : Upload.register (nativeServer planner limits) policy limits planner u = .ok server v) :
    Hydra.Transport.Grpc.Routes.Unique server := by
  obtain ⟨table, _, rfl⟩ := upload_register_ok ok
  apply unique_registerUnaryList_aux
  simp only [uploadEntries, nativeServer, registerWithPlanner, Hydra.Transport.Grpc.registerUnary,
    _root_.Grpc.Server.registerClientStream, _root_.Grpc.Health.register, _root_.Grpc.Server.register,
    _root_.Grpc.Server.empty, Array.toList_push, List.map_append, List.map_cons, List.map_nil,
    Hydra.Transport.Grpc.Routes.path, Hydra.Scheduler.Grpc.service, Hydra.Scheduler.Grpc.method, Upload.service]
  decide

private theorem upload_lookup {policy : Upload.Policy} {u v : World} {table : Upload.Registration}
    (name : String) {handler : _root_.Grpc.UnaryHandler}
    (registered : Upload.register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Upload.Registration.new : IO Upload.Registration) u = .ok table v)
    (mem : (Upload.service, name, handler) ∈ uploadEntries limits ⟨policy, table, planner⟩) :
    Hydra.Transport.Grpc.Routes.lookup server s!"/{Upload.service}/{name}" =
      some (.clientStream (oneRequest handler)) := by
  have uniq := upload_unique registered
  obtain ⟨tbl, created, rfl⟩ := upload_register_ok registered
  rw [allocated] at created; cases created
  have h := Hydra.Transport.Grpc.Routes.Unique.resolves uniq (mem_registerUnaryList _ _ mem)
  unfold Hydra.Transport.Grpc.Routes.path at h; exact h

private theorem planHandler
    (registered : server = nativeServer planner limits ∨
      ∃ policy u v, Upload.register (nativeServer planner limits) policy limits planner u = .ok server v) :
    Hydra.Transport.Grpc.Routes.lookup server "/hydra.scheduler.v1.Scheduler/Plan" =
      some (.clientStream (oneRequest (handlePlan planner limits))) := by
  have baseMem : (⟨"hydra.scheduler.v1.Scheduler", "Plan",
      .clientStream (oneRequest (handlePlan planner limits))⟩ : ServiceMethod) ∈ (nativeServer planner limits).methods :=
    Array.mem_push.mpr (.inr rfl)
  rcases registered with rfl | ⟨policy, u, v, ok⟩
  · exact Hydra.Transport.Grpc.Routes.Unique.resolves (native_unique planner limits) baseMem
  · have uniq := upload_unique ok; obtain ⟨_, _, rfl⟩ := upload_register_ok ok
    exact Hydra.Transport.Grpc.Routes.Unique.resolves uniq (mem_registerUnaryList_base _ _ baseMem)

/-- Enabling uploads on the listener leaves the native Plan handler in place. -/
public theorem plan_route
    (registered : server = nativeServer planner limits ∨
      ∃ policy u v, Upload.register (nativeServer planner limits) policy limits planner u = .ok server v) :
    Ran server "/hydra.scheduler.v1.Scheduler/Plan" messages payload status a b ↔
      oneRequest (handlePlan planner limits) messages a = .ok (payload, status) b := by
  simp only [Ran, Hydra.Transport.Grpc.Routes.Ran, planHandler registered, Option.some.injEq,
    _root_.Grpc.MethodHandler.clientStream.injEq, exists_eq_left']

/-- The final method path selected by the shared half-close dispatcher. -/
public abbrev requestPath := Hydra.Transport.Grpc.Routes.requestPath

open Hydra.Scheduler.Grpc (encodeReply)

/-- Invert the actual half-close callback, including the listener's size guard.
The decoded snapshot and planner execution determine one admissible service
exchange. The callback does not identify which connection delivered the bytes. -/
public theorem plan_callback {stream : UInt32} {headers : Array Hpack.HeaderField}
    {wire : ByteArray} {response : H2.StreamResponse}
    (registered : server = nativeServer planner limits ∨
      ∃ policy u v, Upload.register (nativeServer planner limits) policy limits planner u = .ok server v)
    (path : requestPath headers = "/hydra.scheduler.v1.Scheduler/Plan")
    (callback :
      Hydra.Transport.Grpc.limitUnaryRequest limits.requestWireBytes server.handlerFor
        stream headers wire true false a = .ok response b ∨
      Upload.handler server limits stream headers wire true false a = .ok response b)
    (ok : response.trailers = _root_.Grpc.Metadata.statusHeaders .ok) :
    ∃ input snapshot plan entered exited reqAlg respAlg,
      _root_.Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray wire) true reqAlg server.maxMsgSize
        a = .ok (.ok #[input]) entered ∧
      decodeRequest input = .ok snapshot ∧
      (∃ status, Ran server "/hydra.scheduler.v1.Scheduler/Plan" #[input]
        (encodeReply plan) status entered exited ∧ status.code = .ok) ∧
      planner snapshot entered = .ok (.ok plan) exited ∧
      _root_.Grpc.Message.encodeIO (encodeReply plan) respAlg exited = .ok response.body b ∧
      response.finished = true ∧
      Placement.Service.Delivered (fun s p => planner s entered = .ok (.ok p) exited)
        snapshot plan := by
  have run : server.handlerFor none false stream headers wire true false a = .ok response b := by
    rcases callback with plain | upload
    · unfold Hydra.Transport.Grpc.limitUnaryRequest at plain
      split at plain <;> [ (obtain ⟨hp, _⟩ := EIO.pure_ok plain; cases hp; contradiction); exact plain ]
    · simp only [Upload.handler, Hydra.Transport.Grpc.limitUnaryRequest] at upload
      split_ifs at upload <;> first | exact upload | (obtain ⟨hu, _⟩ := EIO.pure_ok upload; cases hu; contradiction)
  obtain ⟨_, _, status, _, _, _, _, read, handled, good, encoded, done⟩ :=
    Hydra.Transport.Grpc.Routes.callback path (planHandler registered) run ok
  obtain ⟨input, snapshot, plan, rfl, parsedInput, produced, valid, rfl⟩ := Unary.handler_produced handled good
  exact ⟨input, snapshot, plan, _, _, _, _, read, parsedInput, ⟨status, (plan_route registered).mpr handled, good⟩,
    produced, encoded, done, (Placement.Service.exchange_iff ..).mpr ⟨produced, (snapshot.validate_iff _).mp valid⟩⟩

variable {call : ByteArray → IO (Except String _root_.Grpc.CallResult)}
  {s : Snapshot} {p : Snapshot.Plan} {before after : World} {clientLimits : Limits}

/-- For this one accepted invocation it suffices to match the first request
and successful response. The server itself forces the batch to be a singleton. -/
public theorem delivered
    (registered : server = nativeServer planner limits ∨
      ∃ policy u v, Upload.register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ok : planWith clientLimits call s before = .ok (.ok p) after)
    {reply : _root_.Grpc.CallResult}
    (received : call (encodeRequest s) before = .ok (.ok reply) after)
    (sent : messages[0]? = some (encodeRequest s))
    (ran : Ran server "/hydra.scheduler.v1.Scheduler/Plan" messages reply.message status a b)
    (good : status.code = .ok) (codec : Unary.Faithful planner s) :
    messages = #[encodeRequest s] ∧ planner s a = .ok (.ok p) b ∧
      Placement.Service.Delivered (fun input answer => planner input a = .ok (.ok answer) b) s p := by
  obtain ⟨_, _, _, got, _, _, _, decoded⟩ := Unary.success_iff.mp ok
  cases received.symm.trans got
  obtain ⟨input, snapshot, plan, rfl, parsed, produced, valid, encoded⟩ :=
    Unary.handler_produced ((plan_route registered).mp ran) good
  obtain rfl : input = encodeRequest s := Option.some.inj sent
  cases codec.1.symm.trans parsed; rw [encoded] at decoded
  cases (codec.2 _ _ _ produced valid).symm.trans decoded
  exact ⟨rfl, produced, (Placement.Service.exchange_iff ..).mpr ⟨produced, (s.validate_iff _).mp valid⟩⟩

section
set_option experimental.vcgen true

@[local spec high]
private theorem spec_run_ExceptT_EIO {ε ε₁ α : Type} (x : ExceptT ε (EIO ε₁) α)
    (post : Except ε α → World → Prop) (eposts : ε₁ → World → Prop) :
    Triple x.run
      (fun s => (∀ a t, x.run s = .ok a t → post a t) ∧
        (∀ e t, x.run s = .error e t → eposts e t))
      post eposts :=
  Spec.call_EIO x.run post eposts

private theorem method_ok {α β : Type} {fields : Array (Proto.Wire.WireType × Bool)}
    {decode : ByteArray → Except String α}
    {handle : α → Nat → ExceptT _root_.Grpc.Status IO β} {encode : β → ByteArray}
    (ran : oneRequest (handleMethod limits fields decode handle encode) messages a =
      .ok (payload, status) b) (good : status.code = .ok) :
    ∃ input request reply, messages = #[input] ∧
      (checkFields input fields *> decode input) = .ok request ∧
      (handle request input.size).run a = .ok (.ok reply) b ∧ payload = encode reply := by
  obtain ⟨input, rfl, ok⟩ := oneRequest_ok ran good
  rcases status with ⟨code, msg, det⟩; dsimp only at good; subst code
  apply Triple.of_ok ok; unfold handleMethod
  vcgen <;> simp_all [_root_.Grpc.Status.resourceExhausted, _root_.Grpc.Status.invalidArgument,
    _root_.Grpc.Status.internal, _root_.Grpc.Status.ok]
  · rename_i hcall _ hbad _ _; exact absurd hbad (by decide)
  · grind

private theorem finish_ok {state : State} {wire : UploadPosition} {reply : UploadAck}
    (ok : (finish state wire).run a = .ok (.ok reply) b) :
    ∃ header, ∃ rows : Array ByteArray, reply = Upload.Server.ack wire.upload_id header 0 rows.size ∧
    ((close state wire).run a = .ok (.ok (header, .retained (.ok rows))) b ∨
      ∃ pages mid solved stored,
        (close state wire).run a = .ok (.ok (header, .compute pages)) mid ∧
        Upload.Server.solve (State.planner state) (State.policy state).retainedBytes header pages mid =
          .ok (.ok rows) solved ∧
        (edit state (.publish wire.upload_id (.ok rows))).run solved = .ok (.ok stored) b) := by
  apply Triple.of_ExceptT_ok ok; unfold finish
  vcgen <;> simp_all [Upload.Server.finishReply, bind, Except.bind, EIO.pure_ok_iff] <;>
    cases ‹Except _root_.Grpc.Status (Array ByteArray)› <;>
    simp_all [pure, Except.pure] <;> grind

private theorem solve_ok {planner : Planner} {header : Hydra.Protocol.Placement.Upload.Header}
    {pages : Array Hydra.Protocol.Placement.Upload.Page} {rows : Array ByteArray} {budget : Nat}
    (ok : Upload.Server.solve planner budget header pages a = .ok (.ok rows) b) :
    ∃ snapshot plan, Hydra.Protocol.Placement.Upload.assemble header pages.toList = some snapshot ∧
      planner snapshot a = .ok (.ok plan) b ∧
      snapshot.validate plan = .ok () ∧ rows = Upload.Delivery.encodeRows plan ∧
      rows.foldl (fun size row => size + row.size) 0 ≤ budget := by
  apply Triple.of_ok ok; unfold Upload.Server.solve
  vcgen <;> simp_all [bind, Except.bind, Except.mapError]
  cases ‹Except _root_.Grpc.Status Snapshot.Plan› <;> simp_all
  cases hp : Snapshot.validate ‹Snapshot› ‹Snapshot.Plan› <;> simp_all
  split_ifs at *; simp_all [pure, Except.pure]

end

/-- The server emitted the count from this successful close. A replay
uses a retained result. A fresh close calls solve before publishing. -/
public theorem finish_route {policy : Upload.Policy} {u v : World}
    (registered : Upload.register (nativeServer planner limits) policy limits planner u =
      .ok server v)
    (ran : Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish" messages payload status a b)
    (good : status.code = .ok) :
    ∃ input wire header, ∃ rows : Array ByteArray, ∃ table : Upload.Registration,
      let runEdit {α : Type} (op : Upload.Edit α) : IO (Except _root_.Grpc.Status α) :=
        table.toMutex.atomically do
          let now ← IO.monoMsNow
          let (response, next) := op.commit policy now (← get)
          set next
          return response
      (liftM (m := BaseIO) Upload.Registration.new :
        IO Upload.Registration) u = .ok table v ∧
      messages = #[input] ∧
      (checkFields input #[(.lengthDelimited, true), (.lengthDelimited, true)] *>
        UploadPosition.decode input) = .ok wire ∧
      payload = (Upload.Server.ack wire.upload_id header 0 rows.size).encode ∧
      (runEdit (.close wire) a = .ok (.ok (header, .retained (.ok rows))) b ∨
       ∃ pages mid solved stored snapshot plan,
         runEdit (.close wire) a = .ok (.ok (header, .compute pages)) mid ∧
         Placement.Upload.assemble header pages.toList = some snapshot ∧
         Placement.Service.Delivered (fun s p => planner s mid = .ok (.ok p) solved) snapshot plan ∧
         rows = Upload.Delivery.encodeRows plan ∧
         runEdit (.publish wire.upload_id (.ok rows)) solved = .ok (.ok stored) b) := by
  have uniq := upload_unique registered; obtain ⟨table, created, rfl⟩ := upload_register_ok registered
  have installed : (⟨Upload.service, "Finish", .clientStream (oneRequest (handleMethod limits #[text, text]
      UploadPosition.decode (fun request _ => finish ⟨policy, table, planner⟩ request) UploadAck.encode))⟩ : ServiceMethod) ∈
      (registerUnaryList (nativeServer planner limits) (uploadEntries limits ⟨policy, table, planner⟩)).methods :=
    mem_registerUnaryList _ _ (by simp only [uploadEntries, List.mem_cons]; tauto)
  obtain ⟨input, wire, reply, single, decoded, success, rfl⟩ := method_ok ((Ran.of_unique uniq installed).mp ran) good
  obtain ⟨header, rows, rfl, origin⟩ := finish_ok success
  refine ⟨input, wire, header, rows, table, created, single, decoded, rfl, ?_⟩
  rcases origin with replay | ⟨pages, mid, solved, stored, closed, computed, published⟩
  · exact .inl replay
  · obtain ⟨snapshot, plan, assembled, produced, valid, rowsEq, _⟩ := solve_ok computed
    exact .inr ⟨pages, mid, solved, stored, snapshot, plan, closed, assembled,
      (Placement.Service.exchange_iff ..).mpr ⟨produced, (snapshot.validate_iff _).mp valid⟩, rowsEq, published⟩

end Hydra.Scheduler.Grpc.Routes

namespace Hydra.Scheduler.Grpc.Unary

open Envelope (Limits)
open Upload.Server (Planner)
open _root_.Grpc (Server Status)
open Hydra.Transport.Grpc (AddressResolver)
open Hydra.WP Std.WP
open scoped Hydra.WP

/-- Exact causes of non-OK status after faithful request decoding and
successful client validation. An oversized request precedes dispatch.
An oversized reply follows a successful and validated planner answer. -/
public inductive Refusal (planner : Planner) (limits : Limits) (s : Snapshot)
    (u v : World) : Status → Prop where
  /-- Encoded request exceeded the server's `requestBytes` budget before planning. -/
  | requestTooLarge (large : (encodeRequest s).size > limits.requestBytes) (unchanged : u = v) :
      Refusal planner limits s u v (.resourceExhausted "scheduler request is too large")
  /-- Planner returned an explicit non-OK refusal status. -/
  | rejected (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (status : Status) (denied : planner s u = .ok (.error status) v)
      (bad : (status.code == .ok) = false) : Refusal planner limits s u v status
  /-- Planner returned an error carrying OK, sanitized to `INTERNAL`. -/
  | invalidStatus (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (status : Status) (denied : planner s u = .ok (.error status) v)
      (bad : (status.code == .ok) = true) :
      Refusal planner limits s u v (.internal "planner returned OK as an error")
  /-- Planner returned an advice plan rejected by `Snapshot.validate`. -/
  | invalidPlan (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (p : Snapshot.Plan) (cause : String) (done : planner s u = .ok (.ok p) v)
      (invalid : s.validate p = .error cause) : Refusal planner limits s u v (.internal cause)
  /-- Validated advice exceeded the server's `replyBytes` budget after encoding. -/
  | replyTooLarge (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (p : Snapshot.Plan) (done : planner s u = .ok (.ok p) v)
      (valid : s.validate p = .ok ()) (large : (encodeReply p).size > limits.replyBytes) :
      Refusal planner limits s u v (.resourceExhausted "scheduler reply is too large")

variable {planner : Planner} {serverLimits limits : Limits} {s : Snapshot}
  {u v before after : World} {body : ByteArray} {status : Status}

section
set_option experimental.vcgen true

/-- One registered invocation returning a non-OK status never returns
advice bytes. Only the request codec is needed in this branch. -/
public theorem handler_refused
    (valid : s.validate ⟨s.id, #[]⟩ = .ok ())
    (codec : decodeRequest (encodeRequest s) = .ok s)
    (ran : handlePlan planner serverLimits (encodeRequest s) u = .ok (body, status) v)
    (bad : (status.code == .ok) = false) :
    body = ByteArray.empty ∧ Refusal planner serverLimits s u v status := by
  suffices Triple (handlePlan planner serverLimits (encodeRequest s)) (· = u)
      (fun res w => res.1 = body → res.2 = status → w = v →
        body = ByteArray.empty ∧ Refusal planner serverLimits s u v status)
      (fun _ _ => True) by
    have hwp := this.le_wp u rfl; rw [Hydra.WP.EIO.wp_apply_eq, ran] at hwp; exact hwp rfl rfl rfl
  unfold handlePlan
  vcgen <;> subst_vars <;> try simp_all [_root_.Grpc.Status.internal, _root_.Grpc.Status.ok]
  all_goals first
    | exact .requestTooLarge ‹_› rfl | exact False.elim (Bool.noConfusion bad)
    | exact .invalidStatus ‹_› _ ‹_› ‹_› | exact .rejected ‹_› _ ‹_› ‹_›
    | exact .invalidPlan ‹_› _ _ ‹_› ‹_›
    | exact .replyTooLarge ‹_› _ ‹_› (by cases h : s.validate ‹Snapshot.Plan› <;> simp_all)
        (by simpa [reply] using ‹serverLimits.replyBytes < _›)

end

variable {call : ByteArray → IO (Except String _root_.Grpc.CallResult)} {server : Server}

/-- The caller must obtain this status code from this exact invocation
of the configured Plan method. No equality of diagnostic strings is assumed. -/
public def StatusPaired (server : Server) (call : ByteArray → IO (Except String _root_.Grpc.CallResult))
    (input : ByteArray) (before after u v : World) : Prop :=
  ∀ reply, call input before = .ok (.ok reply) after → (reply.status.code == .ok) = false →
    ∃ bytes issued, Routes.Ran server "/hydra.scheduler.v1.Scheduler/Plan" #[input] bytes issued u v ∧
      issued.code = reply.status.code

/-- The same inversion covers a listener with upload support and a
listener serving Plan alone. Caller and server can have different limits. -/
public theorem status_refusal
    (registered : server = nativeServer planner serverLimits ∨
      ∃ policy x y, Upload.register (nativeServer planner serverLimits) policy serverLimits planner x =
        .ok server y)
    (failed : Failed limits call s (.status status) before after)
    (paired : StatusPaired server call (encodeRequest s) before after u v)
    (codec : decodeRequest (encodeRequest s) = .ok s) :
    ∃ issued, issued.code = status.code ∧
      Routes.Ran server "/hydra.scheduler.v1.Scheduler/Plan" #[encodeRequest s] ByteArray.empty issued u v ∧
      Refusal planner serverLimits s u v issued := by
  obtain ⟨⟨valid, _⟩, reply, called, bad, rfl⟩ := failed
  obtain ⟨payload, issued, ran, same⟩ := paired reply called bad
  have handled := (Routes.plan_route registered).mp ran; rw [Transport.Grpc.oneRequest_singleton] at handled
  obtain ⟨rfl, why⟩ := handler_refused valid codec handled (by rw [same]; exact bad)
  exact ⟨issued, same, ran, why⟩

section
set_option experimental.vcgen true

private theorem configured_call {remote : RemotePlanner} {resolve : AddressResolver}
    {advice : Snapshot → IO (Except String Snapshot.Plan)} {result : Except String Snapshot.Plan}
    {x y : World} (opened : configuredPlanner remote resolve x = .ok advice y)
    (returned : advice s before = .ok result after) :
    ∃ endpoint deadline mid outcome,
      plannerEndpoint remote = .ok endpoint ∧ x = y ∧
      (liftM endpoint.deadline : IO Nat) before = .ok deadline mid ∧
      planEndpointBefore endpoint deadline s remote.limits resolve mid = .ok outcome after ∧
      result = outcome.mapError (fun cause => s!"remote planner: {cause.message}") := by
  apply Triple.of_ok opened; unfold configuredPlanner; vcgen; subst advice
  apply Triple.of_ok returned; vcgen; simp_all [Hydra.WP.EIO.lift_BaseIO_eq]

end

open Hydra.Protocol in
/-- A successful configured call yields its logical endpoint, deadline calculation
and reply for the checked snapshot. Pairing to the actual planner still needs a
route witness. Validation alone supplies the caller trace. -/
public theorem configured_success {remote : RemotePlanner} {resolve : AddressResolver}
    {advice : Snapshot → IO (Except String Snapshot.Plan)} {p : Snapshot.Plan} {x y : World}
    (opened : configuredPlanner remote resolve x = .ok advice y)
    (returned : advice s before = .ok (.ok p) after) :
    ∃ endpoint deadline mid reply,
      plannerEndpoint remote = .ok endpoint ∧ x = y ∧
      (liftM endpoint.deadline : IO Nat) before = .ok deadline mid ∧
      let call := endpointAttempt endpoint deadline remote.limits resolve
      Accepted remote.limits call s p mid after ∧
      call (encodeRequest s) mid = .ok (.ok reply) after ∧
      (Placement.caller s).MTr .ready [.request s, .response p] (.accepted p) ∧
      ∀ {server planner serverLimits} {messages : Array ByteArray} {status u v},
        (server = nativeServer planner serverLimits ∨
          ∃ policy i j, Upload.register (nativeServer planner serverLimits) policy serverLimits planner i =
            .ok server j) →
        messages[0]? = some (encodeRequest s) →
        Routes.Ran server "/hydra.scheduler.v1.Scheduler/Plan" messages reply.message status u v →
        status.code = .ok → Faithful planner s →
        messages = #[encodeRequest s] ∧ planner s u = .ok (.ok p) v ∧
        Placement.Service.Delivered (fun input answer => planner input u = .ok (.ok answer) v) s p := by
  obtain ⟨endpoint, deadline, mid, outcome, checked, same, clock, called, eq⟩ := configured_call opened returned
  cases outcome <;> cases eq
  have accepted := endpoint_success_iff.mp called; obtain ⟨reply, received, _⟩ := accepted.2.2
  exact ⟨endpoint, deadline, mid, reply, checked, same, clock, accepted, received,
    accepted.caller_trace, fun registered sent ran good codec => Routes.delivered registered called received sent ran good codec⟩

/-- Recover the actual configured endpoint, fresh deadline and failure
variant before interpreting the rendered diagnostic. The status theorem
applies only when this witness has the status constructor. -/
public theorem configured_failure {remote : RemotePlanner} {resolve : AddressResolver}
    {advice : Snapshot → IO (Except String Snapshot.Plan)} {message : String} {x y : World}
    (opened : configuredPlanner remote resolve x = .ok advice y)
    (failed : advice s before = .ok (.error message) after) :
    ∃ endpoint deadline mid err,
      plannerEndpoint remote = .ok endpoint ∧ x = y ∧
      (liftM endpoint.deadline : IO Nat) before = .ok deadline mid ∧
      planEndpointBefore endpoint deadline s remote.limits resolve mid = .ok (.error err) after ∧
      message = s!"remote planner: {err.message}" ∧
      Failed remote.limits (endpointAttempt endpoint deadline remote.limits resolve) s err mid after := by
  obtain ⟨endpoint, deadline, mid, outcome, checked, same, clock, called, eq⟩ := configured_call opened failed
  cases outcome with | ok => cases eq | error err => cases eq; exact ⟨endpoint, deadline, mid, err, checked, same, clock, called, rfl, failure called⟩

/-- The configured diagnostic for an oversized request can also come
from a planner refusal after admission. A status cannot replace the
server's request limit when deciding whether the planner was called. -/
public theorem request_collision
    (valid : s.validate ⟨s.id, #[]⟩ = .ok ())
    (codec : decodeRequest (encodeRequest s) = .ok s)
    (small : (encodeRequest s).size > serverLimits.requestBytes)
    (large : (encodeRequest s).size ≤ limits.requestBytes) :
    let denial := Status.resourceExhausted "scheduler request is too large"
    let reply := (ByteArray.empty, denial)
    handlePlan planner serverLimits (encodeRequest s) = pure reply ∧
    handlePlan (fun _ => pure (.error denial)) limits (encodeRequest s) = pure reply := by
  intro denial reply; exact ⟨by simp only [handlePlan, small, ite_true]; rfl,
    by simp [handlePlan, Nat.not_lt.mpr large, codec, valid, pure_bind, denial, Status.resourceExhausted, reply]; intro h; cases h⟩

end Hydra.Scheduler.Grpc.Unary

namespace Hydra.Scheduler.Grpc.Channel

open Hydra.Protocol
open Hydra.Transport.Grpc (UnaryChannel unaryResult Decoded status_ok_iff)
open Envelope (Limits)
open Hydra.WP Std.WP
open scoped Hydra.WP

/-- A connection occurrence at a particular installation of the listener. -/
public structure Connection where
  /-- Listener installation that accepted the connection. -/
  registration : Nat
  /-- Connection occurrence within the installation. -/
  connection : Nat
  deriving DecidableEq

/-- The stream expected at the channel's check for GOAWAY. -/
public abbrev expected : UnaryChannel → World → UInt32 :=
  Hydra.Transport.Grpc.Channel.expected

variable {channel : UnaryChannel} {s : Snapshot} {p : Snapshot.Plan} {before after : World}

/-- The channel submitted the encoded snapshot and awaited the same stream
returned by the send. Its complete successful response passed the shared decoder. -/
public theorem checked (ok : planOn channel s before = .ok (.ok p) after) :
    ∃ result state mid,
      channel.call "hydra.scheduler.v1.Scheduler" "Plan" (encodeRequest s) before = .ok result after ∧
      (channel.connection.state.get : BaseIO H2.ConnState) before = ⟨state, mid⟩ ∧
      state.wentAway = false ∧ expected channel before = state.nextClientStreamId ∧
      (encodeRequest s).size ≤ _root_.Grpc.Message.defaultMaxMsgSize ∧
      let stream := expected channel before
      stream.toNat < 2^31 ∧ stream.toNat % 2 = 1 ∧ state.getStream stream = none ∧
      ∃ response received,
        Hydra.Transport.Grpc.Channel.Exchanged channel "hydra.scheduler.v1.Scheduler" "Plan"
          (encodeRequest s) stream response mid received ∧
        unaryResult _root_.Grpc.Message.defaultMaxMsgSize response received = .ok result after ∧
        Decoded _root_.Grpc.Message.defaultMaxMsgSize response result.message received after := by
  obtain ⟨_, _, result, returned, status, _⟩ := Unary.channel_success_iff.mp ok
  have run : channel.call "hydra.scheduler.v1.Scheduler" "Plan" (encodeRequest s) before = .ok result after := by
    apply Triple.of_ok returned; set_option experimental.vcgen true in vcgen; simp_all
  obtain ⟨fits, state, mid, read, openConnection, exp, s1, s2, s3, response, received, exch, unary, dec⟩ :=
    Hydra.Transport.Grpc.Channel.call_checked run ((status_ok_iff _).mp status)
  exact ⟨result, state, mid, run, read, openConnection, exp, fits, s1, s2, s3, response, received, exch, unary, dec⟩

/-- A stream number is local to one connection. -/
public abbrev Key := Connection × UInt32

/-- Registered invocation observed at the server. Keep the whole request
batch so that successful service execution enforces cardinality. -/
public structure Visit where
  /-- Fully qualified path observed at dispatch. -/
  path : String
  /-- Complete decoded input batch. -/
  messages : Array ByteArray
  /-- Payload produced at the observed handler. -/
  payload : ByteArray
  /-- Handler entry. -/
  entered : World
  /-- Handler return. -/
  exited : World

/-- The transport attributes the returned payload to an invocation. A
successful application decode alone cannot supply this origin. -/
public structure Receipt where
  /-- Invocation that produced the delivered bytes. -/
  origin : Key
  /-- Payload received by the caller. -/
  payload : ByteArray
  /-- Caller state at entry. -/
  sent : World
  /-- Caller state at return. -/
  received : World

/-- Independent evidence for one serialized channel lifetime. Keep the
registration and connection assignment stable, with no stream reuse. -/
public structure Log where
  /-- Associate all wrappers of the same physical connection with one identity. -/
  connection : H2.ClientConn → Connection
  /-- Registered server at each observed installation. -/
  listener : Nat → Option _root_.Grpc.Server
  /-- Invocation observed at a particular stream. -/
  dispatch : Key → Option Visit
  /-- Receipt observed for the caller's expected stream. -/
  returned : Key → Option Receipt

/-- Determine the expected key before considering any server reply. -/
public def Log.selected (log : Log) (channel : UnaryChannel) (before : World) : Key :=
  (log.connection channel.connection, expected channel before)

/-- Match a caller result to a registered Plan visit. The client has checked
the allocation. Transport evidence must still identify the peer and visit. -/
public def Log.Paired (log : Log) (channel : UnaryChannel) (s : Snapshot) (before after : World)
    (server : _root_.Grpc.Server) (visit : Visit) : Prop :=
  let key := log.selected channel before
  log.listener key.1.registration = some server ∧ log.dispatch key = some visit ∧
  visit.path = "/hydra.scheduler.v1.Scheduler/Plan" ∧
  visit.messages[0]? = some (encodeRequest s) ∧
  log.returned key = some ⟨key, visit.payload, before, after⟩ ∧
  (∀ result, channel.call "hydra.scheduler.v1.Scheduler" "Plan" (encodeRequest s) before =
    .ok result after → result.message = visit.payload) ∧
  ∃ status, Routes.Ran server visit.path visit.messages visit.payload status visit.entered visit.exited ∧
    status.code = .ok

variable {log : Log} {server : _root_.Grpc.Server} {visit : Visit}

/-- Identical requests and replies cannot justify a crossed stream,
connection or listener registration. -/
public theorem Log.stale {receipt : Receipt}
    (recorded : log.returned (log.selected channel before) = some receipt)
    (wrong : receipt.origin ≠ log.selected channel before) :
    ¬ log.Paired channel s before after server visit := by
  rintro ⟨_, _, _, _, heard, _⟩; cases recorded.symm.trans heard; exact wrong rfl

/-- Reconnection can repeat the stream number, input and reply. A receipt
from the previous connection still cannot complete the new exchange. -/
public theorem Log.reconnected {previous : UnaryChannel} {first : World} {receipt : Receipt}
    (replaced : log.connection previous.connection ≠ log.connection channel.connection)
    (recorded : log.returned (log.selected channel before) = some receipt)
    (earlier : receipt.origin = log.selected previous first) :
    ¬ log.Paired channel s before after server visit :=
  stale recorded (by rw [earlier]; exact fun same => replaced (congrArg Prod.fst same))

/-- With a nonwrapping advance, an answer from the preceding call cannot
serve the second, even on the same channel with identical request bytes. -/
public theorem Log.previous {first : World} {receipt : Receipt}
    (advanced : (expected channel before).toNat = (expected channel first).toNat + 2)
    (recorded : log.returned (log.selected channel before) = some receipt)
    (earlier : receipt.origin = log.selected channel first) :
    ¬ log.Paired channel s before after server visit := by
  apply stale recorded; rw [earlier]; intro same
  have eq : expected channel first = expected channel before := congrArg Prod.snd same; rw [eq] at advanced; omega

/-- A matched successful call to the registered listener projects to the
service exchange for the entire snapshot at this precise planner visit. -/
public theorem Log.delivered {planner : Snapshot → IO (Except _root_.Grpc.Status Snapshot.Plan)}
    {limits : Limits}
    (ok : planOn channel s before = .ok (.ok p) after)
    (registered : server = nativeServer planner limits ∨
      ∃ policy u v, Upload.register (nativeServer planner limits) policy limits planner u = .ok server v)
    (paired : log.Paired channel s before after server visit)
    (codec : Unary.Faithful planner s) :
    visit.messages = #[encodeRequest s] ∧
      planner s visit.entered = .ok (.ok p) visit.exited ∧
      Placement.Service.Delivered
        (fun input answer => planner input visit.entered = .ok (.ok answer) visit.exited) s p := by
  obtain ⟨_, _, path, sent, _, payload, status, ran, good⟩ := paired
  obtain ⟨result, _, _, called, _⟩ := checked ok; rw [path, ← payload result called] at ran
  refine Routes.delivered registered (call := fun bytes => .ok <$> channel.call "hydra.scheduler.v1.Scheduler" "Plan" bytes)
    (clientLimits := .default) ok (reply := result) ?_ sent ran good codec
  apply Triple.ok_of; set_option experimental.vcgen true in vcgen <;> simp_all

end Hydra.Scheduler.Grpc.Channel
