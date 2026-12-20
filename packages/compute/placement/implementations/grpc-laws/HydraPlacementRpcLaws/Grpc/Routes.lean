module

public import HydraTransport.Grpc.Callback
public import HydraPlacementRpcLaws.Grpc.Unary
public import HydraPlacementRpc.Grpc.Upload
public import HydraTransportLaws.Grpc.Callback
public import HydraTransportLaws.Grpc.Routes
public import HydraFoundationProof.WP
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpc.Grpc.Upload
import all HydraPlacementRpc.Grpc.Upload.Client
import all HydraPlacementRpc.Grpc.Upload.Server
import all HydraPlacementRpcLaws.Grpc.Unary
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Callback
import all HydraTransport.Grpc.Routes
import all Grpc.Server
import all Grpc.Metadata
import all Init.Control.Id

/-! The pinned server's path lookup and complete decoded batch. The
network must still associate the caller with the right invocation. -/

namespace Hydra.Scheduler.Grpc.Routes

open Hydra.Protocol
open Envelope (Limits)
open Upload.Server (Planner)
open Hydra.Transport.Grpc (oneRequest oneRequest_ok)
open Hydra.Transport.Grpc.Routes (Ran.of_unique registerUnaryList)
open Hydra.WP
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

private theorem upload_register_ok {base : _root_.Grpc.Server} {policy : Upload.Policy} {u v : World}
    (ok : Upload.register base policy limits planner u = .ok server v) :
    ∃ table : Upload.Registration,
      (liftM (m := BaseIO) Upload.Registration.new : IO Upload.Registration) u = .ok table v ∧
      server = registerUnaryList base (uploadEntries limits ⟨policy, table, planner⟩) := by
  unfold Upload.register at ok
  dsimp only at ok
  split at ok
  · obtain ⟨table, _, created, rest⟩ := EIO.bind_ok ok
    obtain ⟨hr, rfl⟩ := EIO.pure_ok rest
    cases hr
    exact ⟨table, created, rfl⟩
  · obtain ⟨_, _, thrown, _⟩ := EIO.bind_ok ok
    exact (EIO.throw_ok_absurd thrown).elim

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
  simp only [Hydra.Transport.Grpc.Routes.Unique, uploadEntries, registerUnaryList,
    List.foldl_cons, List.foldl_nil, Hydra.Transport.Grpc.registerUnary,
    _root_.Grpc.Server.registerClientStream, nativeServer, registerWithPlanner,
    _root_.Grpc.Health.register, _root_.Grpc.Server.register, _root_.Grpc.Server.empty,
    Array.toList_push, List.map_append, List.map_cons, List.map_nil,
    Hydra.Transport.Grpc.Routes.path, Hydra.Scheduler.Grpc.service, Hydra.Scheduler.Grpc.method,
    Upload.service]
  decide

private theorem planHandler
    (registered : server = nativeServer planner limits ∨
      ∃ policy u v, Upload.register (nativeServer planner limits) policy limits planner u = .ok server v) :
    Hydra.Transport.Grpc.Routes.lookup server "/hydra.scheduler.v1.Scheduler/Plan" =
      some (.clientStream (oneRequest (handlePlan planner limits))) := by
  let entry : ServiceMethod := ⟨"hydra.scheduler.v1.Scheduler", "Plan",
    .clientStream (oneRequest (handlePlan planner limits))⟩
  have pathEq : Hydra.Transport.Grpc.Routes.path entry = "/hydra.scheduler.v1.Scheduler/Plan" := rfl
  rcases registered with rfl | ⟨policy, u, v, ok⟩
  · have installed : entry ∈ (nativeServer planner limits).methods := by
      simp only [entry, nativeServer, registerWithPlanner, Hydra.Transport.Grpc.registerUnary,
        _root_.Grpc.Server.registerClientStream, Hydra.Scheduler.Grpc.service,
        Hydra.Scheduler.Grpc.method]
      exact Array.mem_push.mpr (.inr rfl)
    simpa [pathEq] using Hydra.Transport.Grpc.Routes.Unique.resolves (native_unique planner limits) installed
  · have uniq := upload_unique ok
    obtain ⟨table, _, rfl⟩ := upload_register_ok ok
    have installed : entry ∈ (registerUnaryList (nativeServer planner limits)
        (uploadEntries limits ⟨policy, table, planner⟩)).methods := by
      rw [← Array.mem_toList_iff]
      simp [entry, uploadEntries, registerUnaryList, Hydra.Transport.Grpc.registerUnary,
        _root_.Grpc.Server.registerClientStream, nativeServer, registerWithPlanner,
        Hydra.Scheduler.Grpc.service, Hydra.Scheduler.Grpc.method]
    simpa [pathEq] using Hydra.Transport.Grpc.Routes.Unique.resolves uniq installed

/-- Enabling uploads on the listener leaves the native Plan handler in place. -/
public theorem plan_route
    (registered : server = nativeServer planner limits ∨
      ∃ policy u v, Upload.register (nativeServer planner limits) policy limits planner u = .ok server v) :
    Ran server "/hydra.scheduler.v1.Scheduler/Plan" messages payload status a b ↔
      oneRequest (handlePlan planner limits) messages a = .ok (payload, status) b := by
  have found := planHandler registered
  simp only [Ran, Hydra.Transport.Grpc.Routes.Ran, found, Option.some.injEq,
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
      split at plain
      · obtain ⟨hp, _⟩ := EIO.pure_ok plain; cases hp; contradiction
      exact plain
    · simp only [Upload.handler, Hydra.Transport.Grpc.limitUnaryRequest] at upload
      split_ifs at upload <;> first | exact upload | (obtain ⟨hu, _⟩ := EIO.pure_ok upload; cases hu; contradiction)
  obtain ⟨messages, payload, status, entered, exited, reqAlg, respAlg, read, handled, good, encoded, done⟩ :=
    Hydra.Transport.Grpc.Routes.callback path (planHandler registered) run ok
  obtain ⟨input, snapshot, plan, rfl, parsedInput, produced, valid, rfl⟩ :=
    Unary.handler_produced handled good
  exact ⟨input, snapshot, plan, _, _, _, _, read, parsedInput,
    ⟨status, (plan_route registered).mpr handled, good⟩, produced, encoded, done,
    (Placement.Service.exchange_iff ..).mpr ⟨produced, (snapshot.validate_iff _).mp valid⟩⟩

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
  have same : input = encodeRequest s := Option.some.inj sent
  subst input
  cases codec.1.symm.trans parsed
  rw [encoded] at decoded
  cases (codec.2 _ _ _ produced valid).symm.trans decoded
  exact ⟨rfl, produced, (Placement.Service.exchange_iff ..).mpr ⟨produced, (s.validate_iff _).mp valid⟩⟩

private theorem method_ok {α β : Type} {fields : Array (Proto.Wire.WireType × Bool)}
    {decode : ByteArray → Except String α}
    {handle : α → Nat → ExceptT _root_.Grpc.Status IO β} {encode : β → ByteArray}
    (ran : oneRequest (handleMethod limits fields decode handle encode) messages a =
      .ok (payload, status) b) (good : status.code = .ok) :
    ∃ input request reply, messages = #[input] ∧
      (checkFields input fields *> decode input) = .ok request ∧
      (handle request input.size).run a = .ok (.ok reply) b ∧ payload = encode reply := by
  obtain ⟨input, rfl, ok⟩ := oneRequest_ok ran good
  unfold handleMethod at ok
  split at ok
  · obtain ⟨ho, rfl⟩ := EIO.pure_ok ok; cases ho; cases good
  cases parsed : checkFields input fields *> decode input <;> rw [parsed] at ok
  · obtain ⟨ho, rfl⟩ := EIO.pure_ok ok; cases ho; cases good
  obtain ⟨result, _, done, rest⟩ := EIO.bind_ok ok
  cases result with
  | error =>
    dsimp only at rest
    split at rest
    · obtain ⟨hr, rfl⟩ := EIO.pure_ok rest; cases hr; cases good
    · rename_i denied
      obtain ⟨hr, rfl⟩ := EIO.pure_ok rest
      cases hr
      rw [good] at denied
      contradiction
  | ok reply =>
    dsimp only at rest
    split at rest
    · obtain ⟨hr, rfl⟩ := EIO.pure_ok rest; cases hr; cases good
    · obtain ⟨hr, rfl⟩ := EIO.pure_ok rest
      cases hr
      exact ⟨input, _, reply, rfl, parsed, done, rfl⟩

private theorem finish_ok {state : State} {wire : UploadPosition} {reply : UploadAck}
    (ok : (finish state wire).run a = .ok (.ok reply) b) :
    ∃ header, ∃ rows : Array ByteArray, reply = Upload.Server.ack wire.upload_id header 0 rows.size ∧
    ((close state wire).run a = .ok (.ok (header, .retained (.ok rows))) b ∨
      ∃ pages mid solved stored,
        (close state wire).run a = .ok (.ok (header, .compute pages)) mid ∧
        Upload.Server.solve (State.planner state) (State.policy state).retainedBytes header pages mid =
          .ok (.ok rows) solved ∧
        (edit state (.publish wire.upload_id (.ok rows))).run solved = .ok (.ok stored) b) := by
  unfold finish at ok
  obtain ⟨⟨header, action⟩, mid, closed, rest⟩ := Hydra.WP.ExceptT.bind_ok ok
  cases action with
  | retained result =>
    dsimp only at rest
    obtain ⟨_, _, hres, rest⟩ := EIO.bind_ok rest
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok hres
    cases result with
    | error => cases (EIO.pure_ok rest).1
    | ok rows =>
      obtain ⟨hr, rfl⟩ := EIO.pure_ok rest
      cases hr
      exact ⟨header, rows, rfl, .inl closed⟩
  | compute pages =>
    dsimp only at rest
    obtain ⟨result, solved, ran, next⟩ := Hydra.WP.ExceptT.bind_ok rest
    obtain ⟨output, _, published, final⟩ := Hydra.WP.ExceptT.bind_ok next
    obtain ⟨_, _, hres, final⟩ := EIO.bind_ok final
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok hres
    cases result with
    | error => cases (EIO.pure_ok final).1
    | ok rows =>
      obtain ⟨hf, rfl⟩ := EIO.pure_ok final
      cases hf
      refine ⟨header, rows, rfl, .inr ⟨pages, mid, solved, output, closed, ?_, published⟩⟩
      obtain ⟨_, _, action, ret⟩ := EIO.bind_ok ran
      obtain ⟨hr, rfl⟩ := EIO.pure_ok ret
      cases hr
      exact action

private theorem solve_ok {planner : Planner} {header : Hydra.Protocol.Placement.Upload.Header}
    {pages : Array Hydra.Protocol.Placement.Upload.Page} {rows : Array ByteArray} {budget : Nat}
    (ok : Upload.Server.solve planner budget header pages a = .ok (.ok rows) b) :
    ∃ snapshot plan, Hydra.Protocol.Placement.Upload.assemble header pages.toList = some snapshot ∧
      planner snapshot a = .ok (.ok plan) b ∧
      snapshot.validate plan = .ok () ∧ rows = Upload.Delivery.encodeRows plan ∧
      rows.foldl (fun size row => size + row.size) 0 ≤ budget := by
  unfold Upload.Server.solve at ok
  cases h : Hydra.Protocol.Placement.Upload.assemble header pages.toList with
  | none => simp only [h] at ok; cases (EIO.pure_ok ok).1
  | some s =>
    cases valid : s.validate ⟨s.id, #[]⟩ with
    | error => simp only [h, valid] at ok; cases (EIO.pure_ok ok).1
    | ok =>
      simp only [h, valid] at ok
      rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq] at ok
      cases heard : planner s a with
      | error => rw [heard] at ok; dsimp only at ok; cases (EIO.pure_ok ok).1
      | ok answer =>
        rw [heard] at ok
        dsimp only at ok
        cases answer with
        | error => cases (EIO.pure_ok ok).1
        | ok candidate =>
          cases checked : s.validate candidate with
          | error =>
            simp [checked, bind, Except.bind, Except.mapError] at ok
            cases (EIO.pure_ok ok).1
          | ok u =>
            cases u
            by_cases bound : (Upload.Delivery.encodeRows candidate).foldl
                (fun size row => size + row.size) 0 > budget
            · simp [checked, bind, Except.bind, Except.mapError, bound] at ok
              cases (EIO.pure_ok ok).1
            · simp [checked, bind, Except.bind, Except.mapError, bound] at ok
              obtain ⟨hs, rfl⟩ := EIO.pure_ok ok
              cases hs
              exact ⟨s, candidate, rfl, heard, checked, rfl, Nat.le_of_not_gt bound⟩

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
  have uniq := upload_unique registered
  obtain ⟨table, created, rfl⟩ := upload_register_ok registered
  let state : State := State.mk policy table planner
  let finishHandle := handleMethod limits #[text, text] UploadPosition.decode
    (fun request _ => finish state request) UploadAck.encode
  have installed : (⟨Upload.service, "Finish", .clientStream (oneRequest finishHandle)⟩ :
      ServiceMethod) ∈ (registerUnaryList (nativeServer planner limits)
        (uploadEntries limits state)).methods := by
    rw [← Array.mem_toList_iff]
    simp [finishHandle, uploadEntries, registerUnaryList, Hydra.Transport.Grpc.registerUnary,
      _root_.Grpc.Server.registerClientStream]
  have resolved := (Ran.of_unique uniq installed (messages := messages) (payload := payload)
    (status := status) (s := a) (t := b)).mp ran
  obtain ⟨input, wire, reply, single, decoded, success, rfl⟩ := method_ok resolved good
  obtain ⟨header, rows, rfl, origin⟩ := finish_ok success
  refine ⟨input, wire, header, rows, table, created, single, decoded, rfl, ?_⟩
  rcases origin with replay | ⟨pages, mid, solved, stored, closed, computed, published⟩
  · exact .inl replay
  obtain ⟨snapshot, plan, assembled, produced, valid, rowsEq, _⟩ :=
    solve_ok computed
  exact .inr ⟨pages, mid, solved, stored, snapshot, plan, closed, assembled,
    (Placement.Service.exchange_iff ..).mpr ⟨produced, (snapshot.validate_iff _).mp valid⟩,
    rowsEq, published⟩

end Hydra.Scheduler.Grpc.Routes
