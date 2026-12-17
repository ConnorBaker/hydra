import HydraTransport.Grpc.Callback
import HydraPlacementRpcLaws.Grpc.Unary
import HydraPlacementRpc.Grpc.Upload
import HydraPlacementRpcLaws.Grpc.Upload.Provenance

/-! The pinned server's path lookup and complete decoded batch. The
network must still associate the caller with the right invocation. -/

namespace Hydra.Scheduler.Grpc.Routes

open Hydra.Protocol
open Envelope (Limits)
open Upload.Server (Planner)
open Hydra.Transport.Grpc (oneRequest oneRequest_ok)
open private findHandler in _root_.Grpc.Server.handlerFor

local notation "World" => ST.Internal.Void IO.RealWorld
variable {planner : Planner} {limits : Limits} {server : _root_.Grpc.Server} {a b : World}
  {messages : Array ByteArray} {payload : ByteArray} {status : _root_.Grpc.Status}

/-- An invocation of the method selected by the pinned server's lookup. -/
def Ran (server : _root_.Grpc.Server) (path : String) (messages : Array ByteArray)
    (payload : ByteArray) (status : _root_.Grpc.Status) (a b : World) : Prop :=
  ∃ handle, findHandler server path = some (.clientStream handle) ∧
    handle messages a = .ok (payload, status) b

private theorem planHandler
    (registered : server = nativeServer planner limits ∨
      ∃ policy u v, Upload.register (nativeServer planner limits) policy limits planner u = .ok server v) :
    findHandler server "/hydra.scheduler.v1.Scheduler/Plan" =
      some (.clientStream (oneRequest (handlePlan planner limits))) := by
  rcases registered with rfl | ⟨_, _, _, ok⟩
  · rfl
  unfold Upload.register at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp ok
    cases rest
    rfl
  · obtain ⟨_, _, thrown, _⟩ := EST.bind_ok.mp ok
    cases thrown

/-- Enabling uploads on the listener leaves the native Plan handler in place. -/
theorem plan_route
    (registered : server = nativeServer planner limits ∨
      ∃ policy u v, Upload.register (nativeServer planner limits) policy limits planner u = .ok server v) :
    Ran server "/hydra.scheduler.v1.Scheduler/Plan" messages payload status a b ↔
      oneRequest (handlePlan planner limits) messages a = .ok (payload, status) b := by
  have found := planHandler registered
  simp only [Ran, found, Option.some.injEq, _root_.Grpc.MethodHandler.clientStream.injEq,
    exists_eq_left']

/-- The final method path selected by the shared half-close dispatcher. -/
abbrev requestPath := Hydra.Transport.Grpc.Routes.requestPath

open private Hydra.Scheduler.Grpc.encodeReply from HydraPlacementRpc.Grpc
open Hydra.Scheduler.Grpc (encodeReply)

/-- Invert the actual half-close callback, including the listener's size guard.
The decoded snapshot and planner execution determine one admissible service
exchange. The callback does not identify which connection delivered the bytes. -/
theorem plan_callback {stream : UInt32} {headers : Array Hpack.HeaderField}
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
      · cases plain; contradiction
      exact plain
    · simp only [Upload.handler, Hydra.Transport.Grpc.limitUnaryRequest] at upload
      split_ifs at upload <;> first | exact upload | (cases upload; contradiction)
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
theorem delivered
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

open private finish text State registerMethod in Upload.register
open private handleMethod in registerMethod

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
  · cases ok; cases good
  cases parsed : checkFields input fields *> decode input <;> rw [parsed] at ok
  · cases ok; cases good
  obtain ⟨result, _, done, rest⟩ := EST.bind_ok.mp ok
  cases result with
  | error =>
    dsimp only at rest
    split at rest
    · cases rest; cases good
    · rename_i denied
      cases rest
      rw [good] at denied
      contradiction
  | ok reply =>
    dsimp only at rest
    split at rest
    · cases rest; cases good
    · cases rest; exact ⟨input, _, reply, rfl, parsed, done, rfl⟩

open private close edit State.planner State.policy in finish
open private State.mk in Upload.register
open hydra_scheduler_v1 (UploadPosition UploadAck)

private theorem bind_ok {α β : Type} {x : ExceptT _root_.Grpc.Status IO α}
    {next : α → ExceptT _root_.Grpc.Status IO β} {y : β}
    (ok : (x >>= next).run a = .ok (.ok y) b) :
    ∃ value mid, x.run a = .ok (.ok value) mid ∧ (next value).run mid = .ok (.ok y) b := by
  change (x.run >>= ExceptT.bindCont next) a = _ at ok
  obtain ⟨result, mid, ran, done⟩ := EST.bind_ok.mp ok
  cases result with
  | error => cases done
  | ok => exact ⟨_, mid, ran, done⟩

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
  obtain ⟨⟨header, action⟩, mid, closed, rest⟩ := bind_ok ok
  cases action with
  | retained result =>
    cases result with
    | error => cases rest
    | ok rows => cases rest; exact ⟨header, rows, rfl, .inl closed⟩
  | compute pages =>
    dsimp only at rest
    obtain ⟨result, solved, ran, next⟩ := bind_ok rest
    obtain ⟨output, _, published, final⟩ := bind_ok next
    cases result with
    | error => cases final
    | ok rows =>
      cases final
      refine ⟨header, rows, rfl, .inr ⟨pages, mid, solved, output, closed, ?_, published⟩⟩
      obtain ⟨_, _, action, ret⟩ := EST.bind_ok.mp ran
      cases ret
      exact action

/-- The server emitted the count from this successful close. A replay
uses a retained result. A fresh close calls solve before publishing. -/
theorem finish_route {policy : Upload.Policy} {u v : World}
    (registered : Upload.register (nativeServer planner limits) policy limits planner u =
      .ok server v)
    (ran : Ran server "/hydra.scheduler.v1.SnapshotUpload/Finish" messages payload status a b)
    (good : status.code = .ok) :
    ∃ input wire header, ∃ rows : Array ByteArray, ∃ table : Upload.Registration,
      let state : State := State.mk policy table planner
      (liftM (m := BaseIO) Upload.Registration.new :
        IO Upload.Registration) u = .ok table v ∧
      messages = #[input] ∧
      (checkFields input #[text, text] *> UploadPosition.decode input) = .ok wire ∧
      payload = (Upload.Server.ack wire.upload_id header 0 rows.size).encode ∧
      ((close state wire).run a = .ok (.ok (header, .retained (.ok rows))) b ∨
       ∃ pages mid solved stored snapshot plan,
         (close state wire).run a = .ok (.ok (header, .compute pages)) mid ∧
         Placement.Upload.assemble header pages.toList = some snapshot ∧
         Placement.Service.Delivered (fun s p => planner s mid = .ok (.ok p) solved) snapshot plan ∧
         rows = Upload.Delivery.encodeRows plan ∧
         (edit state (.publish wire.upload_id (.ok rows))).run solved = .ok (.ok stored) b) := by
  unfold Upload.register at registered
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
    obtain ⟨input, wire, reply, single, decoded, success, rfl⟩ := method_ok run good
    obtain ⟨header, rows, rfl, origin⟩ := finish_ok success
    refine ⟨input, wire, header, rows, table, created, single, decoded, rfl, ?_⟩
    rcases origin with replay | ⟨pages, mid, solved, stored, closed, computed, published⟩
    · exact .inl replay
    obtain ⟨snapshot, plan, assembled, produced, valid, rowsEq, _⟩ :=
      Upload.Server.solve_ok computed
    exact .inr ⟨pages, mid, solved, stored, snapshot, plan, closed, assembled,
      (Placement.Service.exchange_iff ..).mpr ⟨produced, (snapshot.validate_iff _).mp valid⟩,
      rowsEq, published⟩
  · obtain ⟨_, _, thrown, _⟩ := EST.bind_ok.mp registered
    cases thrown

end Hydra.Scheduler.Grpc.Routes
