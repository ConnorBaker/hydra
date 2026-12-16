import HydraPlacementRpcLaws.Grpc.Upload.Edits
import HydraPlacementRpcLaws.Grpc.Upload.Reconnect

/-! Start the registered upload history at the entry actually allocated
by the caller's Begin. Correlating invocations and serializing the mutex
visits remain evidence supplied by the transport and listener. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload (Header)
open hydra_scheduler_v1 (UploadHeader)
open Lifetime (Entries)
open Read (World)
open private text nested in register

namespace Server

open private position_ok from HydraPlacementRpcLaws.Grpc.Upload.Input

variable {host : Listener} {link : Link} {call : Read.Call} {token : String} {snapshot : Snapshot}
  {before opened sealed received : World} {inputs : List (List Snapshot.Request)}
  {payload : ByteArray} {extent : Nat}

private theorem decoded_header {h : Header}
    (codec : Grpc.decodeRequest (Client.header snapshot).snapshot =
      .ok { snapshot with requests := #[] })
    (opened : openHeader (Client.header snapshot) = .ok h) :
    h = common snapshot := by
  unfold openHeader at opened
  cases count : position (Client.header snapshot).request_count with
  | error => simp [count, bind, Except.bind] at opened
  | ok n =>
    have size : n = snapshot.requests.size := position_ok count
    subst n
    simp [count, codec, bind, Except.bind, Except.mapError] at opened
    split at opened
    · cases opened
    · cases opened; rfl

/-- Fidelity of the two layers of the particular Begin request and the
acknowledgement actually generated. The issued token is unknown in advance. -/
def BeginCodec (snapshot : Snapshot) (payload : ByteArray) : Prop :=
  let wire := Client.header snapshot
  UploadHeader.decode wire.encode = .ok wire ∧
  Grpc.decodeRequest wire.snapshot = .ok { snapshot with requests := #[] } ∧
  ∀ issued, let reply := ack issued (common snapshot) 0 snapshot.requests.size
            payload = reply.encode → Client.decodeAck payload = .ok reply

/-- Pair the Begin message with one registered invocation. Continue from
the actual post-allocation table. Every caller Append must match a successful
handler on its exact request and response, with gaps in the same generation. -/
def InputDelivery (host : Listener) (link : Link) (call : Read.Call)
    (token : String) (snapshot : Snapshot) (inputs : List (List Snapshot.Request))
    (before opened : World) (initial : Entries) : Prop :=
  let wire := (Client.header snapshot).encode
  host.limits.replyBytes ≤ Envelope.nativeMaxBytes ∧
  ∀ payload, call "Begin" wire before = .ok (.ok payload) opened →
    BeginCodec snapshot payload ∧
    ∃ a b status, link "Begin" wire payload before opened a b ∧
      Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Begin" #[wire] payload status a b ∧
      status.code = .ok ∧
      ∀ raw middle now ready,
        issue host.table a = .ok (.ok raw) middle → Drawn token raw →
        (Edit.begin token (common snapshot) wire.size).Applied host.table host.policy
          (ack token (common snapshot) 0 snapshot.requests.size) middle b now ready →
        AppendDelivery host.server host.table host.policy call token snapshot 0 opened inputs ready initial

/-- The client's token was drawn and stored by this Begin. The charged
header and empty entry are followed by the exact committed input pages. -/
def InputOrigin (host : Listener) (link : Link) (call : Read.Call)
    (token : String) (snapshot : Snapshot) (inputs : List (List Snapshot.Request))
    (before opened : World) (initial : Entries) : Prop :=
  let wire := (Client.header snapshot).encode
  let reply := ack token (common snapshot) 0 snapshot.requests.size
  ∃ a b status raw middle now ready,
    call "Begin" wire before = .ok (.ok reply.encode) opened ∧
    link "Begin" wire reply.encode before opened a b ∧
    Routes.Ran host.server "/hydra.scheduler.v1.SnapshotUpload/Begin" #[wire] reply.encode status a b ∧
    status.code = .ok ∧ issue host.table a = .ok (.ok raw) middle ∧ Drawn token raw ∧
    (Edit.begin token (common snapshot) wire.size).Applied host.table host.policy reply middle b now ready ∧
    ready[token]? = some ⟨common snapshot, now, .receiving wire.size 0 #[]⟩ ∧
    Appended host.policy token snapshot 0 ready inputs initial

/-- Invert the registered Begin before using the Append correspondence.
The successful allocation supplies the continuation's table and token. -/
theorem InputDelivery.origin {initial : Entries}
    (delivery : InputDelivery host link call token snapshot inputs before opened initial)
    (beginCall : Client.Acknowledged call "Begin" (Client.header snapshot).encode before
      ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened)
    (appends : Client.Appends call token snapshot 0 opened inputs sealed) :
    InputOrigin host link call token snapshot inputs before opened initial := by
  obtain ⟨payload, sent, decoded⟩ := beginCall
  obtain ⟨⟨outer, nestedCodec, response⟩, a, b, status, paired, ran, good, later⟩ :=
    delivery.2 payload sent
  obtain ⟨_, _, registered, allocated⟩ := host.installed
  obtain ⟨_, input, wire, header, issued, raw, middle, now, ready, created, single, parsed, actual,
    drawn, attributed, applied, entry, encoded, _⟩ := begin_receipt registered ran good delivery.1
  rw [allocated] at created
  cases created
  have same : (Client.header snapshot).encode = input := by simpa using single
  subst input
  cases fields : checkFields (Client.header snapshot).encode #[nested, text] with
  | error => rw [fields] at parsed; cases parsed
  | ok checked =>
    cases checked
    rw [fields] at parsed
    cases Except.ok.inj (outer.symm.trans parsed)
    cases decoded_header nestedCodec actual
    have sameToken : token = issued :=
      congrArg hydra_scheduler_v1.UploadAck.upload_id (Except.ok.inj (decoded.symm.trans (response issued encoded)))
    subst issued
    subst payload
    exact ⟨a, b, status, raw, middle, now, ready, sent, paired, ran, good, drawn, attributed,
      applied, entry, AppendDelivery.appended registered allocated appends
        (later raw middle now ready drawn attributed applied)⟩

/-- The exact entry preceding the computing Finish is the endpoint of
the input history, including any retries or interleaved edits. -/
theorem InputOrigin.exchange {a : World}
    (origin : InputOrigin host link call token snapshot inputs before opened (beforeEdit host.table a))
    (later : Following host link call token snapshot sealed received payload extent a) :
    Exchange host link call token snapshot inputs sealed received payload extent := by
  obtain ⟨_, _, _, _, middle, now, ready, _, _, _, _, _, _, applied, _, appended⟩ := origin
  exact ⟨beforeEdit host.table middle, now, _, ready, a, applied.2.1, appended, later⟩

end Server

namespace Client

open Hydra.Protocol.Placement.Upload
open private callNativeBefore in unaryPayloadBefore

/-- The successful caller fixes the partition before transport evidence
is supplied. Pair Begin and each Append through the first Finish, then
the delivered Finish and Read pages. Under the stated codec hypotheses
the service solves the exact ordered snapshot in this session. -/
theorem planBefore_associated {name : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits} {snapshot : Snapshot}
    {plan : Snapshot.Plan} {before after : World}
    (ok : planBefore name address deadline snapshot limits before = .ok (.ok plan) after) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore name address d limits service
    let call := peer deadline
    ∃ token inputs outputs opened sealed startRead lastRead reply,
      Acknowledged call "Begin" (header snapshot).encode before
        ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened ∧
      Appends call token snapshot 0 opened inputs sealed ∧
      inputs.flatten = snapshot.requests.toList ∧
      callNativeBefore name address deadline limits service "Finish"
        (hydra_scheduler_v1.UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed =
          .ok (.ok reply) startRead ∧
      Read.Trace call token snapshot 0 startRead outputs lastRead ∧
      Cleanup peer deadline token lastRead after ∧
      let events := Session.history snapshot token plan.selected.size inputs (outputs.map (·.rows.toList)) plan
      (Session.caller snapshot).MTr .ready events (.done plan) ∧
      ∀ host link a,
        Server.InputDelivery host link call token snapshot inputs before opened (Server.beforeEdit host.table a) →
        Server.Following host link call token snapshot sealed startRead reply.message plan.selected.size a →
        (∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
          (encode snapshot part) = .ok part.toArray) →
        (∀ first last rows,
          Server.Computed host link token snapshot sealed startRead reply.message first last rows →
          let response := Server.ack token (Server.common snapshot) 0 rows.size
          decodeAck response.encode = .ok response) →
        (0 < plan.selected.size → ∀ first last candidate,
          host.planner snapshot first = .ok (.ok candidate) last →
          snapshot.Valid candidate → Delivery.Codec snapshot candidate) →
        Server.InputOrigin host link call token snapshot inputs before opened (Server.beforeEdit host.table a) ∧
        ∃ first last,
          Server.Computed host link token snapshot sealed startRead reply.message first last
            (Delivery.encodeRows plan) ∧
          host.planner snapshot first = .ok (.ok plan) last ∧
          (Global.service (fun s p => host.planner s first = .ok (.ok p) last) snapshot plan).MTr .ready
            events (.done plan) ∧ Global.Projects snapshot events := by
  obtain ⟨token, inputs, outputs, opened, sealed, sent, startRead, lastRead, reply, _, beginCall,
    appends, rfl, ran, _, _, _, _, _, _, _, trace, _, cleanup, caller, registered⟩ :=
    planBefore_registered ok
  refine ⟨token, inputs, outputs, opened, sealed, startRead, lastRead, reply, beginCall, appends,
    Session.history_order caller, ran, trace, cleanup, caller, ?_⟩
  intro host link a delivery following inputCodec responseCodec selectionCodec
  have origin := delivery.origin beginCall appends
  exact ⟨origin, registered host link (origin.exchange following) inputCodec responseCodec selectionCodec⟩

/-- Both native upload clients retain the exact gap before the successful
Finish. Given ordered handler receipts and codec fidelity on the first-fit
listener, the caller gets the first-fit plan for its own ordered requests,
even if the successful Finish replayed a publication. -/
theorem Registered.first_fit {name : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits} {snapshot : Snapshot}
    {plan : Snapshot.Plan} {before after : World}
    {gap : ByteArray → World → World → Prop}
    (ok : Registered name address deadline limits snapshot plan before after gap) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore name address d limits service
    let call := peer deadline
    ∃ token inputs outputs opened sealed sent startRead lastRead reply,
      Acknowledged call "Begin" (header snapshot).encode before
        ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened ∧
      Appends call token snapshot 0 opened inputs sealed ∧
      inputs.flatten = snapshot.requests.toList ∧
      gap (hydra_scheduler_v1.UploadPosition.encode ⟨token, toString snapshot.requests.size⟩)
        sealed sent ∧
      callNativeBefore name address deadline limits service "Finish"
        (hydra_scheduler_v1.UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sent =
          .ok (.ok reply) startRead ∧
      Read.Trace call token snapshot 0 startRead outputs lastRead ∧
      Response.Contiguous token snapshot.id plan.selected.size 0 outputs ∧
      plan.selected.toList = outputs.flatMap (·.rows.toList) ∧
      (Placement.caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) ∧
      Cleanup peer deadline token lastRead after ∧
      let events := Session.history snapshot token plan.selected.size inputs (outputs.map (·.rows.toList)) plan
      (Session.caller snapshot).MTr .ready events (.done plan) ∧
      ∀ host link a,
        host.planner = firstFitPlanner →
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
        Server.InputOrigin host link call token snapshot inputs before opened (Server.beforeEdit host.table a) ∧
        Placement.Service.Delivered Placement.Service.firstFit snapshot plan ∧
        ∃ first last,
          Server.Computed host link token snapshot sent startRead reply.message first last
            (Delivery.encodeRows plan) ∧
          host.planner snapshot first = .ok (.ok plan) last ∧
          (Global.service (fun s p => host.planner s first = .ok (.ok p) last) snapshot plan).MTr .ready
            events (.done plan) ∧ Global.Projects snapshot events := by
  obtain ⟨token, inputs, outputs, opened, sealed, sent, startRead, lastRead, reply, _, beginCall,
    appends, skipped, ran, _, _, _, _, _, _, _, trace, reconstructed, cleanup, caller, registered⟩ := ok
  obtain ⟨contiguous, rows, _⟩ := Response.reconstruct_exact reconstructed
  refine ⟨token, inputs, outputs, opened, sealed, sent, startRead, lastRead, reply, beginCall,
    appends, Session.history_order caller, skipped, ran, trace, contiguous, rows,
    Response.caller_trace reconstructed, cleanup, caller, ?_⟩
  intro host link a reference delivery following inputCodec responseCodec selectionCodec
  have origin := delivery.origin beginCall appends
  obtain ⟨first, last, computed, produced, serviceTrace⟩ :=
    registered host link (origin.exchange following) inputCodec responseCodec selectionCodec
  refine ⟨origin, (Placement.Service.firstFit_iff ..).mpr ?_, first, last, computed, produced, serviceTrace⟩
  rw [reference] at produced
  unfold firstFitPlanner at produced
  cases planned : snapshot.plan <;> rw [planned] at produced <;> cases produced
  rfl

end Client
end Hydra.Scheduler.Grpc.Upload

namespace Hydra.Scheduler.Grpc.Upload.Server

open Hydra.Protocol.AuthorityCall
open Read (World)

/-- An owned connection carries one request. A replacement registration can
reuse the address and start numbering connections from the beginning. -/
structure CallKey where
  /-- Identity of the registration, independent of the upload handle. -/
  registration : Nat
  /-- Connection occurrence within this registration. -/
  connection : Nat
  deriving DecidableEq

/-- One successful handler visit, before assigning its reply to a caller. -/
structure Invocation where
  /-- Fully qualified gRPC method path. -/
  path : String
  /-- Request presented to the registered method. -/
  request : ByteArray
  /-- Bytes returned by the handler. -/
  payload : ByteArray
  /-- World at handler entry. -/
  entered : World
  /-- World after method completion. -/
  exited : World

/-- Provenance observed independently of method, token and reply contents.
The ordinary protobuf response alone cannot supply this evidence. -/
structure Receipt where
  /-- Source observed by the transport. -/
  origin : CallKey
  /-- Bytes delivered to the caller. -/
  payload : ByteArray
  /-- World before the caller issued this request. -/
  sent : World
  /-- World after receiving the response. -/
  received : World

/-- Separate indexes for registration, handler dispatch and caller return.
A lost response may leave a dispatch without a caller return. -/
structure CallLog where
  /-- Registration owning the mutex. -/
  listener : Nat → Option Listener
  /-- Handler visit by owned connection. -/
  dispatch : CallKey → Option Invocation
  /-- Receipt indexed by the caller’s selected connection. -/
  returned : CallKey → Option Receipt

namespace CallLog

/-- Check dispatch against the installed route at the selected connection.
The origin of the returned payload must also be that connection. -/
def answers (log : CallLog) (host : Listener) (visit : Invocation)
    (request : CallKey × String × ByteArray) (reply : Receipt) : Prop :=
  let selected := request.1
  log.listener selected.registration = some host ∧
  log.dispatch selected = some { visit with path := request.2.1, request := request.2.2 } ∧
  log.returned selected = some reply ∧
  reply.origin = selected ∧ reply.payload = visit.payload ∧
  ∃ status, Routes.Ran host.server request.2.1 #[request.2.2] visit.payload status
    visit.entered visit.exited ∧ status.code = .ok

/-- Project the selected connection to both endpoints and retain the
particular receipt at the caller. -/
def Completed (log : CallLog) (host : Listener) (visit : Invocation)
    (selected : CallKey) (reply : Receipt) : Prop :=
  let request := (selected, visit.path, visit.request)
  ∃ events final, (serviceLts (log.answers host visit)).MTr
    (initial request (.request request)) events final ∧
    final.store .client () = .response request reply ∧ ∀ role, final.net role = .nil

variable {log : CallLog} {host : Listener} {visit : Invocation} {key : CallKey} {reply : Receipt}

/-- The exchange fixes one installed invocation, its exact reply and the
two independent observations. Neither codecs nor mutex order enter this test. -/
theorem completed_iff : log.Completed host visit key reply ↔
    log.answers host visit (key, visit.path, visit.request) reply := by
  constructor
  · rintro ⟨_, _, trace, heard, done⟩
    obtain ⟨_, _, stored, _, allowed⟩ := service_completed_trace trace done
    cases heard.symm.trans stored
    exact allowed
  · intro allowed
    obtain ⟨final, trace, heard, done⟩ := service_trace allowed (.request _)
    exact ⟨_, final, trace, heard, done⟩

/-- Even if a stale receipt has the expected bytes, its origin rules out
a completed exchange on the selected connection or registration. -/
theorem stale (recorded : log.returned key = some reply) (wrong : reply.origin ≠ key) :
    ¬ ∃ other, log.Completed host visit key other := by
  rintro ⟨other, completed⟩
  obtain ⟨_, _, returned, same, _⟩ := completed_iff.mp completed
  cases recorded.symm.trans returned
  exact wrong same

/-- The same registered service supplies unary Plan. The typed exchange
chooses its handler before the application codec is used. -/
theorem plan {limits : Envelope.Limits} {name : String} {address : Std.Net.SocketAddressV4} {deadline : Nat}
    {s : Snapshot} {p : Snapshot.Plan} {result : _root_.Grpc.CallResult}
    (completed : log.Completed host visit key reply)
    (path : visit.path = "/hydra.scheduler.v1.Scheduler/Plan")
    (request : visit.request = encodeRequest s)
    (observed : planRemoteBefore name address deadline s limits reply.sent = .ok (.ok p) reply.received)
    (called : Unary.attempt name address deadline limits (encodeRequest s) reply.sent =
      .ok (.ok result) reply.received)
    (message : reply.payload = result.message)
    (codec : Unary.Faithful host.planner s) :
    host.planner s visit.entered = .ok (.ok p) visit.exited ∧
      Hydra.Protocol.Placement.Service.Delivered
        (fun input answer => host.planner input visit.entered = .ok (.ok answer) visit.exited) s p := by
  obtain ⟨_, _, _, _, bytes, status, ran, good⟩ := completed_iff.mp completed
  obtain ⟨u, v, registered, _⟩ := host.installed
  dsimp only at ran
  rw [path, request, ← bytes, message] at ran
  change planWith limits (Unary.attempt name address deadline limits) s reply.sent = _ at observed
  exact (Routes.delivered (.inr ⟨host.policy, u, v, registered⟩) observed called rfl ran good codec).2

/-- The observer fixes each returned connection for one successful upload
before checking its provenance. In particular the Finish slot names the
delivered attempt, which may differ from the computing attempt. -/
def link (log : CallLog) (host : Listener) (registration : Nat)
    (connection : String → ByteArray → Nat) : Link :=
  fun method request payload sent received a b =>
    ∃ origin, log.Completed host
      ⟨"/hydra.scheduler.v1.SnapshotUpload/" ++ method, request, payload, a, b⟩
      ⟨registration, connection method request⟩ ⟨origin, payload, sent, received⟩

/-- Begin and the delivered Finish use different owned connections on the same
registration. Generation continuity comes from joining the input history and
the Finish history at the same mutex visit, independently of the call log. -/
theorem associated {registration extent : Nat} {connection : String → ByteArray → Nat}
    {call : Read.Call} {token : String} {snapshot : Snapshot}
    {inputs : List (List Snapshot.Request)} {before opened sealed received a : World} {payload : ByteArray}
    (began : InputOrigin host (log.link host registration connection) call token snapshot inputs
      before opened (beforeEdit host.table a))
    (following : Following host (log.link host registration connection) call token snapshot
      sealed received payload extent a)
    (order : inputs.flatten = snapshot.requests.toList)
    (codec : ∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
      (Client.encode snapshot part) = .ok part.toArray) :
    let beginKey : CallKey := ⟨registration, connection "Begin" (Client.header snapshot).encode⟩
    let position := hydra_scheduler_v1.UploadPosition.mk token (toString snapshot.requests.size)
    let finishKey : CallKey := ⟨registration, connection "Finish" position.encode⟩
    log.listener registration = some host ∧ beginKey ≠ finishKey ∧
    log.returned beginKey = some ⟨beginKey,
      (ack token (common snapshot) 0 snapshot.requests.size).encode, before, opened⟩ ∧
    ∃ first last rows,
      Computed host (log.link host registration connection) token snapshot sealed received payload
        first last rows ∧
      log.returned finishKey = some ⟨finishKey,
        (ack token (common snapshot) 0 rows.size).encode, sealed, received⟩ := by
  obtain ⟨first, last, rows, computed, _⟩ := (began.exchange following).confirmed order codec
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, started⟩, _⟩ := began
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, encoded, same, _, _, ⟨_, finished⟩, _⟩ := computed
  obtain ⟨listener, dispatched, returned, selected, _⟩ := completed_iff.mp started
  obtain ⟨_, closed, got, chosen, _⟩ := completed_iff.mp finished
  dsimp only at selected chosen dispatched closed
  rw [selected] at returned
  rw [chosen, same, encoded] at got
  refine ⟨listener, ?_, returned, first, last, rows, computed, got⟩
  intro collision
  rw [collision] at dispatched
  cases dispatched.symm.trans closed

end CallLog
end Hydra.Scheduler.Grpc.Upload.Server
