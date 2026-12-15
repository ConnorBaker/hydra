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
        IO.getRandomBytes 32 a = .ok raw middle → Drawn token raw →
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
    status.code = .ok ∧ IO.getRandomBytes 32 a = .ok raw middle ∧ Drawn token raw ∧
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
  obtain ⟨token, inputs, outputs, opened, sealed, startRead, lastRead, reply, _, beginCall,
    appends, ran, _, _, _, _, _, _, _, trace, _, cleanup, caller, registered⟩ :=
    planBefore_registered ok
  refine ⟨token, inputs, outputs, opened, sealed, startRead, lastRead, reply, beginCall, appends,
    Session.history_order caller, ran, trace, cleanup, caller, ?_⟩
  intro host link a delivery following inputCodec responseCodec selectionCodec
  have origin := delivery.origin beginCall appends
  exact ⟨origin, registered host link (origin.exchange following) inputCodec responseCodec selectionCodec⟩

end Client
end Hydra.Scheduler.Grpc.Upload
