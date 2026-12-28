module

public import HydraPlacementRpc.Grpc.Upload.Read
import HydraFoundation.Hex

/-! SnapshotUpload caller. Each append packs complete requests up to the
message bound. Only the current page is buffered. -/

open Hydra.Transport.Grpc (CallError)

public section

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Scheduler.Envelope (Limits)
open hydra_scheduler_v1 (UploadHeader UploadInputPage UploadPosition UploadAck UploadId)

def service := "hydra.scheduler.v1.SnapshotUpload"

namespace Client

def decodeAck (payload : ByteArray) : Except CallError UploadAck :=
  (Grpc.checkFields payload (Hydra.Transport.Proto.ProtoSchema.denseKinds UploadAck.schema) *>
    UploadAck.decode payload).mapError .invalidReply

def ack (method : String) (bytes : ByteArray) : Read.UploadM UploadAck := do
  let payload ← Read.callMethod method bytes
  MonadExcept.ofExcept (decodeAck payload)

def check (wire : UploadAck) (token : String) (snapshot : Snapshot) (offset total : Nat) :
    Except CallError Unit :=
  (Response.checkAck wire token snapshot.id offset total).mapError .invalidReply

/-- A 32-byte handle represented as lowercase hexadecimal. -/
def tokenBytes : Nat := 64

def tokenShape (id : String) : Bool :=
  Hydra.Hex.isLowerHex tokenBytes id

def appendPage (offset next : Nat) (requests : ByteArray) : Read.UploadM Unit := fun env => do
  let slice : UploadInputPage := ⟨env.token, toString offset, requests⟩
  let accepted ← ack "Append" slice.encode env
  MonadExcept.ofExcept (check accepted env.token env.snapshot next env.snapshot.requests.size)

def overhead (token : String) (offset : Nat) :=
  (UploadInputPage.encode ⟨token, toString offset, ByteArray.empty⟩).size

def tooLarge : Read.UploadM Unit :=
  throw (.invalidRequest "one complete placement request exceeds the upload page envelope")

/-- Advance the request index once per iteration. On overflow flush the
previous page before testing the same encoded request at its new offset. -/
def send (start next envelope : Nat) (packed : ByteArray) : Nat → Read.UploadM Unit
  | 0 => do
    if start < next then appendPage start next packed
  | fuel + 1 => fun env =>
    if h : next < env.snapshot.requests.size then
      let encoded := Grpc.encodeRequestEntry env.snapshot.resources env.snapshot.requests[next]
      if envelope + Grpc.fieldBytes 3 (packed.size + encoded.size) ≤ env.limits.requestBytes then
        send start (next + 1) envelope (packed ++ encoded) fuel env
      else if start < next then (do
        appendPage start next packed
        let fresh := overhead env.token next
        if fresh + Grpc.fieldBytes 3 encoded.size ≤ env.limits.requestBytes then
          send next (next + 1) fresh encoded fuel
        else tooLarge) env
      else tooLarge env
    else tooLarge env

def sendPagesM : Read.UploadM Unit := fun env =>
  send 0 0 (overhead env.token 0) ByteArray.empty env.snapshot.requests.size env

def sendPages (call : Read.Call) (limits : Limits) (token : String) (snapshot : Snapshot) :
    IO (Except CallError Unit) :=
  (sendPagesM { call, limits, token, snapshot }).run

def finishExtent (closed : UploadAck) (token : String) (snapshot : Snapshot) :
    Except CallError { extent : Nat // extent ≤ snapshot.requests.size } := do
  let some extent := closed.total.toNat? | throw (.invalidReply "invalid placement result extent")
  if h : extent ≤ snapshot.requests.size then
    check closed token snapshot 0 extent
    return ⟨extent, h⟩
  else
    throw (.invalidReply "placement result exceeds the request count")

/-- A decoded Begin acknowledgment matching this snapshot's identifier,
zero starting position and request count. The reply cannot establish
routing or distinguish reuse of the same identifier and count. -/
structure Opened (snapshot : Snapshot) where
  private mk ::
  /-- Decoded response to Begin. -/
  wire : UploadAck
  /-- Refined 32-byte lowercase hexadecimal upload handle. -/
  token : Hydra.Hex.HexDigest 32
  /-- The refined token matches the wire acknowledgment's `upload_id`. -/
  token_eq : token.val = wire.upload_id
  /-- The acknowledgment names this snapshot at offset zero with its full request count. -/
  matched : check wire wire.upload_id snapshot 0 snapshot.requests.size = .ok ()

/-- Recover the legacy boolean shape witness from `Opened.token`. -/
theorem Opened.shape {snapshot : Snapshot} (opened : Opened snapshot) :
    tokenShape opened.wire.upload_id = true := by
  rw [← opened.token_eq]
  exact opened.token.property

def acceptBegin (snapshot : Snapshot) (wire : UploadAck) : Except CallError (Opened snapshot) :=
  if good : Hydra.Hex.isLowerHex (2 * 32) wire.upload_id = true then
    match confirmed : check wire wire.upload_id snapshot 0 snapshot.requests.size with
    | .error cause => .error cause
    | .ok () => .ok ⟨wire, ⟨wire.upload_id, good⟩, rfl, confirmed⟩
  else .error (.invalidReply "invalid placement upload token")

private def exchangeM {snapshot : Snapshot} (opened : Opened snapshot) :
    Read.UploadM Snapshot.Plan := do
  sendPagesM
  let request : UploadPosition := ⟨opened.token.val, toString snapshot.requests.size⟩
  let closed ← ack "Finish" request.encode
  let extent ← MonadExcept.ofExcept (finishExtent closed opened.token.val snapshot)
  fun env => ExceptT.mk (Read.readPlan env.call opened.token.val snapshot extent.val)

def exchange (call : Read.Call) (limits : Limits) {snapshot : Snapshot} (opened : Opened snapshot) :
    IO (Except CallError Snapshot.Plan) :=
  (exchangeM opened { call, limits, token := opened.token.val, snapshot }).run

def header (snapshot : Snapshot) : UploadHeader :=
  ⟨Grpc.encodeRequest { snapshot with requests := #[] }, toString snapshot.requests.size⟩

abbrev Endpoint := Nat → Read.Call

private def release (call : Read.Call) {snapshot : Snapshot} (opened : Opened snapshot) :=
  call "Release" (UploadId.encode ⟨opened.token.val⟩)

/-- Ordinary Release errors are discarded. A thrown IO exception still
propagates as in the underlying unary adapter. -/
def run (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot) (limits : Limits) :
    IO (Except CallError Snapshot.Plan) := ExceptT.run do
  MonadExcept.ofExcept ((Snapshot.validate snapshot ⟨snapshot.id, #[]⟩).mapError .invalidRequest)
  let env : Read.UploadEnv := { call := endpoint deadline, limits, snapshot }
  let wire ← ack "Begin" (header snapshot).encode env
  let opened ← MonadExcept.ofExcept (acceptBegin snapshot wire)
  let result ← liftM (m := IO) (exchange (endpoint deadline) limits opened)
  let now ← IO.monoMsNow
  let _ ← liftM (m := IO) (release (endpoint (min deadline (now + 250))) opened)
  ExceptT.mk (pure result)

/-- Exact payload size of the mandatory Finish for any accepted handle.
Its first field alone is the Release request. -/
def finishBytes (count : Nat) : Nat :=
  Grpc.fieldBytes 1 tokenBytes + Grpc.fieldBytes 2 (toString count).utf8ByteSize

/-- Retry only a transport failure at Finish. A cut may precede delivery
or follow publication. Both attempts use the same serialized request and
absolute deadline. No other call gains a retry. -/
def retryFinish (peer : Endpoint) : Endpoint := fun deadline method bytes =>
  if method = "Finish" then do
    match ← peer deadline method bytes with
    | .error (.transport _) => peer deadline method bytes
    | result => return result
  else peer deadline method bytes

/-- Preserve validation error precedence before opening an oversized upload. -/
def finishRefusal (snapshot : Snapshot) : String :=
  match snapshot.validate ⟨snapshot.id, #[]⟩ with
  | .error message => message
  | .ok () => "placement upload Finish exceeds the request limit"

/-- Extend just the Read request. The underlying unary call still enforces
both message bounds even when the peer ignores the hint. -/
def withReadBudget (limits : Limits) (call : Read.Call) : Read.Call := fun method bytes =>
  if method = "Read" then call method (Proto.Wire.encodeString bytes 3 (toString limits.replyBytes))
  else call method bytes

/-- Default unary RPC endpoint targeting `SnapshotUpload` over gRPC. -/
def defaultEndpoint (host : String) (address : Std.Net.SocketAddressV4) (limits : Limits) :
    Endpoint :=
  fun untilMs => Grpc.unaryPayloadBefore host address untilMs limits service

/-- Open a session-scoped unary RPC endpoint for one `SnapshotUpload` exchange.
The first RPC (`Begin`) resolves `endpoint` once via `Grpc.resolvePlanner` and
pins the connected `SocketAddress` so `Append`, `Finish`, `Read`, and `Release`
never re-resolve DNS or split across backend replicas. -/
def openSessionEndpoint (endpoint : Hydra.Transport.Grpc.Endpoint) (limits : Limits)
    (resolve : Hydra.Transport.Grpc.AddressResolver := Hydra.Transport.Grpc.systemResolve) :
    IO Endpoint := do
  let pinned ← IO.mkRef (none : Option Std.Net.SocketAddress)
  return fun untilMs method bytes => do
    if bytes.size > limits.requestBytes then
      return .error (.invalidRequest "scheduler request is too large")
    let spec : Hydra.Transport.Grpc.UnaryEndpoint :=
      ⟨service, method, "unary", limits.replyBytes, limits.receiveWireBytes⟩
    match ← pinned.get with
    | none =>
      Grpc.receive limits do
        match ← spec.callCheckedSelectingBefore endpoint untilMs bytes endpoint.host
            (Grpc.resolvePlanner resolve) with
        | .error msg => return .error msg
        | .ok (addr, res) =>
          pinned.set (some addr)
          return .ok res
    | some addr =>
      Grpc.receive limits (spec.callCheckedSocketBefore endpoint.host addr untilMs bytes)

end Client

private def runChecked (endpoint : Client.Endpoint) (deadline : Nat) (snapshot : Snapshot)
    (limits : Limits) : IO (Except CallError Snapshot.Plan) :=
  if Client.finishBytes snapshot.requests.size > limits.requestBytes then
    pure (.error (.invalidRequest (Client.finishRefusal snapshot)))
  else
    Client.run endpoint deadline snapshot limits

/-- Execute a validated, bounded snapshot upload against a caller-supplied
endpoint. Reject a Finish that cannot fit before opening an upload. Yield a plan
only after validating the complete returned placement against the retained snapshot. -/
def planWithEndpointBefore (endpoint : Client.Endpoint) (deadline : Nat) (snapshot : Snapshot)
    (limits : Limits := .default) : IO (Except CallError Snapshot.Plan) :=
  runChecked endpoint deadline snapshot limits

/-- Submit a logical snapshot in bounded contiguous request pages. Reject a
Finish that cannot fit before opening an upload. Each call owns a
connection. Release can shorten the common deadline to 250 ms from
cleanup start. Yield a plan only after
validating the complete returned placement against the retained snapshot. -/
def planBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (snapshot : Snapshot) (limits : Limits := .default) : IO (Except CallError Snapshot.Plan) :=
  planWithEndpointBefore (Client.defaultEndpoint host address limits) deadline snapshot limits

/-- Ask the server to pack Read pages within the local response ceiling.
The hint itself counts against the request ceiling. No call is retried. -/
def planWithReadBudgetBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (snapshot : Snapshot) (limits : Limits := .default) : IO (Except CallError Snapshot.Plan) :=
  planWithEndpointBefore
    (fun untilMs => Client.withReadBudget limits (Client.defaultEndpoint host address limits untilMs))
    deadline snapshot limits

/-- Ask the server to pack Read pages within the local response ceiling,
resolving `endpoint` once before `Begin` and pinning all RPCs of this upload
session to that connected address before `deadline`. -/
def planWithReadBudgetEndpointBefore (endpoint : Hydra.Transport.Grpc.Endpoint)
    (deadline : Nat) (snapshot : Snapshot) (limits : Limits := .default)
    (resolve : Hydra.Transport.Grpc.AddressResolver := Hydra.Transport.Grpc.systemResolve) :
    IO (Except CallError Snapshot.Plan) := do
  let sessionEndpoint ← Client.openSessionEndpoint endpoint limits resolve
  planWithEndpointBefore
    (fun untilMs => Client.withReadBudget limits (sessionEndpoint untilMs))
    deadline snapshot limits

/-- Configure a bounded native planner that sends unary `Plan` whenever the
encoded request fits within `remote.limits.requestBytes`, and automatically
falls back to session-pinned positional upload with read-budget packing only
when the snapshot exceeds `remote.limits.requestBytes` and `Finish` fits. -/
def configuredPlanner (remote : RemotePlanner)
    (resolve : Hydra.Transport.Grpc.AddressResolver := Hydra.Transport.Grpc.systemResolve) :
    IO (Snapshot → IO (Except String Snapshot.Plan)) := do
  let endpoint ← IO.ofExcept (Grpc.plannerEndpoint remote)
  return fun observation => do
    let deadline ← endpoint.deadline
    let advice ←
      if (Grpc.encodeRequest observation).size ≤ remote.limits.requestBytes ||
          Client.finishBytes observation.requests.size > remote.limits.requestBytes then
        Grpc.planEndpointBefore endpoint deadline observation remote.limits resolve
      else
        planWithReadBudgetEndpointBefore endpoint deadline observation remote.limits resolve
    return advice.mapError fun cause => s!"remote planner: {cause.message}"

/-- Opt in to a single Finish retry on transport failure. The caller must
route all connections to one registration with the original upload still
live. Reusing the configured address alone cannot establish that premise.
A refusal, malformed reply or failed Read still ends the exchange. -/
def planWithFinishRetryBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (snapshot : Snapshot) (limits : Limits := .default) : IO (Except CallError Snapshot.Plan) :=
  planWithEndpointBefore (Client.retryFinish (Client.defaultEndpoint host address limits))
    deadline snapshot limits

end Hydra.Scheduler.Grpc.Upload
