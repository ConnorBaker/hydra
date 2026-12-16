import Grpc.Client
import HydraFoundation.Hex
import HydraQueueRpc.BuildIngress.Correlation
import HydraQueueRpc.BuildIngress.Wire
import HydraTransport.Grpc
import HydraTransport.Grpc.Varint

/-! Exact Submit and Observe replies for the retained request bytes. -/

open Hydra.Controller.BuildIngress
open Hydra.Completion (Key)
open Proto.Wire

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Transport.Grpc

/-- Read the two explicit uint64 fields emitted by keyBytes. The caller
checks the entire payload again, including the length and the exact echo. -/
private def parseReceipt : List UInt8 → Option Result
  | [26, 0] => some .conflict
  | [34, 0] => some .exhausted
  | [42, 0] => some .rejected
  | 18 :: _ :: 8 :: rest => do
    let some (request, 16 :: tail) := Varint.read rest | none
    let some (generation, []) := Varint.read tail | none
    return .registered ⟨request, generation⟩
  | _ => none

/-- Check a native Submit reply against the exact retained input. Two
uint64 fields occupy at most 22 bytes plus the wrapper tag and length. -/
def decodeReceipt (input payload : ByteArray) : Option Result := do
  guard (input.size ≤ maxRequestBytes)
  let prefixBytes := echo input
  guard (payload.size ≤ prefixBytes.size + 24)
  let result ← parseReceipt (payload.extract prefixBytes.size payload.size).data.toList
  guard (payload = receipt prefixBytes result)
  return result

/-- Use after the transport has checked unary cardinality and trailers.
An unsuccessful status never supplies a receipt. -/
def acceptReceipt (input : ByteArray) (reply : Grpc.CallResult) : Option Result :=
  if reply.status.code == .ok then decodeReceipt input reply.message else none

namespace Observe

private abbrev Bytes := List UInt8

private def takeBlob (tag : Nat) (bytes : Bytes) : Option (ByteArray × Bytes) := do
  let (t, bytes) ← Varint.read bytes
  guard (t = ((tag <<< 3) + 2).toUInt64)
  let (size, bytes) ← Varint.read bytes
  let field := bytes.take size.toNat
  guard (field.length = size.toNat)
  return (⟨field.toArray⟩, bytes.drop size.toNat)

private def takeScalar (tag : UInt64) (bytes : Bytes) : Option (UInt64 × Bytes) := do
  let (t, bytes) ← Varint.read bytes
  guard (t = tag)
  Varint.read bytes

private def key? (bytes : ByteArray) : Option Key := do
  let (request, tail) ← takeScalar 8 bytes.data.toList
  let (generation, []) ← takeScalar 16 tail | none
  return ⟨request, generation⟩

private def takeText (tag : Nat) (bytes : Bytes) : Option (String × Bytes) := do
  let (value, rest) ← takeBlob tag bytes
  return (← String.fromUTF8? value, rest)

private def build? (bytes : ByteArray) : Option Build := do
  let (source, bs) ← takeText 1 bytes.data.toList
  let (digest, bs) ← takeBlob 2 bs
  let (store, bs) ← takeText 3 bs
  let (drv, bs) ← takeText 4 bs
  let (output, bs) ← takeText 5 bs
  let (path, bs) := match takeText 6 bs with
    | some (path, rest) => (some path, rest)
    | none => (none, bs)
  let (policy, []) ← takeText 7 bs | none
  return ⟨source, Hydra.Hex.encode digest, store, drv, output, path, policy, none⟩

private def grant? (bytes : ByteArray) : Option Grant := do
  let (operation, bs) ← takeScalar 8 bytes.data.toList
  let (assignment, bs) ← takeText 2 bs
  let (held, []) ← takeScalar 24 bs | none
  let n ← assignment.toNat?
  guard (toString n = assignment ∧ held ≤ 1)
  return ⟨operation, n, held == 1⟩

private def decision? : UInt64 → Option Hydra.Completion.Observation
  | 0 => some .unknown
  | 1 => some .pending
  | 2 => some (.terminal .succeeded)
  | 3 => some (.terminal .failed)
  | 4 => some (.terminal .cancelled)
  | _ => none

private def registration? (bytes : ByteArray) : Option Observation := do
  let (key, bs) ← takeBlob 1 bytes.data.toList
  let (build, bs) ← takeBlob 2 bs
  let (tag, bs) ← takeScalar 24 bs
  let grant ← if bs.isEmpty then some none else do
    let (data, []) ← takeBlob 4 bs | none
    pure (some (← grant? data))
  return .registered (← key? key) (← build? build) (← decision? tag) grant

private def outcome (rest : Bytes) : Option Observation := do
  match takeBlob 5 rest with
  | some (bytes, []) => registration? bytes
  | _ =>
    if rest = [18, 0] then return .absent
    if rest = [50, 0] then return .keyMismatch
    none

/-- Decode a bounded Observe answer for the exact input bytes. The caller
retains the query. This reader does not authenticate the server or certify
that the observed registration matches the caller's saved submission. -/
def decodeAnswer (limit : Nat) (input payload : ByteArray) : Option Observation := do
  guard (input.size ≤ maxRequestBytes ∧ payload.size ≤ limit)
  let (heard, rest) ← takeBlob 1 payload.data.toList
  guard (heard = input)
  outcome rest

/-- Send these exact Observe bytes for a previously registered submission.
The reply reader checks the echo, including the scoped token and both key fields. -/
def expectationQuery (id : Identity) (key : Key) : ByteArray :=
  let scope := encodeString (encodeString ByteArray.empty 1 id.authority) 2 id.history
  let identity := encodeString (encodeString scope 3 id.scope) 4 id.token
  encodeBytes (encodeBytes ByteArray.empty 1 identity) 2 (keyBytes key)

/-- The transport-independent expectation returned by this reader. -/
abbrev CheckedExpectation := Hydra.Controller.BuildIngress.CheckedExpectation

/-- Use a trusted service and a retained submission and receipt. A missing
expectation also covers incomplete reads and outputs whose path was omitted.
Keep the full Observe reply to distinguish these cases. -/
def acceptExpectation (limit : Nat) (id : Identity) (key : Key) (saved : Build)
    (reply : Grpc.CallResult) : Option CheckedExpectation :=
  if let .ok := reply.status.code then
    match saved.expectedPath, decodeAnswer limit (expectationQuery id key) reply.message with
    | some path, some (.registered found build (.terminal .succeeded) (some grant)) =>
      if found = key ∧ build = saved ∧ saved.destination = none then some ⟨id, key, saved, grant, path⟩ else none
    | _, _ => none
  else none

/-- The status and decoded grant can be used with the separate service
correspondence and history premises of `Native.observe_success`. -/
theorem acceptExpectation_iff {limit : Nat} {id : Identity} {key : Key} {saved : Build}
    {reply : Grpc.CallResult} {result : CheckedExpectation} :
    acceptExpectation limit id key saved reply = some result ↔
      reply.status.code = .ok ∧ saved.destination = none ∧
      saved.expectedPath = some result.expectedPath ∧
      result.identity = id ∧ result.key = key ∧ result.build = saved ∧
      decodeAnswer limit (expectationQuery id key) reply.message =
        some (.registered key saved (.terminal .succeeded) (some result.grant)) := by
  cases result
  unfold acceptExpectation
  split
  · split
    · split <;> simp_all <;> grind
    · simp_all
  · simp_all

end Observe

/-- A stream number can be reused on a different connection. Give each
connection a fresh incarnation, including after a listener replacement. -/
structure Handle where
  /-- Fresh connection incarnation assigned by the transport. -/
  connection : Nat
  /-- HTTP/2 stream number within the connection. -/
  stream : UInt32
  deriving DecidableEq

/-- The response type is fixed by the pending request. -/
inductive Method where
  | submit
  | observe
  deriving DecidableEq

def Method.Reply : Method → Type
  | .submit => Result
  | .observe => Observation

def Method.decode (limit : Nat) (input payload : ByteArray) : (m : Method) → Option m.Reply
  | .submit => decodeReceipt input payload
  | .observe => Observe.decodeAnswer limit input payload

/-- Retain the actual sent bytes with the owner of a live stream. -/
structure Pending where
  /-- Owner of the outstanding request. -/
  handle : Handle
  /-- Unary method selected by the caller. -/
  method : Method
  /-- Exact retained protobuf bytes. -/
  input : ByteArray

/-- Finish a loopback call using the stream selected by H2 and the result
of unaryResult on its response. This profile requests identity encoding.
The connection owner supplies the handle independently of the message. -/
def Pending.accept (call : Pending) (source : Handle) (limit : Nat)
    (response : H2.Response) (reply : Grpc.CallResult) : Option call.method.Reply :=
  if source = call.handle ∧ response.data = Grpc.Message.encodeId reply.message ∧
      reply.status.code == .ok then
    call.method.decode limit call.input reply.message
  else none

/-- Run the complete unary decoder on this exact response before
interpreting it as a Submit receipt or Observe answer. -/
def Pending.receive (call : Pending) (source : Handle) (limit : Nat)
    (response : H2.Response) : IO (Option call.method.Reply) := do
  return call.accept source limit response (← unaryResult limit response)

/-- RPC method on the BuildIngress service. -/
def Method.name : Method → String
  | .submit => "Submit"
  | .observe => "Observe"

/-- Preserve a service refusal. Only a successful unary result can supply
an application observation for these retained request bytes. -/
def Method.outcome (m : Method) (limit : Nat) (input : ByteArray) (reply : Grpc.CallResult) :
    Option (Except Grpc.Status m.Reply) :=
  if reply.status.code == .ok then Except.ok <$> m.decode limit input reply.message
  else some (.error reply.status)

/-- One caller's connection numbering. Reuse this client across retries.
Handles from independently created clients have no common namespace. -/
structure Client where
  private mk ::
  /-- Port on the trusted loopback listener. -/
  port : UInt16
  private next : Std.Mutex Nat

/-- One owned call. The response is retained for correlation with a callback.
The decoder's IO witnesses are erased at runtime. -/
structure Received (client : Client) (method : Method) (input : ByteArray) (limit : Nat) where
  private mk ::
  /-- Incarnation within this client and stream returned by startUnaryAsync. -/
  handle : Handle
  /-- Per-call challenge issued on this connection. -/
  challenge : ByteArray
  /-- Complete response from the stream awaited on this connection. -/
  wire : H2.Response
  /-- Response after removing the verified challenge. -/
  response : H2.Response
  /-- The received response echoed the challenge exactly once. -/
  correlated : Correlation.accept challenge wire = some response
  /-- Service status or decoded application answer. -/
  outcome : Except Grpc.Status method.Reply
  /-- One successful unary decoding followed by the method-specific check. -/
  checked : ∃ u v reply, unaryResult limit response u = .ok reply v ∧
    method.outcome limit input reply = some outcome

/-- Create a caller for the trusted loopback deployment. -/
def Client.create (port : UInt16) : IO Client := do
  if port == 0 then throw (IO.userError "expected a nonzero BuildIngress port")
  return ⟨port, ← Std.Mutex.new 0⟩

private def Client.allocate (client : Client) : BaseIO Nat :=
  client.next.atomically do
    let n ← get
    set (n + 1)
    return n

private def finish (client : Client) (handle : Handle) (method : Method) (input : ByteArray) (limit : Nat)
    (challenge : ByteArray) (wire : H2.Response) : IO (Except String (Received client method input limit)) := do
  let checkedEcho := Correlation.accept challenge wire
  if hEcho : checkedEcho.isSome then
    let response := checkedEcho.get hEcho
    let checked ← MonadAttach.attach (unaryResult limit response)
    let parsed := method.outcome limit input checked.val
    if h : parsed.isSome then
      return .ok ⟨handle, challenge, wire, response, (Option.some_get hEcho).symm, parsed.get h, by
        obtain ⟨u, v, ran⟩ := checked.property
        exact ⟨u, v, _, ran, (Option.some_get h).symm⟩⟩
    else return .error "invalid BuildIngress reply for the retained request"
  else return .error "missing or invalid BuildIngress call echo"

/-- Send one retained request on one owned connection before the absolute
monotonic deadline. Default gRPC headers permit gzip replies. Transport and
decoding failures throw. A returned refusal preserves the peer's status.
The listener must echo the call metadata. No retry is implicit. -/
def Client.callBefore (client : Client) (deadline : Nat) (method : Method) (input : ByteArray)
    (limit : Nat := Grpc.Message.defaultMaxMsgSize) : IO (Received client method input limit) := do
  if input.size > maxRequestBytes then throw (IO.userError "BuildIngress request too large")
  let address : Std.Net.SocketAddressV4 := ⟨.ofParts 127 0 0 1, client.port⟩
  let budget := limit + 65536
  let checked ← withConnectionBefore address deadline (maxReceivedWireBytes := some budget) fun conn => do
    let incarnation ← client.allocate
    let challenge ← Correlation.fresh
    let (stream, _) ← Grpc.Client.startUnaryAsync conn "hydra.adhoc.v1.BuildIngress" method.name
      s!"127.0.0.1:{client.port}" input #[Correlation.field challenge]
    let response ← H2.Client.awaitResponseAsync conn stream (budget + 1)
    finish client ⟨incarnation, stream⟩ method input limit challenge response
  IO.ofExcept checked

end Hydra.Controller.BuildIngress.Native
