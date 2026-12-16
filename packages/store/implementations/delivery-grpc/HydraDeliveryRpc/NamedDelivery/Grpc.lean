import HydraDelivery.NamedDelivery
import HydraDeliveryRpc.NamedDelivery.Generated
import HydraTransport.Grpc

/-! A bounded call for one configured receiver over a trusted channel.
Only the provisioned receiver decides whether the order is authorized
and how to find the store and cache. -/

namespace Hydra.Controller.NamedDelivery.Grpc

private def service := "hydra.delivery.v1.Receiver"
private def method := "Reconcile"

private def encodeOrder (o : Order) : ByteArray :=
  hydra_delivery_v1.Order.encode ⟨o.receiver, o.directory, o.history, o.scope,
    o.request, o.generation, o.operation, o.assignment, o.claimant, o.descriptor,
    o.source, o.receipt.compress.toUTF8⟩

private def json (bytes : ByteArray) : Option Lean.Json := do
  (Lean.Json.parse (← String.fromUTF8? bytes)).toOption

private def decodeOrder (bytes : ByteArray) : Option Order := do
  let o ← (hydra_delivery_v1.Order.decode bytes).toOption
  return ⟨o.receiver, o.directory, o.history, o.scope, o.request, o.generation,
    o.operation, o.assignment, o.claimant, o.descriptor, o.source, ← json o.receipt⟩

def encodeRequest (q : Request) : ByteArray :=
  let (code, reference) : UInt32 × String := match q.action with
    | .probe => (1, "")
    | .install => (2, "")
    | .observe reference => (3, reference)
  hydra_delivery_v1.Request.encode ⟨encodeOrder q.order, q.nonce, code, reference⟩

private def request (maxBytes : Nat) (bytes : ByteArray) : Option Request := do
  guard (bytes.size ≤ maxBytes)
  let m ← (hydra_delivery_v1.Request.decode bytes).toOption
  let action ← match m.action with
    | 1 => some Action.probe
    | 2 => some Action.install
    | 3 => some (Action.observe m.reference)
    | _ => none
  let q : Request := ⟨← decodeOrder m.order, m.nonce, action⟩
  let _ ← q.check.toOption
  return q

/-- Check the entire encoding, including nested fields, reference presence
and the canonical JSON of the existing worker receipt. -/
def decodeRequest (maxBytes : Nat) (bytes : ByteArray) : Option Request :=
  (request maxBytes bytes).filter (fun q => bytes == encodeRequest q)

def encodeReply (r : Reply) : ByteArray :=
  let (code, report) : UInt32 × ByteArray := match r.outcome with
    | .need => (1, .empty)
    | .confirmed report => (2, report.compress.toUTF8)
    | .refused => (3, .empty)
  hydra_delivery_v1.Reply.encode ⟨encodeRequest r.request, code, report⟩

private def outcome (maxBytes : Nat) (bytes : ByteArray) : Option Outcome := do
  guard (bytes.size ≤ maxBytes)
  let m ← (hydra_delivery_v1.Reply.decode bytes).toOption
  match m.outcome with
  | 1 => return .need
  | 2 => return .confirmed (← json m.report)
  | 3 => return .refused
  | _ => none

/-- Re-encode with the caller's original request. Acceptance requires an
exact echo including action, nonce and every order field. -/
def decodeReply (maxBytes : Nat) (q : Request) (bytes : ByteArray) : Option Reply :=
  ((outcome maxBytes bytes).map (Reply.mk q)).filter fun r =>
    bytes == encodeReply r && (q.accept r).isOk

theorem decodeReply_exact {maxBytes : Nat} {q : Request} {bytes : ByteArray} {r : Reply}
    (accepted : decodeReply maxBytes q bytes = some r) :
    r.request = q ∧ bytes = encodeReply r ∧ (q.accept r).isOk = true := by
  obtain ⟨mapped, checked⟩ := Option.filter_eq_some_iff.mp accepted
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp mapped
  exact ⟨rfl, by simpa using Bool.and_eq_true_iff.mp checked⟩

/-- An unavailable action or an unencodable response may follow a commit.
Neither authorizes upload. Never retry inside the transport. -/
def handle (maxBytes : Nat) (call : Call) : _root_.Grpc.UnaryHandler := fun bytes => do
  let some q := decodeRequest maxBytes bytes
    | return (ByteArray.empty, .invalidArgument "invalid delivery request")
  let .ok reply ← (call q).toBaseIO
    | return (ByteArray.empty, .unavailable "delivery unconfirmed")
  let response := encodeReply reply
  if response.size > maxBytes then
    return (ByteArray.empty, .resourceExhausted "delivery reply exceeds limit")
  unless decodeReply maxBytes q response == some reply do
    return (ByteArray.empty, .unavailable "inconsistent delivery reply")
  return (response, .ok)

/-- Reject extra frames before the unary dispatcher can run the first action. -/
def unaryHandler (service method : String) (maxBytes : Nat) (run : _root_.Grpc.UnaryHandler) :
    H2.StreamHandler :=
  let server := Hydra.Transport.Grpc.registerUnary { _root_.Grpc.Server.empty with maxMsgSize := maxBytes }
    service method run
  let dispatch : H2.StreamHandler := server.handlerFor
  Hydra.Transport.Grpc.limitUnaryRequest maxBytes fun stream headers data ended sent => do
    if ended then
      let frame := Bytes.Slice.ofByteArray data
      unless data.size ≥ 5 && frame.get! 0 == 0 &&
          (Bytes.BE.readU32 frame 1).any (fun n => n.toNat + 5 == data.size) do
        let status := _root_.Grpc.Status.invalidArgument "expected one uncompressed delivery request"
        return { headers := _root_.Grpc.Metadata.trailersOnly status }
    dispatch stream headers data ended sent

def handler (maxBytes : Nat) (call : Call) : H2.StreamHandler :=
  unaryHandler service method maxBytes (handle maxBytes call)

private def checkLimit (maxBytes : Nat) : IO Unit := do
  unless 0 < maxBytes && maxBytes ≤ UInt32.size - 1 do
    throw (IO.userError "expected positive 32-bit delivery payload limit")

def serve (host : String) (port : UInt16) (maxBytes : Nat) (call : Call) : IO Unit := do
  checkLimit maxBytes
  if port == 0 then throw (IO.userError "expected nonzero delivery port")
  Hydra.Transport.Grpc.listenH2c { host, port } (handler maxBytes call)

/-- One deadline across resolution, connection and exchange. The separate
HTTP/2 receive budget includes headers, control frames and framing overhead.
A caller timeout does not cancel a remote effect. -/
def client (endpoint : Hydra.Transport.Grpc.Endpoint) (maxBytes : Nat) : Call := fun q => do
  checkLimit maxBytes
  let deadline ← endpoint.deadline
  let bytes := encodeRequest q
  unless decodeRequest maxBytes bytes == some q do
    throw (IO.userError "invalid or oversized delivery request")
  let budget := 2 * maxBytes + 65536
  let result ← endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some budget)
      fun connection => do
    let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection budget
      service method endpoint.authority bytes
    Hydra.Transport.Grpc.unaryBody "delivery" maxBytes response
  let some reply := decodeReply maxBytes q result
    | throw (IO.userError "unconfirmed delivery reply")
  if (← IO.monoMsNow) ≥ deadline then throw (IO.userError "delivery deadline expired")
  return reply

end Hydra.Controller.NamedDelivery.Grpc
