import HydraWorker.Protocol.WorkerControl.Joint
import HydraWorkerRpc.Grpc
import HydraWorkerRpc.Grpc.Joint.Generated

/-! A separately addressed unary exchange. Every response echoes all
request bytes including a fresh invocation. The configured adapter checks
that the opaque reference describes the entire authorized selection. -/

namespace Hydra.Agent.Grpc.Joint

open Hydra.Protocol.WorkerControl.Joint (Route Port accepts)
open hydra_joint_v2 (JointRequest JointReply)

abbrev Request := Hydra.Protocol.WorkerControl.Joint.Request ByteArray
abbrev Reply := Hydra.Protocol.WorkerControl.Joint.Reply ByteArray ByteArray

/-- Validate both concrete reference forms against independent caller policy. -/
structure Policy where
  valid : Request → ByteArray → Bool
  retained : Request → ByteArray → ByteArray → Bool

def service := "hydra.joint.v2.JointWorker"
def method := "Control"
private def maxReference := 1024 * 1024
private def maxRequest := maxReference + 65536
private def maxReply := maxRequest + 2 * maxReference + 256
private def maxReceived := 2 * maxReply

private def fits (reference : ByteArray) : Bool :=
  !reference.isEmpty && reference.size ≤ maxReference

def encode (invocation : ByteArray) (q : Request) : ByteArray :=
  let (command, expected) := match q.command with
    | .advance => ("advance", ByteArray.empty)
    | .read => ("read", ByteArray.empty)
    | .commit r => ("commit", r)
    | .retain r => ("retain", r)
    | .settle r => ("settle", r)
  JointRequest.encode ⟨invocation, q.route.history, q.route.scope, q.route.boundary,
    encodeHandle q.handle, command, expected⟩

def decode (bytes : ByteArray) : Option Request := do
  guard (bytes.size ≤ maxRequest)
  let wire ← (JointRequest.decode bytes).toOption
  guard (wire.invocation.size == 32 && ReservationScope.valid wire.history &&
    ReservationScope.valid wire.scope && !wire.boundary.isEmpty && wire.boundary.utf8ByteSize ≤ 128)
  let h ← (decodeHandle wire.dispatch).toOption
  let route : Route := ⟨wire.history, wire.scope, wire.boundary, h.dispatch.claimant⟩
  let command : Hydra.Protocol.WorkerControl.Joint.Command ByteArray ← match wire.command with
    | "advance" => some .advance
    | "read" => some .read
    | "commit" => guard (fits wire.expected) *> some (.commit wire.expected)
    | "retain" => guard (fits wire.expected) *> some (.retain wire.expected)
    | "settle" => guard (fits wire.expected) *> some (.settle wire.expected)
    | _ => none
  let q : Request := ⟨route, h, command⟩
  guard (encode wire.invocation q == bytes)
  return q

def answer (request : ByteArray) (response : Reply) : ByteArray :=
  let empty := ByteArray.empty
  let (outcome, selection, successor) := match response with
    | .waiting => ("waiting", empty, empty)
    | .ready r => ("ready", r, empty)
    | .accepted r => ("accepted", r, empty)
    | .historical r => ("historical", r, empty)
    | .retained r t => ("retained", r, t)
    | .settlement r .unknown => ("unknown", r, empty)
    | .settlement r .busy => ("busy", r, empty)
    | .settlement r (.settled true) => ("released", r, empty)
    | .settlement r (.settled false) => ("already-settled", r, empty)
    | .refused => ("refused", empty, empty)
  JointReply.encode ⟨request, outcome, selection, successor⟩

private def candidate (bytes : ByteArray) : Option Reply := do
  guard (bytes.size ≤ maxReply)
  let response ← (JointReply.decode bytes).toOption
  let r := response.selection
  match response.outcome with
  | "refused" => return .refused
  | "waiting" => return .waiting
  | "ready" => return .ready r
  | "accepted" => return .accepted r
  | "historical" => return .historical r
  | "retained" => guard (fits response.successor) *> some (.retained r response.successor)
  | "unknown" => return .settlement r .unknown
  | "busy" => return .settlement r .busy
  | "released" => return .settlement r (.settled true)
  | "already-settled" => return .settlement r (.settled false)
  | _ => none

/-- Require a canonical reply to the entire invocation and the expected result kind. -/
def check (policy : Policy) (q : Request) (sent bytes : ByteArray) : Option Reply :=
  match candidate bytes with
  | none => none
  | some reply =>
    if bytes = answer sent reply ∧ decode sent = some q ∧
        accepts (fun req r => fits r && policy.valid req r) policy.retained q reply = true then some reply else none

/-- A checked answer carries the requested grant and command, including any
expected terminal reference. Unknown fields and duplicate echoes fail. -/
theorem check_exact {policy q sent bytes reply} (ok : check policy q sent bytes = some reply) :
    bytes = answer sent reply ∧ decode sent = some q ∧
      accepts (fun req r => fits r && policy.valid req r) policy.retained q reply = true := by
  unfold check at ok
  split at ok
  · contradiction
  split at ok
  · cases ok
    assumption
  · contradiction

def handle (policy : Policy) (perform : Request → IO Reply) :
    _root_.Grpc.UnaryHandler := fun bytes => do
  let some request := decode bytes
    | return (ByteArray.empty, .invalidArgument "invalid joint request")
  let unknown := (ByteArray.empty, _root_.Grpc.Status.unavailable "joint action unconfirmed")
  let .ok reply ← (perform request).toBaseIO | return unknown
  let out := answer bytes reply
  unless check policy request bytes out = some reply do return unknown
  return (out, .ok)

/-- Install only the distinct version-two joint control method. -/
def register (server : _root_.Grpc.Server) (policy : Policy)
    (perform : Request → IO Reply) : _root_.Grpc.Server :=
  Transport.Grpc.registerUnary server service method (handle policy perform)

/-- One physical request with its own deadline and receive budget. A cut
or a malformed success leaves the effect unobserved. -/
def client (endpoint : Transport.Grpc.Endpoint) (policy : Policy) :
    Port ByteArray ByteArray where
  send q := do
    let .ok token ← (IO.getRandomBytes 32).toBaseIO
      | return .error (.invalidRequest "missing invocation")
    let sent := encode token q
    unless decode sent = some q do return .error (.invalidRequest "invalid joint worker request")
    let deadline ← endpoint.deadline
    let result ← (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some maxReceived)
      fun connection => do
        let response ← Transport.Grpc.boundedUnaryResponse connection maxReceived
          service method endpoint.authority sent
        Transport.Grpc.unaryBody "joint worker" maxReply response).toBaseIO
    match result with
    | .error cause => return .error (.unobserved cause)
    | .ok bytes =>
      let some reply := check policy q sent bytes
        | return .error (.unobserved (IO.userError "invalid joint response"))
      unless (← IO.monoMsNow) < deadline do
        return .error (.unobserved (IO.userError "late joint response"))
      return .ok reply

end Hydra.Agent.Grpc.Joint
