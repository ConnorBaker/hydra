module

public import HydraWorker.Protocol.WorkerControl.Joint
public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.Grpc.Joint.Generated

/-! A separately addressed unary exchange. Every response echoes all
request bytes including a fresh invocation. The configured adapter checks
that the opaque reference describes the entire authorized selection. -/

public section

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

def fits (reference : ByteArray) : Bool :=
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
  let route : Route := {
    history := wire.history, scope := wire.scope,
    claimant := h.dispatch.claimant, boundary := wire.boundary }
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

/-- Pure domain check guaranteeing `decode (encode token q) = some q`
whenever `token.size = 32` and the encoded request fits in `maxRequest`. -/
def validRequest (q : Request) : Bool :=
  ReservationScope.valid q.route.history && ReservationScope.valid q.route.scope &&
    !q.route.boundary.isEmpty && q.route.boundary.utf8ByteSize ≤ 128 &&
    validHandle q.handle && q.handle.dispatch.claimant == q.route.claimant &&
    match q.command with
    | .advance | .read => true
    | .commit r | .retain r | .settle r => fits r

/-- Require a canonical reply to the already-validated invocation and the expected result kind. -/
def checkReply (policy : Policy) (q : Request) (sent bytes : ByteArray) : Option Reply :=
  match candidate bytes with
  | none => none
  | some reply =>
    if bytes = answer sent reply ∧
        accepts (fun req r => fits r && policy.valid req r) policy.retained q reply = true then some reply else none

/-- Require a canonical reply to the entire invocation and the expected result kind. -/
def check (policy : Policy) (q : Request) (sent bytes : ByteArray) : Option Reply :=
  if decode sent = some q then checkReply policy q sent bytes else none

private def handlerSpec (policy : Policy) (perform : Request → IO Reply) :
    Transport.Grpc.UnaryHandlerSpec (ByteArray × Request) ByteArray where
  decode bytes := (decode bytes).elim (.error "invalid joint request") fun req => .ok (bytes, req)
  action | (bytes, request) => do
    let .ok reply ← (perform request).toBaseIO
      | return .error (.unavailable "joint action unconfirmed")
    let out := answer bytes reply
    unless checkReply policy request bytes out = some reply do
      return .error (.unavailable "joint action unconfirmed")
    return .ok out
  encode := id

def handle (policy : Policy) (perform : Request → IO Reply) : _root_.Grpc.UnaryHandler :=
  (handlerSpec policy perform).handler

/-- Install only the distinct version-two joint control method. -/
def register (server : _root_.Grpc.Server) (policy : Policy)
    (perform : Request → IO Reply) : _root_.Grpc.Server :=
  (handlerSpec policy perform).register server service method

private def unaryEndpoint : Transport.Grpc.UnaryEndpoint :=
  ⟨service, method, "joint worker", maxReply, maxReceived⟩

/-- One physical request with its own deadline and receive budget. A cut
or a malformed success leaves the effect unobserved. -/
def client (endpoint : Transport.Grpc.Endpoint) (policy : Policy) :
    Port ByteArray ByteArray where
  send q := do
    unless validRequest q && (encode (ByteArray.mk (Array.replicate 32 0)) q).size ≤ maxRequest do
      return .error (.invalidRequest "invalid joint request")
    let deadline ← endpoint.deadline
    let result ← (Transport.Grpc.ChallengeEchoSpec.call
      { endpoint := unaryEndpoint
        maxRequestBytes := maxRequest
        encodeRequest := fun token => encode token q
        decodeReply := fun sent bytes =>
          match checkReply policy q sent bytes with
          | some reply => .ok reply
          | none => .error "invalid joint response" }
      endpoint (some deadline)).toBaseIO
    match result with
    | .error cause => return .error (.unobserved cause)
    | .ok reply =>
      unless (← IO.monoMsNow) < deadline do
        return .error (.unobserved (IO.userError "late joint response"))
      return .ok reply

end Hydra.Agent.Grpc.Joint
