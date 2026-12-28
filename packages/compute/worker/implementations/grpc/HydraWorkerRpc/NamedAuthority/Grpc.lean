module

public import HydraWorker.NamedAuthority
public import HydraWorkerRpc.NamedAuthority.Generated
public import HydraWorkerRpc.Grpc.DispatchCodec
public import HydraWorker.ReservationScope.Core
public import HydraTransport.Grpc
import HydraTransport.Proto.Strict

/-! Every invocation gets a fresh challenge, including a retry for the
same dispatch after an ambiguous claim. -/

public section

namespace Hydra.Agent.NamedAuthority.Grpc

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Grpc (decodeHandle encodeHandle serveUncompressedUnary)
open Hydra.Transport.Proto.Strict (canonicalUInt64)
open hydra_authority_v1 (AuthorityRequest AuthorityReply)

private def service := "hydra.authority.v1.NamedAuthority"
private def method := "Invoke"
private def maxRequest := 32768
private def maxReply := maxRequest + 16
private def maxReceived := 2 * maxReply

/-- Canonical request, including the exact launch descriptor and assignment. -/
def encodeRequest (token : ByteArray) (route : Route) (command : Command) : ByteArray :=
  let base : AuthorityRequest := {
    invocation := token, history := route.history, scope := route.scope, claimant := toString route.claimant }
  AuthorityRequest.encode <| match command with
    | .verify => { base with operation := 1 }
    | .permission h => { base with operation := 2, dispatch := encodeHandle h }
    | .current h => { base with operation := 3, dispatch := encodeHandle h }
    | .claim h => { base with operation := 4, dispatch := encodeHandle h }
    | .claimAt h i => { base with operation := 8, dispatch := encodeHandle h, «instance» := i.text }
    | .retire h => { base with operation := 5, dispatch := encodeHandle h }
    | .resolve h decision =>
      let tag : UInt32 := match decision with
        | .succeeded => 1
        | .failed => 2
        | .cancelled => 3
      { base with operation := 6, dispatch := encodeHandle h, decision := tag }
    | .release h => { base with operation := 7, dispatch := encodeHandle h }

def decodeDispatch (bytes : ByteArray) (claimant : UInt64) (error := "unexpected named authority claimant") : Except String DispatchHandle := do
  let h ← decodeHandle bytes
  unless h.dispatch.claimant == claimant do throw error
  return h

/-- Reject extra fields and noncanonical numbers by comparing the
reconstructed typed request byte for byte. -/
def decodeRequest (bytes : ByteArray) : Except String (Route × Command) := do
  unless bytes.size ≤ maxRequest do throw "oversized named authority request"
  let wire ← AuthorityRequest.decode bytes
  unless wire.invocation.size == 32 && ReservationScope.valid wire.history &&
      ReservationScope.valid wire.scope do throw "invalid named authority invocation or route"
  let route : Route := ⟨wire.history, wire.scope, ← canonicalUInt64 wire.claimant "named authority identifier"⟩
  let command : Command ← if wire.operation == 1 then pure .verify else do
    let h ← decodeDispatch wire.dispatch route.claimant
    match wire.operation with
    | 2 => pure (.permission h)
    | 3 => pure (.current h)
    | 4 => pure (.claim h)
    | 5 => pure (.retire h)
    | 6 => match wire.decision with
      | 1 => pure (.resolve h .succeeded)
      | 2 => pure (.resolve h .failed)
      | 3 => pure (.resolve h .cancelled)
      | _ => throw "invalid named authority decision"
    | 7 => pure (.release h)
    | 8 => pure (.claimAt h (← WorkerInstance.parse wire.instance))
    | _ => throw "invalid named authority operation"
  unless bytes == encodeRequest wire.invocation route command do
    throw "noncanonical named authority request"
  return (route, command)

-- One-based Result numbers from authority.proto. Zero supplies no observation.
private def results : Array Reply := #[
  .verified,
  .permission .unknown, .permission .unrecorded, .permission .claimed,
  .permission .retiredUnused, .permission .retiredClaimed,
  .current true, .current false,
  .claim .acquired, .claim .alreadyClaimed, .claim .refused,
  .retire .unused, .retire .claimed, .retire .unavailable,
  .resolve .committed, .resolve .alreadyCommitted, .resolve .conflict,
  .resolve .unknown, .resolve .stale, .release true, .release false]

def encodeReply (request : ByteArray) (reply : Reply) : ByteArray :=
  AuthorityReply.encode ⟨request, (results.findIdx (· == reply) + 1).toUInt32⟩

private def candidate (bytes : ByteArray) : Except String Reply := do
  unless bytes.size ≤ maxReply do throw "oversized named authority reply"
  let wire ← AuthorityReply.decode bytes
  let some reply := results[wire.result.toNat - 1]? | throw "unknown named authority reply"
  return reply

private def validCommand (claimant : UInt64) : Command → Bool
  | .verify => true
  | .permission h | .current h | .claim h | .retire h | .resolve h _ | .release h =>
    h.dispatch.claimant == claimant && Hydra.Agent.Grpc.validHandle h
  | .claimAt h _ =>
    h.dispatch.claimant == claimant && Hydra.Agent.Grpc.validHandle h

/-- Pure domain check guaranteeing `decodeRequest (encodeRequest token route command) = .ok (route, command)`
whenever `token.size = 32` and the encoded request fits in `maxRequest`. -/
def validRequest (route : Route) (command : Command) : Bool :=
  ReservationScope.valid route.history && ReservationScope.valid route.scope &&
    validCommand route.claimant command

/-- Check a reply against a caller-supplied command and exact encoded request bytes
without re-decoding the request. -/
def decodeReplyFor (command : Command) (request bytes : ByteArray) : Except String Reply :=
  match candidate bytes with
  | .ok reply =>
    if command.accepts reply = true ∧ bytes = encodeReply request reply then .ok reply
    else .error "named authority receipt did not match invocation or operation"
  | .error _ => .error "invalid named authority exchange"

/-- A delayed claim receipt must never satisfy a new physical invocation. -/
def decodeReply (request bytes : ByteArray) : Except String Reply :=
  match decodeRequest request with
  | .ok (_, command) => decodeReplyFor command request bytes
  | .error _ => .error "invalid named authority exchange"

private def handlerSpec (call : Call) :
    Hydra.Transport.Grpc.UnaryHandlerSpec (ByteArray × Route × Command) ByteArray where
  decode bytes :=
    ((decodeRequest bytes).mapError fun _ => "invalid named authority request").map (bytes, ·)
  action | (bytes, route, command) => do
    let .ok reply ← (call route command).toBaseIO
      | return .error (.unavailable "named authority outcome unconfirmed")
    unless command.accepts reply do
      return .error (.unavailable "unexpected named authority result")
    return .ok (encodeReply bytes reply)
  encode := id

/-- Interpret only validated calls. An authority error may follow a commit. -/
def handle (call : Call) : _root_.Grpc.UnaryHandler :=
  (handlerSpec call).handler

def register (server : _root_.Grpc.Server) (call : Call) : _root_.Grpc.Server :=
  (handlerSpec call).register server service method

/-- Serve a protected network. Authentication is a deployment obligation. -/
def serve (host : String) (port : UInt16) (call : Call) : IO Unit :=
  serveUncompressedUnary host port maxRequest "expected one uncompressed authority request" <|
    register { _root_.Grpc.Server.empty with maxMsgSize := maxRequest } call

private def unaryEndpoint : Hydra.Transport.Grpc.UnaryEndpoint :=
  ⟨service, method, "named authority", maxReply, maxReceived⟩

/-- Connection failures may try other addresses only before sending. The
endpoint must serve the pinned history without caching. -/
def client (endpoint : Hydra.Transport.Grpc.Endpoint) : Call := fun route command =>
  Hydra.Transport.Grpc.ChallengeEchoSpec.call
    { endpoint := unaryEndpoint
      maxRequestBytes := maxRequest
      encodeRequest := fun token => encodeRequest token route command
      validRequest := fun _ => validRequest route command
      decodeReply := decodeReplyFor command }
    endpoint

end Hydra.Agent.NamedAuthority.Grpc
