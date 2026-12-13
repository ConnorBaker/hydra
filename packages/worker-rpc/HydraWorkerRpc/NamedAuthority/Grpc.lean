import HydraWorkerRpc.NamedAuthority
import HydraWorkerRpc.NamedAuthority.Generated
import HydraWorkerRpc.Grpc.Wire
import HydraWorker.ReservationScope.Core
import HydraTransport.Grpc

/-! Every invocation gets a fresh challenge, including a retry for the
same dispatch after an ambiguous claim. -/

namespace Hydra.Agent.NamedAuthority.Grpc

open Hydra.Agent.Control (DispatchHandle)
open hydra_worker_v1 (HeldDispatch)
open hydra_authority_v1 (AuthorityRequest AuthorityReply)

private def service := "hydra.authority.v1.NamedAuthority"
private def method := "Invoke"
private def maxRequest := 32768
private def maxReply := maxRequest + 16
private def maxReceived := 2 * maxReply

private def encodeDispatch (h : DispatchHandle) : ByteArray :=
  HeldDispatch.encode ⟨toString h.key.request, toString h.key.generation,
    toString h.dispatch.operation, toString h.dispatch.claimant,
    toString h.dispatch.assignment, h.dispatch.descriptor⟩

/-- Canonical request, including the exact launch descriptor and assignment. -/
def encodeRequest (token : ByteArray) (route : Route) (command : Command) : ByteArray :=
  let base : AuthorityRequest := {
    invocation := token, history := route.history, scope := route.scope, claimant := toString route.claimant }
  AuthorityRequest.encode <| match command with
    | .verify => { base with operation := 1 }
    | .permission h => { base with operation := 2, dispatch := encodeDispatch h }
    | .current h => { base with operation := 3, dispatch := encodeDispatch h }
    | .claim h => { base with operation := 4, dispatch := encodeDispatch h }
    | .claimAt h i => { base with operation := 8, dispatch := encodeDispatch h, «instance» := i.text }
    | .retire h => { base with operation := 5, dispatch := encodeDispatch h }
    | .resolve h decision =>
      let tag : UInt32 := match decision with
        | .succeeded => 1
        | .failed => 2
        | .cancelled => 3
      { base with operation := 6, dispatch := encodeDispatch h, decision := tag }
    | .release h => { base with operation := 7, dispatch := encodeDispatch h }

private def number (text : String) : Except String UInt64 := do
  let some n := text.toNat? | throw "invalid named authority identifier"
  unless n < UInt64.size do throw "named authority identifier exceeds uint64"
  return n.toUInt64

private def decodeDispatch (bytes : ByteArray) (claimant : UInt64) : Except String DispatchHandle := do
  let wire ← HeldDispatch.decode bytes
  let some assignment := wire.assignment.toNat? | throw "invalid named assignment"
  unless !wire.profile.trimAscii.isEmpty && wire.profile.utf8ByteSize ≤ 16384 do
    throw "invalid named descriptor size"
  -- Re-encoding also checks that the dispatch names the route claimant.
  return ⟨⟨← number wire.request, ← number wire.generation⟩,
    ⟨← number wire.operation, claimant, assignment, wire.profile⟩⟩

/-- Reject extra fields and noncanonical numbers by comparing the
reconstructed typed request byte for byte. -/
def decodeRequest (bytes : ByteArray) : Except String (Route × Command) := do
  unless bytes.size ≤ maxRequest do throw "oversized named authority request"
  let wire ← AuthorityRequest.decode bytes
  unless wire.invocation.size == 32 && ReservationScope.valid wire.history &&
      ReservationScope.valid wire.scope do throw "invalid named authority invocation or route"
  let route : Route := ⟨wire.history, wire.scope, ← number wire.claimant⟩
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

/-- A delayed claim receipt must never satisfy a new physical invocation. -/
def decodeReply (request bytes : ByteArray) : Except String Reply :=
  match decodeRequest request, candidate bytes with
  | .ok (_, command), .ok reply =>
    if command.accepts reply = true ∧ bytes = encodeReply request reply then .ok reply
    else .error "named authority receipt did not match invocation or operation"
  | _, _ => .error "invalid named authority exchange"

/-- Every accepted reply has the exact encoding for this physical request. -/
theorem decodeReply_exact {request bytes : ByteArray} {reply : Reply}
    (h : decodeReply request bytes = .ok reply) :
    ∃ route command, decodeRequest request = .ok (route, command) ∧
      command.accepts reply = true ∧ bytes = encodeReply request reply := by
  unfold decodeReply at h
  split at h
  · split at h
    · cases h
      exact ⟨_, _, by assumption, by assumption⟩
    · contradiction
  · contradiction

/-- Interpret only validated calls. An authority error may follow a commit. -/
def handle (call : Call) (bytes : ByteArray) : IO (ByteArray × _root_.Grpc.Status) := do
  let .ok (route, command) := decodeRequest bytes
    | return (ByteArray.empty, .invalidArgument "invalid named authority request")
  let .ok reply ← (call route command).toBaseIO
    | return (ByteArray.empty, .unavailable "named authority outcome unconfirmed")
  unless command.accepts reply do
    return (ByteArray.empty, .unavailable "unexpected named authority result")
  return (encodeReply bytes reply, .ok)

def register (server : _root_.Grpc.Server) (call : Call) : _root_.Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary server service method (handle call)

/-- Serve a protected network. Authentication is a deployment obligation. -/
def serve (host : String) (port : UInt16) (call : Call) : IO Unit :=
  let server := register { _root_.Grpc.Server.empty with maxMsgSize := maxRequest } call
  let handler : H2.StreamHandler := server.handlerFor
  Hydra.Transport.Grpc.listenH2c { host, port } <|
    Hydra.Transport.Grpc.limitUnaryRequest maxRequest fun stream headers data ended sent => do
      if ended then
        let frame := Bytes.Slice.ofByteArray data
        unless (Bytes.BE.readU32 frame 1).any (fun size => size.toNat + 5 == data.size) &&
            frame.get! 0 == 0 do
          let status := _root_.Grpc.Status.invalidArgument "expected one uncompressed authority request"
          return { headers := _root_.Grpc.Metadata.trailersOnly status }
      handler stream headers data ended sent

/-- Connection failures may try other addresses only before sending. The
endpoint must serve the pinned history without caching. -/
def client (endpoint : Hydra.Transport.Grpc.Endpoint) : Call := fun route command => do
  let request := encodeRequest (← IO.getRandomBytes 32) route command
  let decoded ← IO.ofExcept (decodeRequest request)
  unless decoded = (route, command) do throw (IO.userError "invalid named authority request")
  let bytes ← endpoint.withConnectionBefore (← endpoint.deadline)
      (maxReceivedWireBytes := some maxReceived) fun connection => do
    let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection maxReceived
      service method endpoint.authority request
    Hydra.Transport.Grpc.unaryBody "named authority" maxReply response
  IO.ofExcept (decodeReply request bytes)

end Hydra.Agent.NamedAuthority.Grpc
